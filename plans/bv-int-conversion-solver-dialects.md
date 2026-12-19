# Plan: bv2nat / nat2bv with every external SMT solver

Worktree `/home/max/Documents/GIT/ultimate-fork/ultimate-smt-bvint`.

**New branch** `bv-int-conversion-solver-dialects`:
- Create it from the current HEAD of `smt-bv-int-conversion` (bee4eecbde, = upstream/dev). `smt-bv-int-conversion` stays untouched.
- Push it with `git push -u origin bv-int-conversion-solver-dialects`.
- After approval, copy this plan to `plans/bv-int-conversion-solver-dialects.md` and commit it with step 1.

## Context

Ultimate's `Theory` (Library-SMTLIB) names the conversions `bv2nat` and `(_ nat2bv n)`. Every BV logic gets them, because a BV logic always has `Int` (`Theory.java:1342`).

External solvers spell them differently:
- A term with `nat2bv` crashes Z3 (CAMEL).
- A term with `bv2nat` crashes MathSAT (WOLF).

The Strata branch works around this by bit-blasting the conversions (`BvIntConversions.java`), which makes the 32- and 64-bit cases time out.

Goal: a fix in the solver bridge that
- works for every term Ultimate sends to an external solver, in both directions;
- gives a clear error for solvers that cannot do the conversion;
- **stays fast on very large formulas**: linear in the DAG size, and streamed to the solver without ever building the command as a `String`.

## Facts (probed on this machine, bundled solvers)

| Solver (`get-info :name`) | accepts int→bv | accepts bv→int | prints back |
|---|---|---|---|
| Z3 4.15.4 (`"Z3"`) | `int2bv`, `int_to_bv` (not `nat2bv`, `to_bv`) | `bv2nat`, `ubv_to_int`, `sbv_to_int` | **`ubv_to_int`, `(_ int_to_bv n)`**, even when sent `bv2nat`/`int2bv` |
| cvc5 1.4.2 (`"cvc5"`) | `int2bv`, `int_to_bv` (not `nat2bv`, `to_bv`) | `bv2nat`, `ubv_to_int`, `sbv_to_int` | **`ubv_to_int`, `(_ int_to_bv n)`** in get-value |
| MathSAT 5.6.17 (`"MathSAT5"`) | `to_bv` only | `ubv_to_int`, `sbv_to_int` only | interpolants bit-blasted in the probe; may contain `ubv_to_int`/`to_bv` |
| SMTInterpol (`"SMTInterpol"`) | `nat2bv` only | `bv2nat` only | Ultimate names |
| Bitwuzla 0.9.1 | no `Int` sort at all | – | **exits** on `(get-info :name)` ("unsupported command") |
| Golem | CHC only, file based; out of scope | | |

All solvers agree on the meaning:
- int→bv is modulo 2^n, also for negative ints.
- bv→int is unsigned.

Checked: `(-1)→#xff`, `257→#x01`, `#xff→255`.

Consequences:
- **Send side:** it needs per-solver names. Solver identity exists nowhere in Ultimate: `SolverSettings` only carries a free, user-configurable command string. So the plan asks the solver itself with `(get-info :name)`.
- **Read side:** it is needed even for Z3. A `get-value` of `(bv2nat x)` comes back as `(ubv_to_int x)`, and today the bridge's parser rejects that.
- **When to ask:** only when a conversion is about to be sent, because Bitwuzla dies on `get-info`. Runs without conversions then send exactly what they send now.
- **Streaming and identification:** the solver must be identified *before* the first byte of a command that contains a conversion. Once a command has started streaming, nothing else can be sent.

## Design

All text to external solvers goes through **SMTSolverBridge**: `Scriptor`, `NonIncrementalScriptor` and `ScriptorWithGetInterpolants`, all over one `Executor`. All text from them goes through its CUP parser: `scriptResult.cup`, `createTerm` → `Script.term`. These two points cover every front end and caller. Internal SMTInterpol needs nothing.

### Send: rename while streaming, at term level
- **`BvIntConversionPrintTerm extends PrintTerm`** (new):
  - It overrides `walkTerm`. For an `ApplicationTerm` whose function `isIntern()` and is named `bv2nat`/`nat2bv`, it pushes the dialect's name; the indexed form is built from `getIndices()`. Otherwise it delegates.
  - Cost per node: one `instanceof` and one flag test, so printing stays linear and non-recursive, like `PrintTerm`.
  - It writes straight into an `Appendable`. A `TermVariable` that happens to be named `bv2nat` is not renamed, which a string rewrite would get wrong.
- **Streaming instead of strings:**
  - New `Executor.input(CommandWriter)`, where `CommandWriter` writes one command into an `Appendable`. It writes directly into the solver's `BufferedWriter`; the Tee to the dump file sits below it. Then come the trailing newlines and the flush. IOExceptions are turned into the existing "connection broken" `SMTLIBException`.
  - The debug log of a command is built only when debug logging is on.
  - Each `SmtCommandUtils` command that holds a term (`Assert`, `DefineFun`, `CheckSatAssuming`, `GetValue`) gets a static `write(Appendable, PrintTerm, …)`. `SetOption` keeps its string, since its values are no terms. `executeWithExecutor` streams it to the executor and to the `PrintWriter` dump.
  - The existing `buildString`/`toString` methods stay, with Ultimate names. The `LoggingScriptFor*Benchmarks` writers use them.
  - `Scriptor`'s `assertTerm`, `defineFun`, `checkSatAssuming`, `getValue` and `simplify`, plus the 3 sites in `ScriptorWithGetInterpolants`, stream instead of concatenating.
  - `assert` keeps its `FormulaLet` exactly as now (`Term.toString()` lets, then prints). The other commands keep printing un-letted, as now, so their output stays byte-identical.
- **Detection without an extra pass:**
  - Before streaming, a command must know whether the term contains a conversion, but only while the dialect is still unknown and the logic has BV. Once the dialect is known, there is no detection at all, and in non-BV logics never.
  - `assert` and `simplify`: detection is merged into the `FormulaLet` pass that already runs. `BvIntConversionDetector.Let` overrides the public `visitChild` and `enqueueLetter` (the root and `:named` terms): one `instanceof` per edge, no extra traversal. `FormulaLet` does not visit quantifier patterns, so those few small terms are walked on their own. `Executor.prepareLetted` returns the letted term, which is then streamed as is.
  - Other commands call `Executor.prepare(terms)` before `input`. If a conversion is ever printed while the dialect is unknown, `BvIntConversionPrintTerm` throws instead of sending Ultimate's names.
  - Commands printed without let: one non-recursive walk with an identity set, linear in the DAG. These terms are small in practice (get-value of variables, assumption literals, interpolant partitions); `define-fun` bodies are the exception, and still linear.
- **Identification** is `Executor.identifyDialect()`:
  - It is cached and survives `reset()`/restart, since the command is the same. It sends `(get-info :name)` and parses it with the existing `parseGetInfoResult`. It runs between two commands, never inside one.
  - **`BvIntConversionDialect`** (new enum) gives the spelling for the `:name`, matched case-insensitively:

    | Dialect | Solver names | bv→int | int→bv | Note |
    |---|---|---|---|---|
    | `SMTINTERPOL` | `SMTInterpol` | `bv2nat` | `nat2bv` | |
    | `Z3_CVC` | `Z3`, `cvc4`, `cvc5` | `bv2nat` | `int2bv` | legacy names, which every version accepts |
    | `MATHSAT` | `MathSAT…` | `ubv_to_int` | `to_bv` | |

  - Any other name (Yices, Princess, Bitwuzla, …), or a failed or crashed `get-info`, throws an `SMTLIBException` such as "solver '<name>' (command …) is not known to support the bit-vector/integer conversions bv2nat/nat2bv; supported: Z3, cvc5, CVC4, MathSAT, SMTInterpol", with the solver's stderr appended when there is any.
  - `SMTLIBException` is the type solver errors already have, so callers behave as before, only with a clear message.

### Read: accept every spelling, at term level
- `BvIntConversionDialect.toUltimateTerm(Script, name, indices, params)` returns null for anything else. It checks the signature: a BV logic, 1 BV argument without index, or 1 Int argument with 1 index. It maps:
  - `bv2nat`, `ubv_to_int` → `bv2nat`
  - `nat2bv`, `int2bv`, `int_to_bv`, `to_bv` → `(_ nat2bv n)`
  - `sbv_to_int x` → `(- (bv2nat x) (* 2^n (bv2nat ((_ extract n-1 n-1) x))))`: no bit-vector constant, since `Theory.binary` does not hash-cons its constants
- It is called in `scriptResult.cup` `createTerm` before `term(...)`. The cost is O(1) per application. The parser is regenerated by the build (`build.xml`). `TermParseUtils` gets it too.
- Responses are already token lists, not strings, so nothing changes there.

### Restart path
`ExternalSolverRestarter.CommandRecorder` records `SmtCommandWriter`s instead of strings: declarations stay small strings, while a `define-fun` is streamed from its term when it is replayed. A new overload `Scriptor.restartAndReplayCommands(List<SmtCommandWriter>)` replays them; the `List<String>` overload stays and delegates. (This replaces the planned `ISmtCommand` list with a `PushCommand`: a lambda per command is simpler.)

### Conventions
- New features go into the new classes. Existing classes get hooks only.
- Files with CRLF line endings keep CRLF; edit them with `newline=''`.
- Unsupported cases throw.

## Steps

Each step: build, test, commit as Max Barth with the Co-Authored-By line, push to origin, report, and ask before the next step.

**Step 1: read the solvers' spellings back.**
- Code: `BvIntConversionDialect` (enum + `toUltimateTerm`), the `scriptResult.cup` hook, and this plan file.
- Tests in SMTSolverBridgeTest (JUnit 4 fragment), new `BvIntConversionTest`.
- Parsing tests, with `TermParseUtils.parseTerm` on a `NoopScript` and no solver needed:
  - `(ubv_to_int x)`, `(bv2nat x)`, `((_ int_to_bv 8) i)`, `((_ int2bv 8) i)`, `((_ to_bv 8) i)` and `((_ nat2bv 8) i)` each equal Ultimate's term.
  - `sbv_to_int` expands as above.
  - A wrong arity or sort still throws.
- Z3 round trip via `UltimateMocks.createZ3Script()`: `get-value` of `(bv2nat x)`, which fails today.

**Step 2: streaming output (no behaviour change).**
- Code: `Executor.input(CommandWriter)`, the `write(Appendable, PrintTerm)` methods, `Scriptor`/`ScriptorWithGetInterpolants` streaming, the recorder with command objects plus `PushCommand`. For now the printer is the plain `PrintTerm`.
- Tests:
  - The streamed text equals the old `buildString`/`toString` text for terms without conversions, for each command (byte-identical).
  - A DAG term with heavy sharing: a chain of 10^5 doubling levels, letted size linear, unletted size 2^(10^5). Print it to a counting `Appendable`; it finishes in time linear in the DAG, and no `String` of the command is built.
  - Assert a 10^4-level chain to Z3 to show it works end to end.

**Step 3: send in the solver's spelling.**
- Code: `BvIntConversionPrintTerm`, detection (the `FormulaLet` subclass and the identity walk), `Executor.identifyDialect()`, and the clear error.
- Printer tests with a fixed dialect:
  - All three spellings.
  - A `TermVariable` named `bv2nat` stays unchanged.
  - Conversions under let, quantifiers and annotations.
  - The doubling chain with conversions at every level, so the timing stays linear.
- Solver round-trip tests: assert, check-sat, get-value, `define-fun` with conversions, a non-incremental script, the restart replay, and that no `get-info` is sent when there are no conversions.
  - Z3: mandatory, like `ModelParserTest`.
  - cvc5 and MathSAT: via `UltimateMocks.createSolver`, with `Assume` that the binary is on `PATH`.
- Bitwuzla gives the clear error, not EOF.

**Step 4: regression runs.** No code change expected; fix and commit if something shows up.
- **Boogie:**
  - A small program with `function {:builtin "bv2nat"} …` and `function {:builtin "nat2bv"} {:indices 32} …` (`Boogie2SmtSymbolTable` `builtin`/`indices`).
  - Safe and unsafe variants at 8, 32 and 64 bits, added as files under `trunk/examples/programs/regression/bpl/`.
  - Run with `--traceabstraction.trace.refinement.strategy` CAMEL (Z3), WOLF (MathSAT) and the default, with `-ea`.
  - Expected: a correct verdict or timeout/unknown, never a crash about a solver's name.
- **Strata graphs** `scratchpad/conv/*.cfg.json` (8, 32, 64 bit):
  - Build in a temporary worktree of my own under my scratchpad: detached at strata 792807462d, merged with my branch, with the `BvIntConversions.eliminate` call removed.
  - Never commit or push from it, do not touch the Strata worktree, and remove it afterwards.
  - Compare verdicts and times with `scratchpad/conv/*.log`, read only.
- **Build and tests:**
  - Build with `mvn -T 1C clean package -Pmaterialize -DskipTests -Dtycho.localArtifacts=ignore`.
  - Run the SMTSolverBridgeTest tests through Tycho.

## Risk: which verdicts might change

- **Without conversions**, nothing changes: no `get-info`, the same bytes in the same order, only streamed. Check:
  - Dump the SMT scripts (`dump smt script to file`) for 3–4 C programs, before and after, with the Bitvector settings and strategies CAMEL, WOLF and FOX.
  - Diff them; they must be identical apart from timestamps.
  - Compare the run times; streaming should be the same or faster.
- **With conversions** (Boogie `:builtin`, SmtParser input, Strata), runs that crashed with "unknown constant nat2bv" or "unknown symbol bv2nat" now get a verdict or a timeout. Those are the only verdict changes expected.
- **Correction (found in step 2):** Ultimate itself creates `nat2bv`/`bv2nat` in plain bit-vector C runs, so the crashes are not limited to the inputs above. With the step 2 build, CAMEL crashed with `unknown constant nat2bv (Int)` on the regression programs `Bitvector-Safe.c` and `BitComplement-Safe.c` (bit-vector settings). With the step 3 build, both are proved. Such crash-to-verdict changes are expected on existing C benchmarks too; runs without conversions send the same bytes.
- **MathSAT may still be slow at 32/64 bits**, because it bit-blasts `to_bv`/`ubv_to_int` itself; the probe interpolant enumerated all 256 values at 8 bits. Step 4 measures this before the Strata workaround is dropped. WOLF's lack of a MathSAT timeout is a separate issue.
- **Read side:** it only maps symbols that would otherwise make parsing throw.
- **Streaming changes error timing:** a solver error now surfaces after the whole command is written, as before, because errors are only read in `parse*`.

## Out of scope (stated, not changed)
- Golem/CHC printing (no BV).
- `LoggingScriptFor*Benchmarks` dumps (they keep Ultimate's names and strings).
- Let-printing of non-assert commands: today they print without let and are exponential on shared DAGs. Unchanged, to keep their bytes identical; it can be a follow-up.
- Teaching SMTInterpol the SMT-LIB 2.7 names.
- The Strata branch itself.

## Step 4 results (2026-12-19)

**Boogie** (`trunk/examples/programs/regression/bpl/BvIntConversion-{8,32,64}bit-{Safe,Unsafe}.bpl`, `AutomizerBpl.xml`, `settings/automizer/Default.epf`, `-ea`, 300 s):

| Strategy | Step 2 build | Step 3 build |
|---|---|---|
| default (FIXED_PREFERENCES) | all 6 crash: `unknown constant nat2bv (Int)` | all 6 correct (94–212 s) |
| CAMEL | all 6 crash | 8-bit Safe proved, 3 Unsafe found; 32/64-bit Safe time out |
| WOLF | all 6 crash | all time out (MathSAT hangs) |
| FOX | all 6 crash | Bitwuzla: `invalid sort 'Int'` on the program's Int variable, before any conversion |

No wrong verdict. MathSAT 5.6.17 hangs on `i <= ubv_to_int(x), i >= ubv_to_int(x), to_bv(i) != x` already at 8 bits (with `=` instead it is instant); Ultimate writes equalities as such pairs. Z3 solves that query at 8 and 32 bits, cvc5 at 8 bits; at 64 bits both time out. Z3's Hoare triple checks on mixed BV/Int formulas often hit their 12 s timeout, which makes the runs slow.

**Strata graphs** (`scratchpad/conv/*.cfg.json`, temporary worktree at strata-cfg-reader `4cf5b1320f` = this branch + reader without bit-blasting, `strata-Reach-Automizer_Default.epf`, 90 s toolchain timeout, `-ea`): no crash and no verdict that contradicts the old logs.
- Conv8 (13 assertions): CAMEL and FIXED_PREFERENCES reproduce all 13 old verdicts (now ~94 s instead of 11 s); WOLF finds 3, the rest time out.
- Conv (17): old: all time out; now CAMEL and FIXED_PREFERENCES find 5 violations, 12 time out; WOLF all time out.
- Conv_w32: old timeout; now proved by all three strategies in ~8 s. Conv_w32s, Conv_w64 (proved), Conv_w32bad (violation): old timeout; now decided by CAMEL and FIXED_PREFERENCES in 6–56 s; WOLF times out.
- Probe, ProbeNat (old: crash `unknown symbol: bv2nat`), ProbeInt2bv (old: syntax error): violation found by WOLF and CAMEL; FIXED_PREFERENCES: unknown from the internal SMTInterpol (untouched by this change).

Caution: the first Strata product contained 17 stale jars from `~/.m2` (another session's `mvn install`), including the old solver bridge; those runs were discarded and the product's jars replaced by the ones built from source. The step 3 product was checked: all 65 jars equal its build.
