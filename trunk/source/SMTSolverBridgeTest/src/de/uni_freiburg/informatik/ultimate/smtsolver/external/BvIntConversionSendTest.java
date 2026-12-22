/*
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 * Copyright (C) 2026 LMU Munich
 *
 * This file is part of the ULTIMATE SMTSolverBridge.
 *
 * The ULTIMATE SMTSolverBridge is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SMTSolverBridge is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SMTSolverBridge. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SMTSolverBridge, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SMTSolverBridge grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.smtsolver.external;

import java.io.File;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.List;
import java.util.Map;

import org.junit.Assert;
import org.junit.Assume;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.Annotation;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.FormulaLet;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBConstants;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.smtinterpol.model.ConstantTermNormalizer;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests that the conversions between bit-vectors and integers are sent under the names of the solver.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class BvIntConversionSendTest {

	private static final String Z3 = "z3 SMTLIB2_COMPLIANT=true -memory:2024 -smt2 -in";
	private static final String CVC5 = "cvc5 --incremental --print-success --lang smt";
	private static final String MATHSAT = "mathsat -theory.fp.to_bv_overflow_mode=1 -theory.fp.minmax_zero_mode=4 "
			+ "-theory.bv.div_by_zero_mode=1 -unsat_core_generation=3";
	private static final String BITWUZLA = "bitwuzla";

	private Script mScript;
	private Term mX;
	private Term mI;

	@Before
	public void setUp() {
		mScript = new NoopScript();
		declare(mScript);
		mX = mScript.term("x");
		mI = mScript.term("i");
	}

	private static void declare(final Script script) {
		script.setLogic(Logics.ALL);
		script.declareFun("x", Script.EMPTY_SORT_ARRAY, bv8(script));
		script.declareFun("i", Script.EMPTY_SORT_ARRAY, script.sort("Int"));
	}

	private static Sort bv8(final Script script) {
		return script.sort("BitVec", new String[] { "8" });
	}

	private static Term bv2nat(final Script script, final Term bitvector) {
		return script.term(BvIntConversionDialect.BV2NAT, bitvector);
	}

	private static Term nat2bv(final Script script, final int width, final Term integer) {
		return script.term(BvIntConversionDialect.NAT2BV, new String[] { Integer.toString(width) }, null, integer);
	}

	/**
	 * {@code (= ((_ nat2bv 8) (+ (bv2nat x) i)) x)}
	 */
	private static Term roundTrip(final Script script) {
		final Term x = script.term("x");
		return script.term("=", nat2bv(script, 8, script.term("+", bv2nat(script, x), script.term("i"))), x);
	}

	private static String print(final Term term, final BvIntConversionDialect dialect) {
		final StringBuilder sb = new StringBuilder();
		new BvIntConversionPrintTerm(dialect, "test").append(sb, term);
		return sb.toString();
	}

	private static boolean onPath(final String command) {
		final String binary = command.split(" ")[0];
		for (final String dir : System.getenv("PATH").split(File.pathSeparator)) {
			if (new File(dir, binary).canExecute()) {
				return true;
			}
		}
		return false;
	}

	private static Scriptor createSolver(final String command, final File dump) throws IOException {
		Assume.assumeTrue(command + " is not on the PATH", onPath(command));
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		final ILogger logger = services.getLoggingService().getLogger(BvIntConversionSendTest.class);
		return new Scriptor(command, logger, services, command.split(" ")[0], dump.getAbsolutePath());
	}

	private static File dumpFile() throws IOException {
		final File dump = File.createTempFile("bvint", ".smt2");
		dump.deleteOnExit();
		return dump;
	}

	private static String read(final File dump) throws IOException {
		return Files.readString(dump.toPath(), StandardCharsets.UTF_8);
	}

	private static int count(final String text, final String part) {
		int result = 0;
		for (int i = text.indexOf(part); i >= 0; i = text.indexOf(part, i + 1)) {
			result++;
		}
		return result;
	}

	// ---------------------------------------------------------------------------------------------------------------
	// printing
	// ---------------------------------------------------------------------------------------------------------------

	@Test
	public void printInEveryDialect() {
		final Term term = roundTrip(mScript);
		Assert.assertEquals("(= ((_ nat2bv 8) (+ (bv2nat x) i)) x)", print(term, BvIntConversionDialect.SMTINTERPOL));
		Assert.assertEquals("(= ((_ int2bv 8) (+ (bv2nat x) i)) x)", print(term, BvIntConversionDialect.Z3_CVC));
		Assert.assertEquals("(= ((_ to_bv 8) (+ (ubv_to_int x) i)) x)", print(term, BvIntConversionDialect.MATHSAT));
		// without conversions the text is that of PrintTerm
		final Term plain = mScript.term("bvadd", mX, mX);
		Assert.assertEquals(plain.toStringDirect(), print(plain, BvIntConversionDialect.MATHSAT));
	}

	@Test
	public void keepVariableNamedLikeConversion() {
		final TermVariable variable = mScript.variable(BvIntConversionDialect.BV2NAT, mScript.sort("Int"));
		final Term term = mScript.quantifier(QuantifiedFormula.FORALL, new TermVariable[] { variable },
				mScript.term("=", variable, bv2nat(mScript, mX)));
		Assert.assertEquals("(forall ((bv2nat Int)) (= bv2nat (ubv_to_int x)))",
				print(term, BvIntConversionDialect.MATHSAT));
	}

	@Test
	public void printUnderLetAndAnnotation() {
		final Term shared = bv2nat(mScript, mX);
		final Term sum = mScript.term("+", shared, shared, mI);
		final Term letted = new FormulaLet().let(mScript.term("=", sum, shared));
		Assert.assertEquals("(let ((.cse0 (ubv_to_int x))) (= (+ .cse0 .cse0 i) .cse0))",
				print(letted, BvIntConversionDialect.MATHSAT));
		final Term named = mScript.annotate(mScript.term("=", nat2bv(mScript, 8, mI), mX),
				new Annotation(":named", "n"));
		Assert.assertEquals("(! (= ((_ to_bv 8) i) x) :named n)", print(named, BvIntConversionDialect.MATHSAT));
	}

	@Test(expected = IllegalStateException.class)
	public void refuseConversionWithoutDialect() {
		print(bv2nat(mScript, mX), null);
	}

	// ---------------------------------------------------------------------------------------------------------------
	// detection
	// ---------------------------------------------------------------------------------------------------------------

	private static boolean foundByLet(final Term term) {
		final BvIntConversionDetector.Let let = new BvIntConversionDetector.Let();
		let.let(term);
		return let.foundConversion();
	}

	@Test
	public void detectConversions() {
		final Term plain = mScript.term("=", mScript.term("bvadd", mX, mX), mX);
		Assert.assertFalse(BvIntConversionDetector.contains(plain));
		Assert.assertFalse(foundByLet(plain));
		Assert.assertFalse(foundByLet(mI));

		final Term root = bv2nat(mScript, mX);
		Assert.assertTrue(BvIntConversionDetector.contains(root));
		Assert.assertTrue(foundByLet(root));

		final Term nested = roundTrip(mScript);
		Assert.assertTrue(BvIntConversionDetector.contains(plain, nested));
		Assert.assertTrue(foundByLet(nested));

		final Term named = mScript.annotate(mScript.term("=", nat2bv(mScript, 8, mI), mX),
				new Annotation(":named", "n"));
		Assert.assertTrue(BvIntConversionDetector.contains(named));
		Assert.assertTrue(foundByLet(mScript.term("and", named, plain)));
	}

	@Test
	public void detectConversionInPattern() {
		final TermVariable y = mScript.variable("y", bv8(mScript));
		final Term body = mScript.term("=", y, mX);
		final Term pattern = mScript.annotate(body, new Annotation(":pattern", new Term[] { bv2nat(mScript, y) }));
		final Term quantified = mScript.quantifier(QuantifiedFormula.FORALL, new TermVariable[] { y }, pattern);
		Assert.assertTrue(BvIntConversionDetector.contains(quantified));
		Assert.assertTrue(foundByLet(mScript.term("and", quantified, mScript.term("=", mX, mX))));
	}

	/**
	 * 100000 levels with conversions on each, more than 2^100000 characters without lets: detection and printing stay
	 * linear.
	 */
	@Test(timeout = 60_000)
	public void longChainWithConversions() throws IOException {
		final int levels = 100_000;
		Term term = mX;
		for (int i = 0; i < levels; i++) {
			term = nat2bv(mScript, 8, mScript.term("+", bv2nat(mScript, term), bv2nat(mScript, term)));
		}
		final Term chain = mScript.term("=", term, mX);
		Assert.assertTrue(BvIntConversionDetector.contains(chain));
		final BvIntConversionDetector.Let let = new BvIntConversionDetector.Let();
		final Term letted = let.let(chain);
		Assert.assertTrue(let.foundConversion());
		final long[] length = { 0 };
		final Appendable counter = new Appendable() {
			@Override
			public Appendable append(final CharSequence csq) {
				length[0] += csq.length();
				return this;
			}

			@Override
			public Appendable append(final CharSequence csq, final int start, final int end) {
				length[0] += end - start;
				return this;
			}

			@Override
			public Appendable append(final char c) {
				length[0]++;
				return this;
			}
		};
		SmtCommandUtils.AssertCommand.writeLetted(counter,
				new BvIntConversionPrintTerm(BvIntConversionDialect.MATHSAT, "test"), letted);
		Assert.assertTrue("length " + length[0], length[0] > levels && length[0] < 100L * levels);
	}

	@Test(expected = SMTLIBException.class)
	public void rejectUnknownSolver() {
		BvIntConversionDialect.fromSolverName("Yices", "yices");
	}

	@Test
	public void knowSolverNames() {
		Assert.assertEquals(BvIntConversionDialect.Z3_CVC, BvIntConversionDialect.fromSolverName("Z3", "z3"));
		Assert.assertEquals(BvIntConversionDialect.Z3_CVC, BvIntConversionDialect.fromSolverName("cvc5", "cvc5"));
		Assert.assertEquals(BvIntConversionDialect.Z3_CVC, BvIntConversionDialect.fromSolverName("cvc4", "cvc4"));
		Assert.assertEquals(BvIntConversionDialect.MATHSAT,
				BvIntConversionDialect.fromSolverName("MathSAT5", "mathsat"));
		Assert.assertEquals(BvIntConversionDialect.SMTINTERPOL,
				BvIntConversionDialect.fromSolverName("SMTInterpol", "smtinterpol"));
	}

	// ---------------------------------------------------------------------------------------------------------------
	// solvers
	// ---------------------------------------------------------------------------------------------------------------

	/**
	 * x = 300 modulo 256 = 44, with the conversions in an assertion, a definition, and get-value.
	 */
	private static void checkWithSolver(final String command, final String nat2bvName, final String bv2natName)
			throws IOException {
		final File dump = dumpFile();
		final Scriptor solver = createSolver(command, dump);
		try {
			// MathSAT wants the options before the logic
			solver.setOption(SMTLIBConstants.PRODUCE_MODELS, true);
			declare(solver);
			final Sort intSort = solver.sort("Int");
			final TermVariable a = solver.variable("a", intSort);
			solver.defineFun("wrap", new TermVariable[] { a }, bv8(solver), nat2bv(solver, 8, a));
			final Term x = solver.term("x");
			final Term i = solver.term("i");
			solver.assertTerm(solver.term("=", i, solver.numeral(BigInteger.valueOf(300))));
			solver.assertTerm(solver.term("=", solver.term("wrap", i), x));
			Assert.assertEquals(LBool.SAT, solver.checkSat());
			final Term unsigned = bv2nat(solver, x);
			// z = -1 modulo 256; the term of get-value has no shared subterm, which cvc5 would answer with a let
			solver.declareFun("z", Script.EMPTY_SORT_ARRAY, bv8(solver));
			solver.assertTerm(solver.term("=", solver.term("z"), nat2bv(solver, 8,
					solver.term("-", solver.numeral(BigInteger.ONE)))));
			Assert.assertEquals(LBool.SAT, solver.checkSat());
			final Term signed = TermParseUtils.parseTerm(solver, "(sbv_to_int z)");
			final Map<Term, Term> values = solver.getValue(new Term[] { x, unsigned, signed });
			Assert.assertEquals(values.toString(), BigInteger.valueOf(44), toBigInteger(values.get(unsigned)));
			Assert.assertEquals(values.toString(), BigInteger.valueOf(-1), toBigInteger(values.get(signed)));
			Assert.assertEquals(LBool.UNSAT,
					solver.checkSatAssuming(solver.term("distinct", unsigned, solver.numeral(BigInteger.valueOf(44)))));
		} finally {
			solver.exit();
		}
		final String sent = read(dump);
		Assert.assertEquals(sent, 1, count(sent, "(get-info :name)"));
		Assert.assertTrue(sent, sent.contains("(_ " + nat2bvName + " 8)"));
		Assert.assertTrue(sent, sent.contains("(" + bv2natName + " x)"));
		if (!nat2bvName.equals(BvIntConversionDialect.NAT2BV)) {
			Assert.assertFalse(sent, sent.contains(BvIntConversionDialect.NAT2BV));
		}
		if (!bv2natName.equals(BvIntConversionDialect.BV2NAT)) {
			Assert.assertFalse(sent, sent.contains(BvIntConversionDialect.BV2NAT));
		}
	}

	private static BigInteger toBigInteger(final Term value) {
		if (value == null) {
			return null;
		}
		final Term normalized = new ConstantTermNormalizer().transform(value);
		return ((Rational) ((ConstantTerm) normalized).getValue()).numerator();
	}

	@Test
	public void z3() throws IOException {
		checkWithSolver(Z3, "int2bv", "bv2nat");
	}

	@Test
	public void cvc5() throws IOException {
		checkWithSolver(CVC5, "int2bv", "bv2nat");
	}

	@Test
	public void mathsat() throws IOException {
		checkWithSolver(MATHSAT, "to_bv", "ubv_to_int");
	}

	/**
	 * Without conversions the solver is not asked for its name.
	 */
	@Test
	public void noGetInfoWithoutConversions() throws IOException {
		final File dump = dumpFile();
		final Scriptor z3 = createSolver(Z3, dump);
		try {
			declare(z3);
			z3.assertTerm(z3.term("=", z3.term("bvadd", z3.term("x"), z3.term("x")), z3.term("x")));
			Assert.assertEquals(LBool.SAT, z3.checkSat());
		} finally {
			z3.exit();
		}
		Assert.assertFalse(read(dump).contains("get-info"));
	}

	/**
	 * The non-incremental scriptor sends all commands again for each check-sat.
	 */
	@Test
	public void nonIncrementalZ3() throws IOException {
		Assume.assumeTrue(onPath(Z3));
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		final ILogger logger = services.getLoggingService().getLogger(BvIntConversionSendTest.class);
		final NonIncrementalScriptor z3 = new NonIncrementalScriptor(Z3, logger, services, "z3", false, null, null, null);
		try {
			declare(z3);
			z3.assertTerm(z3.term("=", nat2bv(z3, 8, z3.numeral(BigInteger.valueOf(-1))), z3.term("x")));
			Assert.assertEquals(LBool.SAT, z3.checkSat());
			z3.assertTerm(z3.term("distinct", z3.term("x"), z3.hexadecimal("#xff")));
			Assert.assertEquals(LBool.UNSAT, z3.checkSat());
		} finally {
			z3.exit();
		}
	}

	/**
	 * A restarted solver keeps its names, and gets the definitions with conversions under them.
	 */
	@Test
	public void restartZ3() throws IOException {
		final File dump = dumpFile();
		final Scriptor z3 = createSolver(Z3, dump);
		try {
			declare(z3);
			final TermVariable a = z3.variable("a", z3.sort("Int"));
			final Term definition = nat2bv(z3, 8, a);
			z3.defineFun("wrap", new TermVariable[] { a }, bv8(z3), definition);
			final Sort intSort = z3.sort("Int");
			z3.restartAndReplayCommands(List.of(
					(out, pt) -> out.append(
							SmtCommandUtils.DeclareFunCommand.buildString("x", Script.EMPTY_SORT_ARRAY, bv8(z3))),
					(out, pt) -> out.append(
							SmtCommandUtils.DeclareFunCommand.buildString("i", Script.EMPTY_SORT_ARRAY, intSort)),
					(out, pt) -> SmtCommandUtils.DefineFunCommand.write(out, pt, "wrap", new TermVariable[] { a },
							bv8(z3), definition)));
			z3.assertTerm(z3.term("distinct", z3.term("wrap", z3.numeral(BigInteger.valueOf(256))),
					nat2bv(z3, 8, z3.numeral(BigInteger.ZERO))));
			Assert.assertEquals(LBool.UNSAT, z3.checkSat());
		} finally {
			z3.exit();
		}
		// the dump starts anew with the restarted solver, which was not asked again
		final String sent = read(dump);
		Assert.assertFalse(sent, sent.contains("get-info"));
		Assert.assertTrue(sent, sent.contains("(define-fun wrap ((a Int)) (_ BitVec 8) ((_ int2bv 8) a))"));
	}

	/**
	 * Bitwuzla has no integers: a conversion gives a clear error, not a broken connection.
	 */
	@Test
	public void bitwuzlaRefusesConversions() throws IOException {
		final Scriptor bitwuzla = createSolver(BITWUZLA, dumpFile());
		try {
			bitwuzla.setLogic(Logics.QF_BV);
			bitwuzla.declareFun("x", Script.EMPTY_SORT_ARRAY, bv8(bitwuzla));
			bitwuzla.assertTerm(bitwuzla.term("=", bv2nat(bitwuzla, bitwuzla.term("x")),
					bitwuzla.numeral(BigInteger.ONE)));
			Assert.fail("bitwuzla accepted bv2nat");
		} catch (final SMTLIBException e) {
			Assert.assertTrue(e.getMessage(), e.getMessage().contains("is not known to support the conversions"));
		} finally {
			bitwuzla.exit();
		}
	}
}
