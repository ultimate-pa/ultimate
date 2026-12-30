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

import org.junit.Assert;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.PrintTerm;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBConstants;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests that commands are streamed into the solver with the same text as before, and that this works for terms whose
 * text without lets is far too large for a {@link String}.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class StreamedCommandTest {

	private static final String Z3 = "z3 SMTLIB2_COMPLIANT=true -memory:2024 -smt2 -in";
	private static final String NL = System.lineSeparator();

	/**
	 * Counts the characters appended to it and throws them away.
	 */
	private static final class CountingAppendable implements Appendable {
		private long mLength;

		@Override
		public Appendable append(final CharSequence csq) {
			mLength += csq.length();
			return this;
		}

		@Override
		public Appendable append(final CharSequence csq, final int start, final int end) {
			mLength += end - start;
			return this;
		}

		@Override
		public Appendable append(final char c) {
			mLength++;
			return this;
		}
	}

	private static Scriptor createZ3(final String dumpFile) throws IOException {
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		final ILogger logger = services.getLoggingService().getLogger(StreamedCommandTest.class);
		return new Scriptor(Z3, logger, services, "z3", dumpFile);
	}

	private static Sort bv32(final Script script) {
		return script.sort("BitVec", new String[] { "32" });
	}

	/**
	 * @return {@code x} doubled {@code levels} times, as a DAG with {@code levels} nodes whose text without lets has
	 *         more than 2^levels characters
	 */
	private static Term doublingChain(final Script script, final Term x, final int levels) {
		Term term = x;
		for (int i = 0; i < levels; i++) {
			term = script.term("bvadd", term, term);
		}
		return term;
	}

	/**
	 * The text that reaches the solver is the text Ultimate built before commands were streamed: compare the dump of
	 * the solver input with strings built the old way.
	 */
	@Test
	public void streamedTextIsUnchanged() throws IOException {
		final File dump = File.createTempFile("streamed", ".smt2");
		dump.deleteOnExit();
		final Scriptor z3 = createZ3(dump.getAbsolutePath());
		final Term assertion;
		final Term[] values;
		final Term simplified;
		try {
			z3.setLogic(Logics.ALL);
			z3.setOption(SMTLIBConstants.PRODUCE_MODELS, true);
			z3.declareFun("x", Script.EMPTY_SORT_ARRAY, bv32(z3));
			z3.declareFun("i", Script.EMPTY_SORT_ARRAY, z3.sort("Int"));
			z3.declareFun("b", Script.EMPTY_SORT_ARRAY, z3.sort("Bool"));
			final TermVariable a = z3.variable("a", z3.sort("Int"));
			z3.defineFun("twice", new TermVariable[] { a }, z3.sort("Int"), z3.term("+", a, a));
			final Term x = z3.term("x");
			final Term i = z3.term("i");
			// shared subterm, so that the assertion is printed with a let
			final Term shared = z3.term("bvadd", x, x);
			assertion = z3.term("and", z3.term("=", z3.term("bvmul", shared, shared), shared),
					z3.term(">", z3.term("twice", i), z3.numeral(BigInteger.ONE)));
			z3.assertTerm(assertion);
			Assert.assertEquals(LBool.SAT, z3.checkSatAssuming(z3.term("b")));
			values = new Term[] { x, i };
			z3.getValue(values);
			simplified = z3.term("+", i, i);
			z3.simplify(simplified);
		} finally {
			z3.exit();
		}
		final String sent = Files.readString(dump.toPath(), StandardCharsets.UTF_8);
		Assert.assertTrue(sent, sent.contains("(define-fun twice ((a Int)) Int (+ a a))" + NL + NL));
		Assert.assertTrue(sent, sent.contains("(assert " + assertion.toString() + ")" + NL + NL));
		Assert.assertTrue(sent, sent.contains("(let ((.cse0 (bvadd x x))) "));
		Assert.assertTrue(sent, sent.contains("(check-sat-assuming (b))" + NL + NL));
		Assert.assertTrue(sent, sent.contains("(get-value (x i))" + NL + NL));
		Assert.assertTrue(sent, sent.contains("(simplify " + simplified.toString() + ")" + NL + NL));
	}

	/**
	 * The streamed assertion of a small chain is the assertion as Ultimate prints it.
	 */
	@Test
	public void streamedAssertionEqualsString() throws IOException {
		final Script script = new NoopScript();
		script.setLogic(Logics.ALL);
		script.declareFun("x", Script.EMPTY_SORT_ARRAY, bv32(script));
		final Term chain = script.term("=", doublingChain(script, script.term("x"), 3), script.term("x"));
		final StringBuilder sb = new StringBuilder();
		SmtCommandUtils.AssertCommand.write(sb, new PrintTerm(), chain);
		Assert.assertEquals("(assert " + chain.toString() + ")", sb.toString());
		Assert.assertEquals(sb.toString(), SmtCommandUtils.AssertCommand.buildString(chain));
	}

	/**
	 * A chain of 100000 doublings has a text of more than 2^100000 characters without lets. Streamed with lets, its
	 * length is linear in the chain.
	 */
	@Test(timeout = 60_000)
	public void streamLongChain() throws IOException {
		final int levels = 100_000;
		final Script script = new NoopScript();
		script.setLogic(Logics.ALL);
		script.declareFun("x", Script.EMPTY_SORT_ARRAY, bv32(script));
		final Term x = script.term("x");
		final Term chain = script.term("=", doublingChain(script, x, levels), x);
		final CountingAppendable out = new CountingAppendable();
		SmtCommandUtils.AssertCommand.write(out, new PrintTerm(), chain);
		// one let per level, each shorter than 60 characters
		Assert.assertTrue("length " + out.mLength, out.mLength > levels && out.mLength < 60L * levels);
	}

	/**
	 * Z3 receives a long chain: doubling x 2000 times gives 0 modulo 2^32.
	 */
	@Test(timeout = 120_000)
	public void assertLongChainToZ3() throws IOException {
		final Scriptor z3 = createZ3(null);
		try {
			z3.setLogic(Logics.QF_BV);
			z3.declareFun("x", Script.EMPTY_SORT_ARRAY, bv32(z3));
			final Term chain = doublingChain(z3, z3.term("x"), 2000);
			z3.assertTerm(z3.term("not", z3.term("=", chain, z3.hexadecimal("#x00000000"))));
			Assert.assertEquals(LBool.UNSAT, z3.checkSat());
		} finally {
			z3.exit();
		}
	}

	/**
	 * A restarted solver gets the declarations and definitions streamed again.
	 */
	@Test
	public void restartAndReplayCommands() throws IOException {
		final Scriptor z3 = createZ3(null);
		try {
			z3.setLogic(Logics.ALL);
			final Sort intSort = z3.sort("Int");
			z3.declareFun("i", Script.EMPTY_SORT_ARRAY, intSort);
			final TermVariable a = z3.variable("a", intSort);
			final Term definition = z3.term("+", a, a);
			z3.defineFun("twice", new TermVariable[] { a }, intSort, definition);
			z3.restartAndReplayCommands(List.of(
					(out, pt) -> out.append(SmtCommandUtils.DeclareFunCommand.buildString("i",
							Script.EMPTY_SORT_ARRAY, intSort)),
					(out, pt) -> SmtCommandUtils.DefineFunCommand.write(out, pt, "twice", new TermVariable[] { a },
							intSort, definition)));
			z3.assertTerm(z3.term("=", z3.term("twice", z3.term("i")), z3.numeral(BigInteger.valueOf(3))));
			Assert.assertEquals(LBool.UNSAT, z3.checkSat());
		} finally {
			z3.exit();
		}
	}
}
