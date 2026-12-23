/*
 * Copyright (C) 2026 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtilsTest Library.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtilsTest Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtilsTest Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtilsTest Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.modelcheckerutils.smt;

import java.io.IOException;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.TverEqualityPropagation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.UnfTransformer;
import de.uni_freiburg.informatik.ultimate.logic.FormulaUnLet;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests for {@link TverEqualityPropagation}. Each test checks that the result is equivalent to the input under the
 * context and that the result is syntactically equal to the expected result (both in Ultimate normal form).
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class TverEqualityPropagationTest {
	private static final LogLevel LOG_LEVEL = LogLevel.INFO;
	private static final String SOLVER_COMMAND = "z3 SMTLIB2_COMPLIANT=true -memory:2024 -smt2 -in";

	private IUltimateServiceProvider mServices;
	private Script mScript;
	private ManagedScript mMgdScript;

	@Before
	public void setUp() throws IOException {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LOG_LEVEL);
		mScript = UltimateMocks.createSolver(SOLVER_COMMAND, LOG_LEVEL);
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
		for (final FunDecl funDecl : FUN_DECLS) {
			funDecl.declareFuns(mScript);
		}
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	private static final FunDecl[] FUN_DECLS = { new FunDecl(SmtSortUtils::getIntSort, "x", "y", "z", "u"),
			new FunDecl(SmtSortUtils::getBoolSort, "p", "q"),
			new FunDecl(QuantifierEliminationTest::getArrayIntIntSort, "a", "b"), };

	@Test
	public void transitivity() {
		runTest("(and (= x y) (= y 5))", "(< x z)", "(< 5 z)");
	}

	@Test
	public void equalityBecomesTrue() {
		runTest("(and (= x u) (= y u))", "(= x y)", "true");
	}

	@Test
	public void inequalityBecomesFalse() {
		runTest("(= x y)", "(< x y)", "false");
	}

	@Test
	public void congruence() {
		runTest("(and (= x y) (= (select a x) 5))", "(< (select a y) z)", "(< 5 z)");
	}

	@Test
	public void congruenceTwoSteps() {
		runTest("(and (= x y) (= (select a x) u) (= (select b u) 7))", "(< (select b (select a y)) z)", "(< 7 z)");
	}

	@Test
	public void representativeContainsNoMemberOfItsClass() {
		runTest("(= x (select a x))", "(< (select a x) z)", "(< x z)");
	}

	@Test
	public void arrayEquality() {
		runTest("(and (= a b) (= (select b x) 3))", "(< (select a x) z)", "(< 3 z)");
	}

	@Test
	public void arithmeticCongruence() {
		runTest("(and (= x y) (= (* 2 x) z))", "(< (* 2 y) u)", "(< z u)");
	}

	@Test
	public void simplification() {
		runTest("(and (= x 5) (= y (+ x 1)))", "(< y z)", "(< 6 z)");
	}

	@Test
	public void simplificationOfQueryTerm() {
		runTest("(= x 5)", "(< (+ x 1) z)", "(< 6 z)");
	}

	@Test
	public void booleanEqualitiesAreIgnored() {
		runTest("(= p q)", "(and q (< x z))", "(and q (< x z))");
	}

	@Test
	public void disequalitiesOnly() {
		runTest("(not (= x y))", "(< x z)", "(< x z)");
	}

	@Test
	public void noDescentIntoQuantifiedFormulas() {
		runTest("(= x 5)", "(exists ((v Int)) (< v x))", "(exists ((v Int)) (< v x))");
	}

	/**
	 * Inconsistent context, we keep the input.
	 */
	@Test
	public void inconsistentContext() {
		runTest("(and (= x y) (= y u) (not (= x u)))", "(< x z)", "(< x z)");
	}

	@Test
	public void sumAsSubterm() {
		runTest("(= (+ x y) 3)", "(< (+ x y) z)", "(< 3 z)");
	}

	/**
	 * Limitation: We replace only syntactic subterms. `(+ x y)` is not a subterm of the flat sum `(+ x y u)`.
	 */
	@Test
	public void onlySyntacticSubterms() {
		runTest("(= (+ x y) 3)", "(< (+ x y u) z)", "(< (+ x y u) z)");
	}

	@Test
	public void leafDistinctLiterals() {
		runLeafTest("(= x 3)", "(= x 4)", "false");
	}

	@Test
	public void leafEqualityImplied() {
		runLeafTest("(and (= x u) (= y u))", "(not (= y x))", "false");
	}

	@Test
	public void leafDisequalityOnly() {
		runLeafTest("(not (= x y))", "(= y x)", "false");
	}

	@Test
	public void leafDisequalityViaLiterals() {
		runLeafTest("(and (= (select a x) 3) (= (select a y) 4))", "(= (select a x) (select a y))", "false");
	}

	@Test
	public void leafBooleanFact() {
		// Not a leaf, but its canonicalization is `false`.
		runLeafTest("(and p (not q))", "(and p q)", "false");
		runLeafTest("(and p (not q))", "p", "true");
		runLeafTest("(and p (not q))", "q", "false");
	}

	@Test
	public void leafBooleanFactViaCongruence() {
		runLeafTest("(and (= x y) (< (select a x) z))", "(< (select a y) z)", "true");
		runLeafTest("(and (= x y) (not (< (select a x) z)))", "(< (select a y) z)", "false");
	}

	@Test
	public void leafBooleanEquality() {
		runLeafTest("(and (= p q) q)", "p", "true");
	}

	@Test
	public void leafSimplification() {
		runLeafTest("(and (= x 5) (= y (+ x 1)))", "(= y 6)", "true");
	}

	@Test
	public void leafUnknown() {
		runLeafTest("(= x y)", "(< x z)", null);
	}

	@Test
	public void leafInconsistentContext() {
		runLeafTest("(and (= x 3) (= x y) (= y 4))", "(< x z)", null);
	}

	private Term parse(final String term) {
		final Term parsed = TermParseUtils.parseTerm(mScript, term);
		return UnfTransformer.apply(mScript, new FormulaUnLet().transform(parsed));
	}

	private void runTest(final String contextAsString, final String termAsString, final String expectedAsString) {
		final Term context = parse(contextAsString);
		final Term term = parse(termAsString);
		final Term expected = parse(expectedAsString);
		final Term result = TverEqualityPropagation.apply(mMgdScript, context, term);
		final LBool equivalent = SmtUtils.checkEquivalenceUnderAssumption(result, term, context, mScript);
		Assert.assertEquals("Not equivalent under context. Result: " + result, LBool.UNSAT, equivalent);
		Assert.assertEquals(expected, result);
	}

	/**
	 * @param expectedAsString
	 *            "true" if the context implies the leaf, "false" if the context implies the negation of the leaf, null
	 *            if we expect that the leaf check fails
	 */
	private void runLeafTest(final String contextAsString, final String leafAsString, final String expectedAsString) {
		final Term context = parse(contextAsString);
		final Term leaf = parse(leafAsString);
		final Term result = TverEqualityPropagation.construct(mMgdScript, context, true).checkLeaf(leaf);
		if (result != null) {
			final Term implied = (SmtUtils.isTrueLiteral(result) ? leaf : SmtUtils.not(mScript, leaf));
			final LBool sat = SmtUtils.checkSatTerm(mScript, SmtUtils.and(mScript, context, SmtUtils.not(mScript, implied)));
			Assert.assertEquals("Leaf check unsound. Result: " + result, LBool.UNSAT, sat);
		}
		Assert.assertEquals(expectedAsString == null ? null : parse(expectedAsString), result);
	}
}
