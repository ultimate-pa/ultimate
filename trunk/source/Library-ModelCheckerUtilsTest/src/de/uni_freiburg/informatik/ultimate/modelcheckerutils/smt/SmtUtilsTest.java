/*
 * Copyright (C) 2018 Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 * Copyright (C) 2018 University of Freiburg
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

import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.TermTransferrer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.QuantifierClassifier;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.Substitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.UnfTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.QuantifierUtils.Quantifier;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 *
 * @author Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 *
 */
public class SmtUtilsTest {

	private IUltimateServiceProvider mServices;
	private Script mScript;
	private ManagedScript mMgdScript;
	private ILogger mLogger;
	private Term mTrue;
	private Term mFalse;

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.DEBUG);
		mScript = UltimateMocks.createZ3Script(LogLevel.INFO);
		mLogger = mServices.getLoggingService().getLogger("lol");
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
		mTrue = mScript.term("true");
		mFalse = mScript.term("false");
	}

	@Test
	public void testSubstitutionWithLocalSimplification1() {
		final Sort intSort = SmtSortUtils.getIntSort(mScript);

		final String names = "ABCDE";
		final Term[] values = { mScript.term("-", mScript.numeral("1")), mScript.numeral("0"), mScript.numeral("2"),
				mScript.numeral("0"), mScript.numeral("0"), };
		final Map<Term, Term> substitutionMapping = new HashMap<>();
		for (int i = 0; i < names.length(); ++i) {
			final Term term = declareVar(String.valueOf(names.charAt(i)), intSort);
			if (i < values.length) {
				final Term value = values[i];
				final Term newValue = new UnfTransformer(mScript).transform(value);
				substitutionMapping.put(term, newValue);
			}
		}

		final Term input = TermParseUtils.parseTerm(mScript,
				"(and (<= A E) (or (and (= C 2) (<= D E) (<= B D) (not (= A D))) (= C 1) (and (<= C 1) (not (= C 2)) (not (= C 1)) (= C 3))))");

		final Term result = Substitution.apply(mMgdScript, substitutionMapping, input);
		final LBool isDistinct = SmtUtils.checkSatTerm(mScript, mScript.term("distinct", mTrue, result));
		final boolean isEqualToTrue = result.equals(mTrue);

		mLogger.info("Original:               " + input.toStringDirect());
		mLogger.info("Witness:                " + substitutionMapping.toString());
		mLogger.info("After Substitution:     " + result.toStringDirect());
		mLogger.info("(distinct true result): " + isDistinct);
		mLogger.info("isEqualToTrue:          " + isEqualToTrue);
		Assert.assertTrue(isDistinct == LBool.UNSAT && isEqualToTrue);
	}

	@Test
	public void testSubstitutionWithLocalSimplification2() {
		final Sort intSort = SmtSortUtils.getIntSort(mScript);

		final String names = "AB";
		final Term[] values = { mScript.term("-", mScript.numeral("1")), mScript.numeral("0") };
		final Map<Term, Term> substitutionMapping = new HashMap<>();
		for (int i = 0; i < names.length(); ++i) {
			final Term term = declareVar(String.valueOf(names.charAt(i)), intSort);
			if (i < values.length) {
				final Term value = values[i];
				final Term newValue = new UnfTransformer(mScript).transform(value);
				substitutionMapping.put(term, newValue);
			}
		}

		final Term input = TermParseUtils.parseTerm(mScript, "(= A B)");

		final Term result = Substitution.apply(mMgdScript, substitutionMapping, input);
		final LBool isDistinct = SmtUtils.checkSatTerm(mScript, mScript.term("distinct", mFalse, result));
		final boolean isEqualToFalse = result.equals(mFalse);

		mLogger.info("Original:                " + input.toStringDirect());
		mLogger.info("Witness:                 " + substitutionMapping.toString());
		mLogger.info("After Substitution:      " + result.toStringDirect());
		mLogger.info("(distinct false result): " + isDistinct);
		mLogger.info("isEqualToFalse:          " + isEqualToFalse);
		Assert.assertTrue(isDistinct == LBool.UNSAT && isEqualToFalse);
	}

	private Term declareVar(final String name, final Sort sort) {
		mScript.declareFun(name, new Sort[0], sort);
		return mScript.term(name);
	}

	/**
	 * 2019-11-24 Matthias: Small test that triggers the following Exception.
	 *
	 * <pre>
	 * SMTLIBException: Undeclared function symbol (const Int): de.uni_freiburg.informatik.ultimate.logic.NoopScript.term(NoopScript.java:478)]
	 * </pre>
	 */
	@Test
	public void constIntBug() {
		final HistoryRecordingScript hrs = new HistoryRecordingScript(mScript);
		final String inputAsString = "((as const (Array Int Int)) 0)";
		final Term inputAsTerm = TermParseUtils.parseTerm(mScript, inputAsString);
		new TermTransferrer(hrs, hrs, Collections.emptyMap(), true).transform(inputAsTerm);
	}

	@Test
	public void testQuantifierClassifierSimple() {
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		mScript.declareFun("P", new Sort[] { intSort, intSort, intSort, intSort }, SmtSortUtils.getBoolSort(mScript));
		final Term t = TermParseUtils.parseTerm(mScript, "(exists ((x Int) (y Int)) (P x y 0 0))");
		final QuantifierClassifier qc = new QuantifierClassifier();
		qc.checkTerm(t);
		final Set<List<Quantifier>> expected = Set.of(List.of(Quantifier.EXISTS));
		Assert.assertEquals(expected, qc.getLongestQuantSeqs());
	}

	@Test
	public void testQuantifierClassifierOnlyLongestSequencesCount() {
		// left conjunct: [EXISTS] right conjunct: [EXISTS, FORALL] one is a subsequence of the other, so only the
		// longest sequence is returned
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		mScript.declareFun("P", new Sort[] { intSort, intSort, intSort, intSort }, SmtSortUtils.getBoolSort(mScript));
		final Term t = TermParseUtils.parseTerm(mScript,
				"(and (exists ((x Int)) (P x 0 0 0)) (exists ((y Int)) (not (exists ((z Int)) (P z y 0 0)))))");
		final QuantifierClassifier qc = new QuantifierClassifier();
		qc.checkTerm(t);
		final Set<List<Quantifier>> expected = Set.of(List.of(Quantifier.EXISTS, Quantifier.FORALL));
		Assert.assertEquals("QuantifierClassifier should detect two sequences", expected, qc.getLongestQuantSeqs());
	}

	@Test
	public void testQuantifierClassifierAlternation() {
		// There is a negation: effective sequence: EXISTS, FORALL
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		mScript.declareFun("P", new Sort[] { intSort, intSort, intSort, intSort }, SmtSortUtils.getBoolSort(mScript));
		final Term t = TermParseUtils.parseTerm(mScript, "(exists ((x Int)) (not (exists ((y Int)) (P y x 0 0))))");
		final QuantifierClassifier qc = new QuantifierClassifier();
		qc.checkTerm(t);
		final Set<List<Quantifier>> expected = Set.of(List.of(Quantifier.EXISTS, Quantifier.FORALL));
		Assert.assertEquals(expected, qc.getLongestQuantSeqs());
	}

	@Test
	public void testQuantifierClassifierTwoSequencesAndDoubleNegation() {
		// left conjunct yields [EXISTS], right conjunct yields [FORALL] via negated exists, the doulbe negated forall
		// cannot be counted as another alternation
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		mScript.declareFun("P", new Sort[] { intSort, intSort, intSort, intSort }, SmtSortUtils.getBoolSort(mScript));
		final Term t = TermParseUtils.parseTerm(mScript,
				"(and (exists ((x Int)) (P x 0 0 0)) (not (exists ((y Int)) (not (forall ((x Int)) (P y x 0 0))))))");
		final QuantifierClassifier qc = new QuantifierClassifier();
		qc.checkTerm(t);
		final Set<List<Quantifier>> expected = Set.of(List.of(Quantifier.EXISTS), List.of(Quantifier.FORALL));
		Assert.assertEquals("QuantifierClassifier should detect EXISTS and FORALL singleton sequences", expected,
				qc.getLongestQuantSeqs());
	}

	@Test
	public void testPullCommonDisjuncts01() {
		final Sort boolSort = SmtSortUtils.getBoolSort(mScript);
		declareVar("A1", boolSort);
		declareVar("B1", boolSort);
		declareVar("C1", boolSort);
		final Term input = TermParseUtils.parseTerm(mScript, "(and (or A1 B1) (or A1 C1))");
		final Term result =
				SmtUtils.andWithExtendedLocalSimplification(mScript, true, Arrays.asList(SmtUtils.getConjuncts(input)));
		final Term expected = TermParseUtils.parseTerm(mScript, "(or (and C1 B1) A1)");
		Assert.assertEquals(expected, result);
	}

	@Test
	public void testPullCommonDisjuncts02() {
		final Sort boolSort = SmtSortUtils.getBoolSort(mScript);
		declareVar("A2", boolSort);
		declareVar("B2", boolSort);
		final Term input = TermParseUtils.parseTerm(mScript, "(and A2 (or A2 B2))");
		final Term result =
				SmtUtils.andWithExtendedLocalSimplification(mScript, true, Arrays.asList(SmtUtils.getConjuncts(input)));
		final Term expected = TermParseUtils.parseTerm(mScript, "A2");
		Assert.assertEquals(expected, result);
	}

	@Test
	public void testPullCommonDisjuncts03() {
		final Sort boolSort = SmtSortUtils.getBoolSort(mScript);
		declareVar("A3", boolSort);
		declareVar("B3", boolSort);
		declareVar("C3", boolSort);
		declareVar("D3", boolSort);
		final Term input = TermParseUtils.parseTerm(mScript, "(and (or A3 B3) (or C3 D3))");
		final Term result =
				SmtUtils.andWithExtendedLocalSimplification(mScript, true, Arrays.asList(SmtUtils.getConjuncts(input)));
		final Term expected = TermParseUtils.parseTerm(mScript, "(and (or C3 D3) (or A3 B3))");
		Assert.assertEquals(expected, result);
	}

	@Test
	public void testPullCommonConjuncts01() {
		final Sort boolSort = SmtSortUtils.getBoolSort(mScript);
		declareVar("A1", boolSort);
		declareVar("B1", boolSort);
		declareVar("C1", boolSort);
		final Term input = TermParseUtils.parseTerm(mScript, "(or (and A1 B1) (and A1 C1))");
		final Term result =
				SmtUtils.orWithExtendedLocalSimplification(mScript, true, Arrays.asList(SmtUtils.getDisjuncts(input)));
		final Term expected = TermParseUtils.parseTerm(mScript, "(and (or C1 B1) A1)");
		Assert.assertEquals(expected, result);
	}

	@Test
	public void testPullCommonConjuncts02() {
		final Sort boolSort = SmtSortUtils.getBoolSort(mScript);
		declareVar("A2", boolSort);
		declareVar("B2", boolSort);
		final Term input = TermParseUtils.parseTerm(mScript, "(or A2 (and A2 B2))");
		final Term result =
				SmtUtils.orWithExtendedLocalSimplification(mScript, true, Arrays.asList(SmtUtils.getDisjuncts(input)));
		final Term expected = TermParseUtils.parseTerm(mScript, "A2");
		Assert.assertEquals(expected, result);
	}

	@Test
	public void testPullCommonConjuncts03() {
		final Sort boolSort = SmtSortUtils.getBoolSort(mScript);
		declareVar("A3", boolSort);
		declareVar("B3", boolSort);
		declareVar("C3", boolSort);
		declareVar("D3", boolSort);
		final Term input = TermParseUtils.parseTerm(mScript, "(or (and A3 B3) (and C3 D3))");
		final Term result =
				SmtUtils.orWithExtendedLocalSimplification(mScript, true, Arrays.asList(SmtUtils.getDisjuncts(input)));
		final Term expected = TermParseUtils.parseTerm(mScript, "(or (and C3 D3) (and A3 B3))");
		Assert.assertEquals(expected, result);
	}

	// --- SmtUtils.not pushes the negation into inequalities ---

	@Test
	public void notOfBitvectorInequality() {
		final Sort bv8 = SmtSortUtils.getBitvectorSort(mScript, 8);
		declareVar("x", bv8);
		declareVar("y", bv8);
		assertNot("(bvult x y)", "(bvule y x)");
		assertNot("(bvsge x y)", "(bvslt x y)");
		assertNot("(bvugt x y)", "(bvule x y)");
	}

	@Test
	public void notOfBitvectorInequalityWithConstant() {
		final Sort bv8 = SmtSortUtils.getBitvectorSort(mScript, 8);
		declareVar("x", bv8);
		assertNot("(bvule x (_ bv5 8))", "(bvult (_ bv5 8) x)");
		assertNot("(bvslt (_ bv5 8) x)", "(bvsle x (_ bv5 8))");
	}

	/**
	 * At the minimum or maximum of the sort, a bitvector inequality collapses to an equality, a disequality, true or
	 * false.
	 */
	@Test
	public void notOfBitvectorInequalityAtSortBoundary() {
		final Sort bv8 = SmtSortUtils.getBitvectorSort(mScript, 8);
		declareVar("x", bv8);
		assertNot("(bvule x (_ bv0 8))", "(not (= (_ bv0 8) x))");
		// x - 255 = 0 in the normal form of PolynomialRelation, for 8 bit -255 is 1
		assertNot("(bvult x (_ bv255 8))", "(= (_ bv0 8) (bvadd (_ bv1 8) x))");
		assertNot("(bvule x (_ bv255 8))", "false");
	}

	@Test
	public void notOfIntInequality() {
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		declareVar("i", intSort);
		assertNot("(< i 1)", "(<= 1 i)");
	}

	/**
	 * Checks that {@link SmtUtils#not} returns {@code expected} for {@code input} and that the result is equivalent to
	 * the negation of {@code input}.
	 */
	private void assertNot(final String input, final String expected) {
		final Term inputTerm = TermParseUtils.parseTerm(mScript, input);
		final Term result = SmtUtils.not(mScript, inputTerm);
		Assert.assertEquals(input, TermParseUtils.parseTerm(mScript, expected), result);
		Assert.assertEquals(input, LBool.UNSAT,
				SmtUtils.checkEquivalence(mScript.term("not", inputTerm), result, mScript));
	}
}
