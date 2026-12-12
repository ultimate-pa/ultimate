/*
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

import org.hamcrest.MatcherAssert;
import org.hamcrest.core.IsEqual;
import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.SolvedBinaryRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.IBitvectorInequalityRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.IPolynomialRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialRelation;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Unit tests for {@link IBitvectorInequalityRelation}, exercised directly via its own {@code of(Script, Term)} entry
 * point since the shared {@code IPolynomialRelation} static factories deliberately never build this class (see the
 * comment above their declaration). Follows the same solver/script setup as {@link SimplificationTest}.
 *
 * @author Roman Vintonyak
 */
public class BitvectorInequalityRelationTest {

	private static final LogLevel LOG_LEVEL = LogLevel.INFO;
	private static final String SOLVER_COMMAND = "cvc5 --incremental --lang smt";
	private static final long TEST_TIMEOUT_MILLISECONDS = 20_000;

	private IUltimateServiceProvider mServices;
	private Script mScript;

	@Before
	public void setUp() throws IOException {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LOG_LEVEL);
		mServices.getProgressMonitorService().setDeadline(System.currentTimeMillis() + TEST_TIMEOUT_MILLISECONDS);
		mScript = new HistoryRecordingScript(UltimateMocks.createSolver(SOLVER_COMMAND, LOG_LEVEL));
		mScript.setLogic(Logics.ALL);
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	private void declare(final FunDecl[] funDecls) {
		for (final FunDecl funDecl : funDecls) {
			funDecl.declareFuns(mScript);
		}
	}

	private Term parse(final String formulaAsString) {
		return TermParseUtils.parseTerm(mScript, formulaAsString);
	}

	/**
	 * For relations that do not collapse at the sort boundary, the factory returns an
	 * {@link IBitvectorInequalityRelation}.
	 */
	private IBitvectorInequalityRelation bvRelationOf(final Term term) {
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, term);
		Assert.assertTrue("not a bitvector inequality: " + relation, relation instanceof IBitvectorInequalityRelation);
		return (IBitvectorInequalityRelation) relation;
	}

	private void assertToTermEquals(final IPolynomialRelation relation, final String expectedAsString) {
		final Term expected = parse(expectedAsString);
		MatcherAssert.assertThat(relation.toTerm(mScript), IsEqual.equalTo(expected));
	}

	@Test
	public void bvugeMirroredToBvule() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvuge x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		assertToTermEquals(relation, "(bvule y x)");
	}

	@Test
	public void bvugtMirroredToBvult() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvugt x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		assertToTermEquals(relation, "(bvult y x)");
	}

	@Test
	public void bvsgeMirroredToBvsle() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvsge x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		assertToTermEquals(relation, "(bvsle y x)");
	}

	@Test
	public void bvsgtMirroredToBvslt() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvsgt x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		assertToTermEquals(relation, "(bvslt y x)");
	}

	@Test
	public void bvultStaysUnmirrored() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvult x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		assertToTermEquals(relation, "(bvult x y)");
	}

	@Test
	public void isAffineForBareVariables() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvult x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		Assert.assertTrue(relation.isAffine());
	}

	@Test
	public void isVariableDistinguishesOccurringFromForeignVariables() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y", "z") };
		declare(funDecls);
		final Term input = parse("(bvult x y)");
		final Term foreignVar = parse("z");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		Assert.assertTrue(relation.isVariable(parse("x")));
		Assert.assertTrue(relation.isVariable(parse("y")));
		Assert.assertFalse(relation.isVariable(foreignVar));
	}

	@Test
	public void negateTwiceReturnsToCanonicalForm() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvuge x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		final IBitvectorInequalityRelation doubleNegated = relation.negate().negate();
		MatcherAssert.assertThat(doubleNegated.toTerm(mScript), IsEqual.equalTo(relation.toTerm(mScript)));
	}

	@Test
	public void isSimpleEqualityIsAlwaysNull() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvult x y)");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		Assert.assertNull(relation.isSimpleEquality(mScript));
	}

	@Test
	public void solveForSubjectSolvesBareVariableUpperBound() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final Term input = parse("(bvult x (_ bv5 8))");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		final SolvedBinaryRelation solved = relation.solveForSubject(mScript, parse("x"));
		Assert.assertNotNull(solved);
		MatcherAssert.assertThat(solved.getLeftHandSide(), IsEqual.equalTo(parse("x")));
		MatcherAssert.assertThat(solved.getRightHandSide(), IsEqual.equalTo(parse("(_ bv5 8)")));
		Assert.assertEquals(RelationSymbol.BVULT, solved.getRelationSymbol());
	}

	@Test
	public void solveForSubjectSolvesBareVariableLowerBoundAfterMirroring() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// canonicalizes to "(_ bv5 8) bvule x", i.e. the variable ends up on the right-hand side
		final Term input = parse("(bvuge x (_ bv5 8))");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		final SolvedBinaryRelation solved = relation.solveForSubject(mScript, parse("x"));
		Assert.assertNotNull(solved);
		MatcherAssert.assertThat(solved.getLeftHandSide(), IsEqual.equalTo(parse("x")));
		MatcherAssert.assertThat(solved.getRightHandSide(), IsEqual.equalTo(parse("(_ bv5 8)")));
		// "5 <=u x" solved for x reads "x >=u 5"
		Assert.assertEquals(RelationSymbol.BVUGE, solved.getRelationSymbol());
	}

	@Test
	public void solveForSubjectMirrorsSignedStrictLowerBound() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// canonicalizes to "5 <s x", i.e. the variable ends up on the right-hand side
		final Term input = parse("(bvsgt x (_ bv5 8))");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		final SolvedBinaryRelation solved = relation.solveForSubject(mScript, parse("x"));
		Assert.assertNotNull(solved);
		MatcherAssert.assertThat(solved.getLeftHandSide(), IsEqual.equalTo(parse("x")));
		MatcherAssert.assertThat(solved.getRightHandSide(), IsEqual.equalTo(parse("(_ bv5 8)")));
		Assert.assertEquals(RelationSymbol.BVSGT, solved.getRelationSymbol());
	}

	@Test
	public void solveForSubjectReturnsNullForWrongVariable() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvult x (_ bv5 8))");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		Assert.assertNull(relation.solveForSubject(mScript, parse("y")));
	}

	@Test
	public void solveForSubjectReturnsNullForCompoundSide() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final Term input = parse("(bvult (bvadd x y) (_ bv5 8))");
		final IBitvectorInequalityRelation relation = bvRelationOf(input);
		Assert.assertNull(relation.solveForSubject(mScript, parse("x")));
	}

	@Test
	public void solveForSubjectSolvesLhsWithoutConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		assertSolvesFor("(bvult x (bvadd y (_ bv1 8)))", "x", RelationSymbol.BVULT);
	}

	@Test
	public void solveForSubjectSolvesRhsWithoutConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		assertSolvesFor("(bvsle y x)", "x", RelationSymbol.BVSGE);
	}

	@Test
	public void solveForSubjectSolvesGreaterSymbolWithoutConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		// canonicalizes to "y bvule x", i.e. the variable ends up on the right-hand side
		assertSolvesFor("(bvuge x y)", "x", RelationSymbol.BVUGE);
	}

	@Test
	public void solveForSubjectSolvesBvnotWithConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		final SolvedBinaryRelation solved = assertSolvesFor("(bvult (bvnot x) (_ bv5 8))", "x", RelationSymbol.BVUGT);
		// the complement of 5 is 250
		MatcherAssert.assertThat(solved.getRightHandSide(), IsEqual.equalTo(parse("(_ bv250 8)")));
	}

	@Test
	public void solveForSubjectSolvesSignedBvnotWithConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertSolvesFor("(bvsle (_ bv5 8) (bvnot x))", "x", RelationSymbol.BVSLE);
	}

	@Test
	public void solveForSubjectSolvesBvnotWithoutConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		assertSolvesFor("(bvule (bvnot x) y)", "x", RelationSymbol.BVUGE);
	}

	@Test
	public void solveForSubjectReturnsNullIfSubjectOccursOnBothSides() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		Assert.assertNull(bvRelationOf(parse("(bvule x (bvadd x y))")).solveForSubject(mScript, parse("x")));
		Assert.assertNull(bvRelationOf(parse("(bvule (bvnot x) (bvadd x y))")).solveForSubject(mScript, parse("x")));
	}

	@Test
	public void solveForSubjectReturnsNullForOffset() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		// x + 1 <=u y and x <=u y - 1 differ for y = 0 (and for x = 255)
		Assert.assertNull(bvRelationOf(parse("(bvule (bvadd x (_ bv1 8)) y)")).solveForSubject(mScript, parse("x")));
	}

	@Test
	public void solveForSubjectReturnsNullForNegation() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		// -x reverses the order except at 0, hence -x <=u y cannot be solved for x
		Assert.assertNull(bvRelationOf(parse("(bvule (bvneg x) y)")).solveForSubject(mScript, parse("x")));
		Assert.assertNull(bvRelationOf(parse("(bvult (bvneg x) (_ bv5 8))")).solveForSubject(mScript, parse("x")));
	}

	@Test
	public void solveForSubjectReturnsNullForNonLinearSide() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		Assert.assertNull(bvRelationOf(parse("(bvule (bvmul x x) y)")).solveForSubject(mScript, parse("x")));
	}

	/**
	 * Checks that {@code formula} can be solved for {@code subject}, that the result has the expected symbol, and that
	 * the result is equivalent to {@code formula}.
	 */
	private SolvedBinaryRelation assertSolvesFor(final String formula, final String subject,
			final RelationSymbol expectedSymbol) {
		final Term subjectTerm = parse(subject);
		final SolvedBinaryRelation solved = bvRelationOf(parse(formula)).solveForSubject(mScript, subjectTerm);
		Assert.assertNotNull(formula, solved);
		MatcherAssert.assertThat(formula, solved.getLeftHandSide(), IsEqual.equalTo(subjectTerm));
		Assert.assertFalse(formula, SmtUtils.isSubterm(solved.getRightHandSide(), subjectTerm));
		Assert.assertEquals(formula, expectedSymbol, solved.getRelationSymbol());
		assertEquivalent(formula, parse(formula), solved.toTerm(mScript));
		return solved;
	}

	@Test(expected = UnsupportedOperationException.class)
	public void mulIsNotSupported() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final IBitvectorInequalityRelation relation = bvRelationOf(parse("(bvslt x y)"));
		relation.mul(mScript, Rational.MONE);
	}

	@Test
	public void alternativeRepresentationIsEquivalentForAllFourSymbols() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		// the solver checks all 8 bit values of x and y at once, the signed symbols included
		for (final String symbol : new String[] { "bvult", "bvule", "bvslt", "bvsle" }) {
			final IBitvectorInequalityRelation relation = bvRelationOf(parse("(" + symbol + " x y)"));
			final Term twin = relation.constructAlternativeRepresentation().toTerm(mScript);
			Assert.assertEquals(symbol, LBool.UNSAT,
					SmtUtils.checkEquivalence(twin, relation.toTerm(mScript), mScript));
		}
	}

	@Test
	public void alternativeRepresentationOfUnsignedUpperBoundIsBitwiseComplement() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// x <=u 5 is the same as ~x >=u ~5 = 250, i.e. 250 <=u ~x
		final IBitvectorInequalityRelation relation = bvRelationOf(parse("(bvule x (_ bv5 8))"));
		final Term twin = relation.constructAlternativeRepresentation().toTerm(mScript);
		final Term expected = parse("(bvule (_ bv250 8) (bvnot x))");
		Assert.assertEquals(LBool.UNSAT, SmtUtils.checkEquivalence(twin, expected, mScript));
	}

	@Test
	public void constantsAreFoldedToFalse() {
		final IPolynomialRelation relation =
				IBitvectorInequalityRelation.of(mScript, parse("(bvslt (_ bv0 8) (_ bv128 8))"));
		final Term falseTerm = mScript.term("false");
		Assert.assertEquals(LBool.UNSAT, SmtUtils.checkEquivalence(relation.toTerm(mScript), falseTerm, mScript));
	}

	@Test
	public void alternativeRepresentationOfAlternativeRepresentationIsOriginal() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final IBitvectorInequalityRelation relation = bvRelationOf(parse("(bvult x y)"));
		final Term twinOfTwin =
				relation.constructAlternativeRepresentation().constructAlternativeRepresentation().toTerm(mScript);
		Assert.assertEquals(LBool.UNSAT, SmtUtils.checkEquivalence(twinOfTwin, relation.toTerm(mScript), mScript));
	}

	@Test
	public void alternativeRepresentationIsEquivalentAtTheBoundaries() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// constants at the extremes of the 8 bit range (bv128 is -128 and bv127 is 127 when read signed)
		final String[] boundaryRelations = {
				// signed: always true, always false, and "everything except one value"
				// -128 <= x
				"(bvsle (_ bv128 8) x)",
				// x <= 127
				"(bvsle x (_ bv127 8))",
				// x < -128
				"(bvslt x (_ bv128 8))",
				// 127 < x
				"(bvslt (_ bv127 8) x)",
				// -128 < x, i.e. x != -128
				"(bvslt (_ bv128 8) x)",
				// x < 127, i.e. x != 127
				"(bvslt x (_ bv127 8))",
				// unsigned: the same six cases
				// 0 <= x
				"(bvule (_ bv0 8) x)",
				// x <= 255
				"(bvule x (_ bv255 8))",
				// x < 0
				"(bvult x (_ bv0 8))",
				// 255 < x
				"(bvult (_ bv255 8) x)",
				// 0 < x, i.e. x != 0
				"(bvult (_ bv0 8) x)",
				// x < 255, i.e. x != 255
				"(bvult x (_ bv255 8))", };
		for (final String formula : boundaryRelations) {
			final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse(formula));
			Assert.assertEquals(formula, LBool.UNSAT,
					SmtUtils.checkEquivalence(relation.toTerm(mScript), parse(formula), mScript));
			// relations that collapse at the sort boundary are PolynomialRelations and have no alternative
			// representation
			if (relation instanceof IBitvectorInequalityRelation) {
				final Term twin =
						((IBitvectorInequalityRelation) relation).constructAlternativeRepresentation().toTerm(mScript);
				Assert.assertEquals(formula, LBool.UNSAT,
						SmtUtils.checkEquivalence(twin, relation.toTerm(mScript), mScript));
			}
		}
	}

	@Test
	public void negateIsTheLogicalOppositeForAllEightSymbols() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") };
		declare(funDecls);
		final String[] symbols = { "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge" };
		for (final String symbol : symbols) {
			final Term original = parse("(" + symbol + " x y)");
			final Term negated = IBitvectorInequalityRelation.of(mScript, original).negate().toTerm(mScript);
			final Term expected = mScript.term("not", original);
			Assert.assertEquals(symbol, LBool.UNSAT, SmtUtils.checkEquivalence(negated, expected, mScript));
		}
	}

	@Test
	public void negateIsTheLogicalOppositeAtTheBoundaries() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// bv128 is -128 and bv127 is 127 when read signed
		final String[] formulas = { "(bvule x (_ bv0 8))", "(bvult x (_ bv0 8))", "(bvule x (_ bv255 8))",
				"(bvult (_ bv255 8) x)", "(bvsle (_ bv128 8) x)", "(bvslt x (_ bv128 8))", "(bvsle x (_ bv127 8))",
				"(bvslt (_ bv127 8) x)", "(bvult x (_ bv5 8))", "(bvsle (_ bv5 8) x)" };
		for (final String formula : formulas) {
			final Term original = parse(formula);
			final Term negated = IBitvectorInequalityRelation.of(mScript, original).negate().toTerm(mScript);
			final Term expected = mScript.term("not", original);
			Assert.assertEquals(formula, LBool.UNSAT, SmtUtils.checkEquivalence(negated, expected, mScript));
		}
	}

	@Test
	public void strictlyBelowUnsignedMinimumCollapsesToFalse() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvult x (_ bv0 8))"));
		assertToTermEquals(relation, "false");
	}

	@Test
	public void strictlyBelowUnsignedMinimumCollapsesToFalseForNonVariables() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation =
				IBitvectorInequalityRelation.of(mScript, parse("(bvult (bvadd x x) (_ bv0 8))"));
		assertToTermEquals(relation, "false");
	}

	@Test
	public void atMostUnsignedMinimumCollapsesToEquality() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvule x (_ bv0 8))"));
		assertToTermEquals(relation, "(= (_ bv0 8) x)");
	}

	@Test
	public void atMostUnsignedMaximumCollapsesToTrue() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvule x (_ bv255 8))"));
		assertToTermEquals(relation, "true");
	}

	@Test
	public void atLeastUnsignedMinimumCollapsesToTrue() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvule (_ bv0 8) x)"));
		assertToTermEquals(relation, "true");
	}

	@Test
	public void strictlyAboveUnsignedMaximumCollapsesToFalse() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvult (_ bv255 8) x)"));
		assertToTermEquals(relation, "false");
	}

	@Test
	public void atLeastUnsignedMaximumCollapsesToEquality() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvule (_ bv255 8) x)"));
		// PolynomialRelation writes the equality in its own normal form, hence compare by equivalence
		Assert.assertTrue(relation instanceof PolynomialRelation);
		Assert.assertEquals(RelationSymbol.EQ, relation.getRelationSymbol());
		Assert.assertEquals(LBool.UNSAT,
				SmtUtils.checkEquivalence(relation.toTerm(mScript), parse("(= (_ bv255 8) x)"), mScript));
	}

	@Test
	public void strictlyBelowUnsignedMaximumCollapsesToDisequality() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// x <u 255 excludes exactly one value
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvult x (_ bv255 8))"));
		Assert.assertTrue(relation instanceof PolynomialRelation);
		Assert.assertEquals(RelationSymbol.DISTINCT, relation.getRelationSymbol());
		Assert.assertEquals(LBool.UNSAT,
				SmtUtils.checkEquivalence(relation.toTerm(mScript), parse("(distinct x (_ bv255 8))"), mScript));
	}

	@Test
	public void strictlyBelowSignedMinimumCollapsesToFalse() {
		final FunDecl[] funDecls = { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") };
		declare(funDecls);
		// (_ bv128 8) is the most-negative signed 8-bit value (-128)
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse("(bvslt x (_ bv128 8))"));
		assertToTermEquals(relation, "false");
	}

	@Test
	public void strictlyBelowUnsignedMinimumPlusOneCollapsesToEquality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvult x (_ bv1 8))", RelationSymbol.EQ);
	}

	@Test
	public void strictlyAboveUnsignedMaximumMinusOneCollapsesToEquality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		for (final String formula : new String[] { "(bvult (_ bv254 8) x)", "(bvugt x (_ bv254 8))" }) {
			assertCollapsesTo(formula, RelationSymbol.EQ);
		}
	}

	@Test
	public void atMostUnsignedMaximumMinusOneCollapsesToDisequality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvule x (_ bv254 8))", RelationSymbol.DISTINCT);
	}

	@Test
	public void atLeastUnsignedMinimumPlusOneCollapsesToDisequality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvule (_ bv1 8) x)", RelationSymbol.DISTINCT);
	}

	@Test
	public void strictlyBelowSignedMinimumPlusOneCollapsesToEquality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		// (_ bv129 8) is -127 in signed 8 bit.
		assertCollapsesTo("(bvslt x (_ bv129 8))", RelationSymbol.EQ);
	}

	@Test
	public void strictlyAboveSignedMaximumMinusOneCollapsesToEquality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		for (final String formula : new String[] { "(bvslt (_ bv126 8) x)", "(bvsgt x (_ bv126 8))" }) {
			assertCollapsesTo(formula, RelationSymbol.EQ);
		}
	}

	@Test
	public void atMostSignedMaximumMinusOneCollapsesToDisequality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvsle x (_ bv126 8))", RelationSymbol.DISTINCT);
	}

	@Test
	public void atLeastSignedMinimumPlusOneCollapsesToDisequality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvsle (_ bv129 8) x)", RelationSymbol.DISTINCT);
	}

	private void assertEquivalent(final String message, final Term expected, final Term actual) {
		Assert.assertEquals(message, LBool.UNSAT, SmtUtils.checkEquivalence(actual, expected, mScript));
	}

	private void assertCollapsesTo(final String formula, final RelationSymbol expectedSymbol) {
		final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse(formula));
		Assert.assertTrue(formula, relation instanceof PolynomialRelation);
		Assert.assertEquals(formula, expectedSymbol, relation.getRelationSymbol());
		assertEquivalent(formula, parse(formula), relation.toTerm(mScript));
	}

	@Test
	public void atMostSignedMaximumCollapsesToTrue() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertToTermEquals(IBitvectorInequalityRelation.of(mScript, parse("(bvsle x (_ bv127 8))")), "true");
	}

	@Test
	public void atMostSignedMinimumCollapsesToEquality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvsle x (_ bv128 8))", RelationSymbol.EQ);
	}

	@Test
	public void strictlyBelowSignedMaximumCollapsesToDisequality() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		assertCollapsesTo("(bvslt x (_ bv127 8))", RelationSymbol.DISTINCT);
	}

	@Test
	public void strictlyAboveMinimumCollapsesToDisequality() {
		// constant on the left (goes through swapParameters) and the "greater" symbols, unsigned and signed
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		for (final String formula : new String[] { "(bvult (_ bv0 8) x)", "(bvugt x (_ bv0 8))",
				"(bvslt (_ bv128 8) x)", "(bvsgt x (_ bv128 8))" }) {
			assertCollapsesTo(formula, RelationSymbol.DISTINCT);
		}
	}

	@Test
	public void collapseOfCompoundSideIsEquivalent() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		assertCollapsesTo("(bvult (bvadd x y) (_ bv255 8))", RelationSymbol.DISTINCT);
		assertCollapsesTo("(bvuge (bvadd x y) (_ bv255 8))", RelationSymbol.EQ);
	}

	@Test
	public void constantsAreFoldedWithBitvectorSemantics() {
		// signed: 255 is -1, so -1 <s 0 is true, although 255 - 0 is positive; unsigned: 255 <u 0 is false
		final String[] trueFormulas = { "(bvslt (_ bv255 8) (_ bv0 8))", "(bvule (_ bv3 8) (_ bv3 8))",
				"(bvugt (_ bv255 8) (_ bv1 8))", "(bvsge (_ bv1 8) (_ bv128 8))" };
		final String[] falseFormulas =
				{ "(bvult (_ bv255 8) (_ bv0 8))", "(bvslt (_ bv3 8) (_ bv3 8))", "(bvsgt (_ bv255 8) (_ bv1 8))" };
		for (final String formula : trueFormulas) {
			final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse(formula));
			Assert.assertTrue(formula, relation instanceof PolynomialRelation);
			assertEquivalent(formula, mScript.term("true"), relation.toTerm(mScript));
		}
		for (final String formula : falseFormulas) {
			final IPolynomialRelation relation = IBitvectorInequalityRelation.of(mScript, parse(formula));
			Assert.assertTrue(formula, relation instanceof PolynomialRelation);
			assertEquivalent(formula, mScript.term("false"), relation.toTerm(mScript));
		}
	}

	@Test
	public void ofReturnsNullForNonBitvectorInequalities() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y"),
				new FunDecl(SmtSortUtils::getIntSort, "i"), new FunDecl(SmtSortUtils::getBoolSort, "p") });
		for (final String formula : new String[] { "(= x y)", "(distinct x (_ bv5 8))", "(<= i 5)", "(< i 5)", "p" }) {
			Assert.assertNull(formula, IBitvectorInequalityRelation.of(mScript, parse(formula)));
		}
	}

	@Test
	public void toTermIsEquivalentForAllEightSymbolsWithConstantOnEitherSide() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x") });
		final String[] symbols = { "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge" };
		for (final String symbol : symbols) {
			for (final String formula : new String[] { "(" + symbol + " x (_ bv5 8))",
					"(" + symbol + " (_ bv5 8) x)" }) {
				final IBitvectorInequalityRelation relation = bvRelationOf(parse(formula));
				final Term result = relation.toTerm(mScript);
				assertEquivalent(formula, parse(formula), result);
				for (final String greater : new String[] { "bvugt", "bvuge", "bvsgt", "bvsge" }) {
					Assert.assertFalse(formula + " -> " + result, result.toString().contains(greater));
				}
			}
		}
	}

	@Test
	public void negateAndAlternativeRepresentationKeepClassAndMeaningWithConstant() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		final String[] formulas =
				{ "(bvule x (_ bv5 8))", "(bvugt x (_ bv5 8))", "(bvslt (_ bv1 8) x)", "(bvsge (bvadd x y) (_ bv3 8))",
						"(bvule (bvnot x) (_ bv100 8))", "(bvult x (_ bv254 8))", "(bvsgt x (_ bv129 8))" };
		for (final String formula : formulas) {
			final IBitvectorInequalityRelation relation = bvRelationOf(parse(formula));
			final IBitvectorInequalityRelation negated = relation.negate();
			final IBitvectorInequalityRelation twin = relation.constructAlternativeRepresentation();
			Assert.assertEquals(formula, relation.getClass(), negated.getClass());
			Assert.assertEquals(formula, relation.getClass(), twin.getClass());
			assertEquivalent(formula, mScript.term("not", parse(formula)), negated.toTerm(mScript));
			assertEquivalent(formula, parse(formula), twin.toTerm(mScript));
			assertEquivalent(formula, parse(formula), twin.constructAlternativeRepresentation().toTerm(mScript));
		}
	}

	@Test
	public void withoutConstantKeepsItsClassUnderNegateAndAlternativeRepresentation() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		final IBitvectorInequalityRelation relation = bvRelationOf(parse("(bvsgt (bvadd x y) x)"));
		Assert.assertEquals(relation.getClass(), relation.negate().getClass());
		Assert.assertEquals(relation.getClass(), relation.constructAlternativeRepresentation().getClass());
	}

	@Test
	public void unsupportedOperationsThrow() {
		declare(new FunDecl[] { new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "x", "y") });
		for (final String formula : new String[] { "(bvult x y)", "(bvult x (_ bv5 8))" }) {
			final IBitvectorInequalityRelation relation = bvRelationOf(parse(formula));
			assertThrowsUnsupported(formula + " tryToConvertToEquivalentNonStrictRelation",
					relation::tryToConvertToEquivalentNonStrictRelation);
			assertThrowsUnsupported(formula + " mul", () -> relation.mul(mScript, Rational.MONE));
		}
	}

	private static void assertThrowsUnsupported(final String message, final Runnable runnable) {
		try {
			runnable.run();
			Assert.fail(message + " did not throw");
		} catch (final UnsupportedOperationException e) {
			// expected
		}
	}
}
