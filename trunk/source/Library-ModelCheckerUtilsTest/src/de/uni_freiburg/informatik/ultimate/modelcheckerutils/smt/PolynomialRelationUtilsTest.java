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
import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.IBitvectorInequalityRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.IPolynomialRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialRelationUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialRelationUtils.EntailmentStatus;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialRelationUtils.PolyRelComparisonResult;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests for {@link PolynomialRelationUtils#compare}, {@link PolynomialRelationUtils#compareRepresentation} and
 * {@link PolynomialRelationUtils#haveSimilarVariablePart} for all subtypes of {@link IPolynomialRelation}.
 * <p>
 * Each group of tests has a table of rows {@code (lhs, rhs, expected, expectedFusion)}, where {@code expected} is the
 * strongest relationship that holds semantically (as determined by an SMT solver), {@link EntailmentStatus#UNKNOWN} if
 * there is none, and {@code expectedFusion} is a relation that is equivalent to the conjunction of {@code lhs} and
 * {@code rhs} but different from both, or {@code null} if the two relations cannot be fused. Every table is used by two
 * test methods:
 * <ul>
 * <li><b>...Soundness</b>: the result of {@code compare} must hold (checked by an SMT solver if
 * {@link #CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER} is set), the fused relation must be equivalent to the conjunction,
 * both argument orders must agree, {@code compare} must not throw, and {@code compareRepresentation} must agree with
 * {@code compare}. A failure here is a bug.
 * <li><b>...Completeness</b>: the result of {@code compare} must be {@code expected} and the fused relation must be
 * (equivalent to) {@code expectedFusion}. A failure here shows a relationship or fusion that is not detected yet, i.e.,
 * a possible improvement. If the SMT solver check is enabled, these tests also check that the table itself is correct.
 * </ul>
 * All problems of a table are collected and reported together.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class PolynomialRelationUtilsTest {

	/**
	 * If true, results are additionally checked by an SMT solver. Useful during development, set to false to make the
	 * tests faster.
	 */
	private static final boolean CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER = true;

	private static final LogLevel LOG_LEVEL = LogLevel.INFO;
	private static final String SOLVER_COMMAND = "cvc5 --incremental --lang smt --arrays-exp";

	private static final EntailmentStatus IMPLIES = EntailmentStatus.IMPLIES;
	private static final EntailmentStatus EXPLIES = EntailmentStatus.EXPLIES;
	private static final EntailmentStatus EQUIVALENT = EntailmentStatus.EQUIVALENT;
	private static final EntailmentStatus INCONSISTENT = EntailmentStatus.INCONSISTENT;
	private static final EntailmentStatus FUSIBLE = EntailmentStatus.FUSIBLE;
	private static final EntailmentStatus NONE = EntailmentStatus.UNKNOWN;

	private Script mScript;

	private static final class Row {
		private final String mLhs;
		private final String mRhs;
		private final EntailmentStatus mExpected;
		/**
		 * The relation that is equivalent to the conjunction of lhs and rhs and different from both, {@code null} if
		 * there is no such relation.
		 */
		private final String mExpectedFusion;

		private Row(final String lhs, final String rhs, final EntailmentStatus expected, final String expectedFusion) {
			mLhs = lhs;
			mRhs = rhs;
			mExpected = expected;
			mExpectedFusion = expectedFusion;
		}

		@Override
		public String toString() {
			return mLhs + " vs. " + mRhs;
		}
	}

	/**
	 * @param expected
	 *            the strongest {@link EntailmentStatus} that holds semantically
	 * @param expectedFusion
	 *            a relation that is equivalent to the conjunction of {@code lhs} and {@code rhs} and different from
	 *            both, {@code null} if the inputs cannot be fused
	 */
	private static Row row(final String lhs, final String rhs, final EntailmentStatus expected,
			final String expectedFusion) {
		return new Row(lhs, rhs, expected, expectedFusion);
	}

	// --- tables ---

	/** Variables x, y, z of sort Int. */
	private static final Row[] INT_ROWS = {
			// bounds
			row("(<= x 5)", "(< x 7)", IMPLIES, null), row("(<= x 5)", "(>= x 6)", INCONSISTENT, null),
			row("(< x 6)", "(<= x 5)", EQUIVALENT, null), row("(<= x 5)", "(<= x 5)", EQUIVALENT, null),
			row("(<= x 5)", "(>= x 5)", FUSIBLE, "(= x 5)"), row("(<= x 5)", "(>= x 3)", NONE, null),
			row("(< x 5)", "(> x 3)", FUSIBLE, "(= x 4)"), row("(< x 5)", "(> x 4)", INCONSISTENT, null),
			row("(>= x 0)", "(> x (- 1))", EQUIVALENT, null),
			// equalities and disequalities
			row("(= x 3)", "(distinct x 4)", IMPLIES, null), row("(= x 3)", "(distinct x 3)", INCONSISTENT, null),
			row("(= x 3)", "(= x 3)", EQUIVALENT, null), row("(= x 3)", "(= x 4)", INCONSISTENT, null),
			row("(= x 3)", "(<= x 5)", IMPLIES, null), row("(= x 7)", "(<= x 5)", INCONSISTENT, null),
			row("(distinct x 3)", "(distinct x 4)", NONE, null),
			row("(distinct x 3)", "(distinct x 3)", EQUIVALENT, null), row("(distinct x 3)", "(< x 3)", EXPLIES, null),
			row("(distinct x 3)", "(> x 3)", EXPLIES, null), row("(distinct x 3)", "(<= x 3)", FUSIBLE, "(< x 3)"),
			row("(distinct x 3)", "(>= x 3)", FUSIBLE, "(> x 3)"), row("(distinct x 3)", "(< x 4)", FUSIBLE, "(< x 3)"),
			// different spellings of the same relation
			row("(<= x 5)", "(<= 5 x)", FUSIBLE, "(= x 5)"),
			// coefficients and gcd normalization

			// unsatisfiable and valid relations

			// several variables
			row("(<= (+ x y) 2)", "(>= (+ x y) 3)", INCONSISTENT, null),
			row("(<= (+ x y) 2)", "(>= (+ x y) 2)", FUSIBLE, "(= (+ x y) 2)"),

			// nonlinear
			row("(<= (* x y) 5)", "(< (* x y) 3)", EXPLIES, null),
			row("(= (* x y) 0)", "(<= (* x y) 0)", IMPLIES, null),
			row("(<= (* x y) 0)", "(>= (* x y) 0)", FUSIBLE, "(= (* x y) 0)"), };

	/** Variables r, s of sort Real. */
	private static final Row[] REAL_ROWS = { row("(< r 6.0)", "(<= r 6.0)", IMPLIES, null),
			row("(< r 6.0)", "(>= r 6.0)", INCONSISTENT, null), row("(<= r 6.0)", "(>= r 6.0)", FUSIBLE, "(= r 6.0)"),
			row("(> r 0.0)", "(>= r 1.0)", EXPLIES, null), row("(< r 1.0)", "(> r 0.0)", NONE, null),
			row("(= r 2.5)", "(< r 3.0)", IMPLIES, null), row("(= r 3.0)", "(< r 3.0)", INCONSISTENT, null),
			row("(= r 1.0)", "(= r 1.0)", EQUIVALENT, null),
			row("(distinct r 1.0)", "(distinct r 1.0)", EQUIVALENT, null),
			row("(distinct r 3.0)", "(< r 3.0)", EXPLIES, null),
			row("(distinct r 3.0)", "(<= r 3.0)", FUSIBLE, "(< r 3.0)"),
			// unlike Int, (< r 6.0) and (> r 5.0) cannot be fused over Real
			row("(< r 6.0)", "(> r 5.0)", NONE, null),

			row("(<= (+ r s) 1.0)", "(>= (+ r s) 2.0)", INCONSISTENT, null), };

	/** Bitvector bounds with a constant, variables a, b of sort (_ BitVec 8). */
	private static final Row[] BV_BOUND_ROWS = { row("(bvule a (_ bv5 8))", "(bvule a (_ bv7 8))", IMPLIES, null),
			row("(bvule a (_ bv7 8))", "(bvult a (_ bv8 8))", EQUIVALENT, null),
			row("(bvule a (_ bv7 8))", "(bvult a (_ bv9 8))", IMPLIES, null),
			row("(bvule a (_ bv100 8))", "(bvule a (_ bv100 8))", EQUIVALENT, null),
			row("(bvuge a (_ bv10 8))", "(bvule a (_ bv5 8))", INCONSISTENT, null),
			row("(bvule a (_ bv5 8))", "(bvuge a (_ bv5 8))", FUSIBLE, "(= a (_ bv5 8))"),
			row("(bvule a (_ bv5 8))", "(bvuge a (_ bv3 8))", NONE, null),
			row("(bvult (_ bv5 8) a)", "(bvult a (_ bv6 8))", INCONSISTENT, null),
			row("(bvult a (_ bv6 8))", "(bvugt a (_ bv4 8))", FUSIBLE, "(= a (_ bv5 8))"),
			row("(bvsgt a (_ bv5 8))", "(bvsge a (_ bv6 8))", EQUIVALENT, null),
			// signed
			row("(bvsle a (_ bv5 8))", "(bvsle a (_ bv100 8))", IMPLIES, null),
			row("(bvsle (_ bv5 8) a)", "(bvsle a (_ bv253 8))", INCONSISTENT, null),
			row("(bvsle a (_ bv253 8))", "(bvsge a (_ bv253 8))", FUSIBLE, "(= a (_ bv253 8))"),

			// expressions
			row("(bvule (bvadd a b) (_ bv5 8))", "(bvule (bvadd a b) (_ bv3 8))", EXPLIES, null),
			row("(bvule (bvadd a b) (_ bv5 8))", "(bvuge (bvadd a b) (_ bv5 8))", FUSIBLE, "(= (bvadd a b) (_ bv5 8))"),

	};

	/** Bitvector equalities and disequalities, also against bounds. */
	private static final Row[] BV_EQUALITY_ROWS =
			{ row("(= a (_ bv3 8))", "(distinct a (_ bv3 8))", INCONSISTENT, null),
					row("(= a (_ bv3 8))", "(= a (_ bv4 8))", INCONSISTENT, null),
					row("(= a (_ bv3 8))", "(distinct a (_ bv4 8))", IMPLIES, null),
					row("(= a (_ bv5 8))", "(bvult a (_ bv9 8))", IMPLIES, null),
					row("(bvult a (_ bv9 8))", "(= a (_ bv5 8))", EXPLIES, null),
					row("(= a (_ bv42 8))", "(bvslt a (_ bv7 8))", INCONSISTENT, null),

					row("(= a (_ bv255 8))", "(bvule a (_ bv5 8))", INCONSISTENT, null),
					row("(= a (_ bv128 8))", "(bvslt a (_ bv0 8))", IMPLIES, null),

					row("(distinct a (_ bv3 8))", "(bvult a (_ bv3 8))", EXPLIES, null),
					row("(distinct a (_ bv3 8))", "(bvule a (_ bv3 8))", FUSIBLE, "(bvult a (_ bv3 8))"),
					row("(distinct a (_ bv3 8))", "(bvuge a (_ bv3 8))", FUSIBLE, "(bvugt a (_ bv3 8))"),
					row("(distinct a (_ bv3 8))", "(bvugt a (_ bv3 8))", EXPLIES, null),
					// the excluded value is inside the range of the bound, but not its boundary
					row("(distinct a (_ bv1 8))", "(bvule a (_ bv3 8))", NONE, null),

					// bounds on the bitwise complement, compared via the alternative representation
					row("(= a (_ bv200 8))", "(bvule (bvnot a) (_ bv100 8))", IMPLIES, null),
					row("(= a (_ bv5 8))", "(bvule (bvnot a) (_ bv100 8))", INCONSISTENT, null),
					row("(distinct a (_ bv1 8))", "(bvule (bvnot a) (_ bv100 8))", EXPLIES, null),

					// relations that collapse at the sort boundary
					row("(bvule a (_ bv0 8))", "(bvule a (_ bv5 8))", IMPLIES, null),
					row("(bvule a (_ bv0 8))", "(= a (_ bv0 8))", EQUIVALENT, null),
					row("(bvult a (_ bv255 8))", "(bvule a (_ bv254 8))", EQUIVALENT, null),
					row("(distinct a (_ bv255 8))", "(bvule a (_ bv254 8))", EQUIVALENT, null),
					row("(bvugt a (_ bv254 8))", "(= a (_ bv255 8))", EQUIVALENT, null),
					row("(distinct a (_ bv1 8))", "(bvule a (_ bv1 8))", FUSIBLE, "(= a (_ bv0 8))"), };

	/** Bitvector inequalities without a constant. */
	private static final Row[] BV_WITHOUT_CONSTANT_ROWS = { row("(bvult a b)", "(bvule a b)", IMPLIES, null),
			row("(bvule a b)", "(bvule a b)", EQUIVALENT, null),

			row("(bvult a b)", "(bvule b a)", INCONSISTENT, null),
			row("(bvult a b)", "(bvuge a b)", INCONSISTENT, null),
			row("(bvult a b)", "(bvult b a)", INCONSISTENT, null),
			row("(bvule a b)", "(bvuge a b)", FUSIBLE, "(= a b)"),
			row("(bvsle a b)", "(bvsge a b)", FUSIBLE, "(= a b)"),
			row("(bvsle a b)", "(bvsgt a b)", INCONSISTENT, null), row("(bvult a b)", "(bvslt a b)", NONE, null),

	};

	/** Relations of different sorts or of different shapes. */
	private static final Row[] MIXED_ROWS = { row("(<= x 5)", "(<= r 5.0)", NONE, null),
			row("(<= x 5)", "(bvule a (_ bv5 8))", NONE, null),
			row("(bvule w (_ bv5 16))", "(bvule a (_ bv5 8))", NONE, null),
			row("(= w (_ bv5 16))", "(= a (_ bv5 8))", NONE, null),
			row("(bvult a b)", "(bvule a (_ bv5 8))", NONE, null), row("(= a (_ bv5 8))", "(bvult a b)", NONE, null),
			// different variables
			row("(= a (_ bv5 8))", "(bvule b (_ bv3 8))", NONE, null),
			row("(distinct a (_ bv1 8))", "(bvule b (_ bv3 8))", NONE, null) };

	// --- setup ---

	@Before
	public void setUp() throws IOException {
		mScript = new HistoryRecordingScript(UltimateMocks.createSolver(SOLVER_COMMAND, LOG_LEVEL));
		mScript.setLogic(Logics.ALL);
		final FunDecl[] funDecls = { new FunDecl(SmtSortUtils::getIntSort, "x", "y", "z"),
				new FunDecl(SmtSortUtils::getRealSort, "r", "s"),
				new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "a", "b"),
				new FunDecl(script -> SmtSortUtils.getBitvectorSort(script, 16), "w") };
		for (final FunDecl funDecl : funDecls) {
			funDecl.declareFuns(mScript);
		}
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	// --- tests ---

	@Test
	public void intSoundness() {
		checkSoundness(INT_ROWS);
	}

	@Test
	public void intCompleteness() {
		checkCompleteness(INT_ROWS);
	}

	@Test
	public void realSoundness() {
		checkSoundness(REAL_ROWS);
	}

	@Test
	public void realCompleteness() {
		checkCompleteness(REAL_ROWS);
	}

	@Test
	public void bitvectorBoundSoundness() {
		checkSoundness(BV_BOUND_ROWS);
	}

	@Test
	public void bitvectorBoundCompleteness() {
		checkCompleteness(BV_BOUND_ROWS);
	}

	@Test
	public void bitvectorEqualitySoundness() {
		checkSoundness(BV_EQUALITY_ROWS);
	}

	@Test
	public void bitvectorEqualityCompleteness() {
		checkCompleteness(BV_EQUALITY_ROWS);
	}

	@Test
	public void bitvectorWithoutConstantSoundness() {
		checkSoundness(BV_WITHOUT_CONSTANT_ROWS);
	}

	@Test
	public void bitvectorWithoutConstantCompleteness() {
		checkCompleteness(BV_WITHOUT_CONSTANT_ROWS);
	}

	@Test
	public void mixedSoundness() {
		checkSoundness(MIXED_ROWS);
	}

	@Test
	public void mixedCompleteness() {
		checkCompleteness(MIXED_ROWS);
	}

	/**
	 * Every relation is equivalent to itself and to its alternative representation, the alternative representation has
	 * the same class, and {@link PolynomialRelationUtils#haveSimilarVariablePart} is reflexive.
	 */
	@Test
	public void selfAndAlternativeRepresentation() {
		final List<String> problems = new ArrayList<>();
		for (final String atom : allAtoms()) {
			try {
				final IPolynomialRelation rel = toRelation(atom);
				if (rel == null) {
					problems.add(atom + ": cannot be converted to an IPolynomialRelation");
					continue;
				}
				final EntailmentStatus self = status(PolynomialRelationUtils.compare(rel, rel));
				if (self != EQUIVALENT && !isUnsatisfiableOrValid(rel)) {
					problems.add(atom + ": compared with itself gives " + self);
				}
				final IPolynomialRelation alternative = rel.constructAlternativeRepresentation();
				if (alternative.getClass() != rel.getClass()) {
					problems.add(atom + ": alternative representation has class " + alternative.getClass());
				}
				if (CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER && SmtUtils.checkEquivalence(rel.toTerm(mScript),
						alternative.toTerm(mScript), mScript) != LBool.UNSAT) {
					problems.add(atom + ": alternative representation " + alternative.toTerm(mScript)
							+ " is not equivalent");
				}
				final EntailmentStatus withAlternative = status(PolynomialRelationUtils.compare(rel, alternative));
				if (withAlternative != EQUIVALENT && !isUnsatisfiableOrValid(rel)) {
					problems.add(atom + ": compared with its alternative representation gives " + withAlternative);
				}
			} catch (final Throwable t) {
				problems.add(atom + ": exception " + t);
			}
		}
		report("selfAndAlternativeRepresentation", problems);
	}

	/**
	 * Compares every pair of atoms that occur in some table. {@code compare} must never throw, both argument orders
	 * must agree, and every result must hold.
	 */
	@Test
	public void allPairsSoundness() {
		final List<String> atoms = new ArrayList<>(allAtoms());
		final List<Row> rows = new ArrayList<>();
		for (final String lhs : atoms) {
			for (final String rhs : atoms) {
				rows.add(row(lhs, rhs, NONE, null));
			}
		}
		checkSoundness(rows.toArray(new Row[rows.size()]));
	}

	// --- checks ---

	private void checkSoundness(final Row[] rows) {
		final List<String> problems = new ArrayList<>();
		for (final Row row : rows) {
			try {
				checkSoundness(row, problems);
			} catch (final Throwable t) {
				problems.add(row + ": exception " + t);
			}
		}
		report("soundness", problems);
	}

	private void checkSoundness(final Row row, final List<String> problems) {
		final IPolynomialRelation lhs = toRelation(row.mLhs);
		final IPolynomialRelation rhs = toRelation(row.mRhs);
		if (lhs == null || rhs == null) {
			problems.add(row + ": cannot be converted to an IPolynomialRelation");
			return;
		}
		final PolyRelComparisonResult result = PolynomialRelationUtils.compare(lhs, rhs);
		final PolyRelComparisonResult otherDirection = PolynomialRelationUtils.compare(rhs, lhs);
		if (status(otherDirection) != reverseDirection(status(result))) {
			problems.add(row + ": compare gives " + result + ", but in the other direction " + otherDirection);
		}
		// The fused relations of both directions may be different representations of the same relation, hence we
		// only check that both directions agree on whether there is a fused relation.
		if ((fusedRelation(result) == null) != (fusedRelation(otherDirection) == null)) {
			problems.add(row + ": compare gives " + result + ", but in the other direction " + otherDirection);
		}
		if (CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER) {
			final Term lhsTerm = parse(row.mLhs);
			final Term rhsTerm = parse(row.mRhs);
			final LBool holds = holds(result.entailmentStatus(), lhsTerm, rhsTerm);
			if (holds == LBool.SAT) {
				problems.add(row + ": UNSOUND, compare gives " + result + " but the SMT solver refutes it");
			} else if (holds == LBool.UNKNOWN) {
				problems.add(row + ": SMT solver could not check " + result);
			}
			if (result.entailmentStatus() == FUSIBLE) {
				final Term conjunction = SmtUtils.and(mScript, lhsTerm, rhsTerm);
				final LBool equivalent =
						SmtUtils.checkEquivalence(conjunction, result.fusedRelation().toTerm(mScript), mScript);
				if (equivalent == LBool.SAT) {
					problems.add(row + ": UNSOUND, fused relation " + result.fusedRelation()
							+ " is not equivalent to the conjunction");
				} else if (equivalent == LBool.UNKNOWN) {
					problems.add(row + ": SMT solver could not check fused relation " + result.fusedRelation());
				}
			}
		}
	}

	private void checkCompleteness(final Row[] rows) {
		final List<String> problems = new ArrayList<>();
		for (final Row row : rows) {
			try {
				final IPolynomialRelation lhs = toRelation(row.mLhs);
				final IPolynomialRelation rhs = toRelation(row.mRhs);
				if (lhs == null || rhs == null) {
					problems.add(row + ": cannot be converted to an IPolynomialRelation");
					continue;
				}
				if (CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER) {
					final EntailmentStatus strongest = strongestResult(parse(row.mLhs), parse(row.mRhs));
					// The SMT solver only determines entailments, a fusible row has no entailment.
					final EntailmentStatus expectedEntailment = row.mExpected == FUSIBLE ? NONE : row.mExpected;
					if (strongest != expectedEntailment) {
						problems.add(row + ": ERROR IN TEST TABLE, expected " + row.mExpected
								+ " but the SMT solver says " + strongest);
					}
					if (row.mExpectedFusion != null) {
						final Term conjunction = SmtUtils.and(mScript, parse(row.mLhs), parse(row.mRhs));
						if (SmtUtils.checkEquivalence(conjunction, parse(row.mExpectedFusion),
								mScript) != LBool.UNSAT) {
							problems.add(row + ": ERROR IN TEST TABLE, expected fusion " + row.mExpectedFusion
									+ " is not equivalent to the conjunction");
						}
					}
				}
				final PolyRelComparisonResult comparisonResult = PolynomialRelationUtils.compare(lhs, rhs);
				final EntailmentStatus result = status(comparisonResult);
				if (result != row.mExpected) {
					problems.add(row + ": expected " + row.mExpected + " but compare gives " + result + "   [" + lhs
							+ " vs. " + rhs + "]");
				}
				checkFusion(row, fusedRelation(comparisonResult), problems);
			} catch (final Throwable t) {
				problems.add(row + ": exception " + t);
			}
		}
		report("completeness", problems);
	}

	/**
	 * Checks that the fused relation computed by {@code compare} is the expected one. Since the same relation can be
	 * represented in several ways, the comparison is done by an SMT solver if
	 * {@link #CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER} is set and syntactically otherwise.
	 */
	private void checkFusion(final Row row, final IPolynomialRelation fused, final List<String> problems) {
		if (row.mExpectedFusion == null) {
			if (fused != null) {
				problems.add(row + ": expected no fusion but compare gives " + fused.toTerm(mScript));
			}
			return;
		}
		if (fused == null) {
			problems.add(row + ": expected fusion " + row.mExpectedFusion + " but compare gives none");
			return;
		}
		final Term actual = fused.toTerm(mScript);
		final boolean matches;
		if (CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER) {
			matches = SmtUtils.checkEquivalence(parse(row.mExpectedFusion), actual, mScript) == LBool.UNSAT;
		} else {
			final IPolynomialRelation expected = toRelation(row.mExpectedFusion);
			matches = expected != null && expected.toTerm(mScript).equals(actual);
		}
		if (!matches) {
			problems.add(row + ": expected fusion " + row.mExpectedFusion + " but compare gives " + actual);
		}
	}

	private static void report(final String kind, final List<String> problems) {
		if (!problems.isEmpty()) {
			final StringBuilder sb = new StringBuilder();
			sb.append(problems.size()).append(" ").append(kind).append(" problem(s):");
			for (final String problem : problems) {
				sb.append(System.lineSeparator()).append("  ").append(problem);
			}
			Assert.fail(sb.toString());
		}
	}

	// --- helpers ---

	private Term parse(final String formulaAsString) {
		return TermParseUtils.parseTerm(mScript, formulaAsString);
	}

	/**
	 * Converts the term like {@code PolyPoNe} does: first the shared factory, then the factory for bitvector
	 * inequalities.
	 */
	private IPolynomialRelation toRelation(final String formulaAsString) {
		final Term term = parse(formulaAsString);
		final IPolynomialRelation rel = IPolynomialRelation.of(mScript, term);
		if (rel != null) {
			return rel;
		}
		return IBitvectorInequalityRelation.of(mScript, term);
	}

	private static Set<String> allAtoms() {
		final Set<String> result = new LinkedHashSet<>();
		for (final Row[] table : new Row[][] { INT_ROWS, REAL_ROWS, BV_BOUND_ROWS, BV_EQUALITY_ROWS,
				BV_WITHOUT_CONSTANT_ROWS, MIXED_ROWS }) {
			for (final Row row : table) {
				result.add(row.mLhs);
				result.add(row.mRhs);
			}
		}
		return result;
	}

	private static EntailmentStatus status(final PolyRelComparisonResult result) {
		return result.entailmentStatus();
	}

	private static IPolynomialRelation fusedRelation(final PolyRelComparisonResult result) {
		return result.fusedRelation();
	}

	/**
	 * The entailment status if the arguments of {@code compare} are swapped.
	 */
	private static EntailmentStatus reverseDirection(final EntailmentStatus status) {
		switch (status) {
		case INCONSISTENT:
		case EQUIVALENT:
		case FUSIBLE:
		case UNKNOWN:
			return status;
		case IMPLIES:
			return EXPLIES;
		case EXPLIES:
			return IMPLIES;
		default:
			throw new AssertionError("unknown value " + status);
		}
	}

	/**
	 * Unsatisfiable and valid relations, e.g. {@code 2x = 5} over Int, are equivalent to {@code false} resp.
	 * {@code true}, and they are not always represented as trivial relations. We do not insist on any result for them.
	 */
	private boolean isUnsatisfiableOrValid(final IPolynomialRelation rel) {
		if (!CHECK_COMPARISON_RESULT_WITH_SMT_SOLVER) {
			return false;
		}
		final Term term = rel.toTerm(mScript);
		return checkSat(term) == LBool.UNSAT || checkSat(SmtUtils.not(mScript, term)) == LBool.UNSAT;
	}

	/**
	 * @return {@link LBool#UNSAT} if the claimed relationship holds, {@link LBool#SAT} if it does not hold. An
	 *         {@link EntailmentStatus#UNKNOWN} or {@link EntailmentStatus#FUSIBLE} claim always holds (the fused
	 *         relation is checked separately).
	 */
	private LBool holds(final EntailmentStatus claim, final Term lhs, final Term rhs) {
		switch (claim) {
		case UNKNOWN:
		case FUSIBLE:
			return LBool.UNSAT;
		case INCONSISTENT:
			return checkSat(SmtUtils.and(mScript, lhs, rhs));
		case IMPLIES:
			return checkSat(SmtUtils.and(mScript, lhs, SmtUtils.not(mScript, rhs)));
		case EXPLIES:
			return checkSat(SmtUtils.and(mScript, rhs, SmtUtils.not(mScript, lhs)));
		case EQUIVALENT:
			return checkSat(SmtUtils.or(mScript, SmtUtils.and(mScript, lhs, SmtUtils.not(mScript, rhs)),
					SmtUtils.and(mScript, rhs, SmtUtils.not(mScript, lhs))));
		default:
			throw new AssertionError("unknown value " + claim);
		}
	}

	/**
	 * The strongest relationship between the two terms according to the SMT solver. If both are equivalent and
	 * inconsistent (i.e., both are unsatisfiable), the result is {@link EntailmentStatus#EQUIVALENT}. If only one of
	 * them is unsatisfiable, the result is {@link EntailmentStatus#INCONSISTENT}.
	 */
	private EntailmentStatus strongestResult(final Term lhs, final Term rhs) {
		final boolean implies = holds(IMPLIES, lhs, rhs) == LBool.UNSAT;
		final boolean explies = holds(EXPLIES, lhs, rhs) == LBool.UNSAT;
		final boolean inconsistent = holds(INCONSISTENT, lhs, rhs) == LBool.UNSAT;
		if (implies && explies) {
			return EQUIVALENT;
		}
		if (inconsistent) {
			return INCONSISTENT;
		}
		if (implies) {
			return IMPLIES;
		}
		if (explies) {
			return EXPLIES;
		}
		return NONE;
	}

	private LBool checkSat(final Term term) {
		mScript.push(1);
		try {
			mScript.assertTerm(term);
			return mScript.checkSat();
		} finally {
			mScript.pop(1);
		}
	}
}
