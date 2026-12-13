/*
 * Copyright (C) 2026 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials;

import java.math.BigInteger;
import java.util.Objects;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.BitvectorUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.IPolynomialRelation.TransformInequality;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant.BvSignedness;

/**
 * Static methods for comparing {@link IPolynomialRelation}s. The main entry point is
 * {@link #compare(IPolynomialRelation, IPolynomialRelation)}, which determines the {@link EntailmentStatus} of two
 * relations and, if their conjunction is equivalent to a single relation, this fused relation (see
 * {@link PolyRelComparisonResult}).
 * <p>
 * Only relations about the same expression are compared, all other pairs are {@link EntailmentStatus#UNKNOWN}. Both
 * relations are brought into the form {@code t + c ▷ 0} with the same term {@code t}, then only the relation symbols
 * and the constants {@code c} are compared. In a bitvector inequality with a constant, the constant is read as an
 * integer in the signedness of the relation. Two bitvector inequalities without a constant are only compared if they
 * have the same sides.
 *
 * @author Matthias Heizmann (matthias.heizmann@iste.uni-stuttgart.de)
 */
public final class PolynomialRelationUtils {

	private PolynomialRelationUtils() {
		// utility class
	}

	/**
	 * Relationship of {@code lhs} to {@code rhs} that was detected by a comparison.
	 */
	public enum EntailmentStatus {
		/**
		 * {@code lhs} and {@code rhs} together are unsatisfiable.
		 */
		INCONSISTENT,
		/**
		 * {@code lhs} implies {@code rhs}.
		 */
		IMPLIES,
		/**
		 * {@code rhs} implies {@code lhs}.
		 */
		EXPLIES,
		/**
		 * {@code lhs} and {@code rhs} are equivalent.
		 */
		EQUIVALENT,
		/**
		 * The conjunction of {@code lhs} and {@code rhs} is equivalent to a single relation (the fused relation) that
		 * is different from both. None of the other relationships holds.
		 */
		FUSIBLE,
		/**
		 * None of the other relationships was detected. This does not mean that there is no relationship.
		 */
		UNKNOWN;

		/** @return the status of the comparison of {@code rhs} and {@code lhs} */
		EntailmentStatus reverseDirection() {
			return switch (this) {
			case INCONSISTENT, EQUIVALENT, FUSIBLE, UNKNOWN -> this;
			case IMPLIES -> EXPLIES;
			case EXPLIES -> IMPLIES;
			};
		}
	}

	/**
	 * Result of the comparison of two relations {@code lhs} and {@code rhs}, see
	 * {@link PolynomialRelationUtils#compare(IPolynomialRelation, IPolynomialRelation)}.
	 *
	 * @param entailmentStatus
	 *            never {@code null}, {@link EntailmentStatus#UNKNOWN} if no relationship was detected
	 * @param fusedRelation
	 *            the relation that is equivalent to the conjunction of both relations. Non-null iff
	 *            {@code entailmentStatus} is {@link EntailmentStatus#FUSIBLE}.
	 */
	public record PolyRelComparisonResult(EntailmentStatus entailmentStatus, IPolynomialRelation fusedRelation) {

		public PolyRelComparisonResult {
			Objects.requireNonNull(entailmentStatus);
			if ((entailmentStatus == EntailmentStatus.FUSIBLE) != (fusedRelation != null)) {
				throw new IllegalArgumentException("fused relation must be non-null iff status is FUSIBLE");
			}
		}

		/**
		 * @return the result of the comparison of {@code rhs} and {@code lhs}. The fused relation is the same, because
		 *         the conjunction is commutative.
		 */
		public PolyRelComparisonResult reverseDirection() {
			return new PolyRelComparisonResult(entailmentStatus.reverseDirection(), fusedRelation);
		}
	}

	/**
	 * Result of comparing {@code t + lc ▷ 0} and {@code t + rc ▷' 0} by their constants. If fusible, the conjunction is
	 * {@code t + fusedConstant fusedRelationSymbol 0}, otherwise both fields are {@code null}. The caller translates
	 * {@code t} back: for a {@link BitvectorInequalityWithConstant} {@code P ▷ k} it is {@code -P}, hence the fused
	 * relation is {@code fusedConstant ▷ P} (for an equality {@code P = fusedConstant}). For bitvectors the fused
	 * symbol is still one of {@code =}, {@code <}, {@code >} and has to be read in the signedness of the compared
	 * relations.
	 */
	private record RationalRelComparisonResult(EntailmentStatus entailmentStatus, RelationSymbol fusedRelationSymbol,
			Rational fusedConstant) {

		private RationalRelComparisonResult {
			Objects.requireNonNull(entailmentStatus);
			if ((fusedRelationSymbol == null) != (fusedConstant == null)) {
				throw new IllegalArgumentException("fused relation symbol and fused constant must both be (non-)null");
			}
			if ((entailmentStatus == EntailmentStatus.FUSIBLE) != (fusedRelationSymbol != null)) {
				throw new IllegalArgumentException("fused relation must be non-null iff status is FUSIBLE");
			}
		}

		/** Only the status is reversed, the fused relation stays (both relations have the same {@code t}). */
		public RationalRelComparisonResult reverseDirection() {
			return new RationalRelComparisonResult(entailmentStatus.reverseDirection(), fusedRelationSymbol,
					fusedConstant);
		}
	}

	/**
	 * Compares two arbitrary {@link IPolynomialRelation}s. Accepts every combination of subtypes, also relations of
	 * different sorts or about different expressions (the result is then {@link EntailmentStatus#UNKNOWN}). If the
	 * current representations do not yield a result, the alternative representation of {@code rhs} (see
	 * {@link IPolynomialRelation#constructAlternativeRepresentation()}) is tried as well, e.g., to compare
	 * {@code x - 5 <= 0} with {@code -x + 5 <= 0}. Since it is equivalent to {@code rhs}, its result applies to
	 * {@code rhs} unchanged.
	 *
	 * @return the relationship of {@code lhs} to {@code rhs}, {@link EntailmentStatus#UNKNOWN} if no relationship was
	 *         detected. An unknown result does not mean that there is no relationship.
	 */
	public static PolyRelComparisonResult compare(final IPolynomialRelation lhs, final IPolynomialRelation rhs) {
		if (!lhs.getSort().equals(rhs.getSort())) {
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final PolyRelComparisonResult result = compareRepresentations(lhs, rhs);
		if (result.entailmentStatus() != EntailmentStatus.UNKNOWN) {
			return result;
		}
		return compareRepresentations(lhs, rhs.constructAlternativeRepresentation());
	}

	/**
	 * Compares two relations as they are, i.e., without trying alternative representations (use {@link #compare} for
	 * that). Supported are the pairs of two {@link PolynomialRelation}s, of two
	 * {@link BitvectorInequalityWithConstant}s, of a bitvector (dis)equality and a
	 * {@link BitvectorInequalityWithConstant}, and of two {@link BitvectorInequalityWithoutConstant}s. All other pairs
	 * are {@link EntailmentStatus#UNKNOWN}.
	 *
	 * @return the relationship of {@code lhs} to {@code rhs}, {@link EntailmentStatus#UNKNOWN} if no relationship was
	 *         detected.
	 */
	public static PolyRelComparisonResult compareRepresentations(final IPolynomialRelation lhs,
			final IPolynomialRelation rhs) {
		if (!lhs.getSort().equals(rhs.getSort())) {
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		if (lhs instanceof final PolynomialRelation l && rhs instanceof final PolynomialRelation r) {
			return compareRepresentations(l, r);
		}
		if (lhs instanceof final BitvectorInequalityWithConstant l
				&& rhs instanceof final BitvectorInequalityWithConstant r) {
			return compareRepresentations(l, r);
		}
		if (lhs instanceof final PolynomialRelation l && rhs instanceof final BitvectorInequalityWithConstant r) {
			return compareRepresentations(l, r);
		}
		if (lhs instanceof final BitvectorInequalityWithConstant l && rhs instanceof final PolynomialRelation r) {
			return compareRepresentations(r, l).reverseDirection();
		}
		if (lhs instanceof final BitvectorInequalityWithoutConstant l
				&& rhs instanceof final BitvectorInequalityWithoutConstant r) {
			return compareRepresentations(l, r);
		}
		return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
				null);
	}

	/**
	 * Compares {@code P ▷ k} and {@code P ▷' k'} over the integers: {@code P ▷ k} is read as
	 * {@code (-P) + k ▷swapped 0} with {@code k} as an integer in the signedness of ▷. Sound, because the value of
	 * {@code P} is an integer in the range of that signedness. Swapping instead of negating keeps {@code k} unchanged,
	 * hence a fused constant {@code c} means {@code P = c}. Different signedness or different constants of {@code P}
	 * give UNKNOWN (wraparound).
	 */
	private static PolyRelComparisonResult compareRepresentations(final BitvectorInequalityWithConstant lhs,
			final BitvectorInequalityWithConstant rhs) {
		if (!lhs.getLhs().getAbstractVariable2Coefficient().equals(rhs.getLhs().getAbstractVariable2Coefficient())) {
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		if (!lhs.getLhs().getConstant().equals(rhs.getLhs().getConstant())) {
			// E.g. x+1 <=u 5 vs. x <=u 5: because of wraparound the bounds are not related (consider x = 255).
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final BvSignedness signedness = lhs.getRelationSymbol().getSignedness();
		if (signedness != rhs.getRelationSymbol().getSignedness()) {
			// Unsigned and signed comparisons read the same bits as different numbers.
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final RelationSymbol lhsRelationSymbol = lhs.getRelationSymbol().swapParameters();
		final RelationSymbol rhsRelationSymbol = rhs.getRelationSymbol().swapParameters();
		final Rational lhsConstant = toInteger(lhs.getRhsAsConstant(), signedness);
		final Rational rhsConstant = toInteger(rhs.getRhsAsConstant(), signedness);
		final RationalRelComparisonResult result =
				compareHelper(true, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant);
		assert compareHelperDoubleCheck(true, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant, result)
				: "double check failed";
		if (result.entailmentStatus() != EntailmentStatus.FUSIBLE) {
			return new PolyRelComparisonResult(result.entailmentStatus(), null);
		}
		final IPolynomialRelation fusedRelation = IPolynomialRelation.of(TransformInequality.NO_TRANFORMATION,
				result.fusedRelationSymbol(), lhs.getLhs(), AffineTerm.constructConstant(lhs.getSort(),
						PolynomialTermUtils.bringBitvectorValueInRange(result.fusedConstant(), lhs.getSort())));
		return new PolyRelComparisonResult(result.entailmentStatus(), fusedRelation);
	}

	/**
	 * Compares a bitvector (dis)equality with {@code P ▷ k}. The (dis)equality is rewritten to {@code P = r} (resp.
	 * {@code P != r}, see {@link #computeRhsConstantForLhs}), then both are compared over the integers as in
	 * {@link #compareRepresentations(BitvectorInequalityWithConstant, BitvectorInequalityWithConstant)}, with {@code r}
	 * read in the signedness of the inequality.
	 */
	private static PolyRelComparisonResult compareRepresentations(final PolynomialRelation polyRel,
			final BitvectorInequalityWithConstant bvInequality) {
		final RelationSymbol polyRelationSymbol = polyRel.getRelationSymbol();
		if (polyRelationSymbol != RelationSymbol.EQ && polyRelationSymbol != RelationSymbol.DISTINCT) {
			throw new AssertionError("expected equality or disequality, got " + polyRelationSymbol);
		}
		if (!polyRel.getPolynomialTerm().getAbstractVariable2Coefficient()
				.equals(bvInequality.getLhs().getAbstractVariable2Coefficient())) {
			// Different variables, or the same variables with different coefficients (e.g. negated). The alternative
			// representation (see compare) covers the negated case.
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final BitvectorConstant rhsConstant = computeRhsConstantForLhs(bvInequality.getLhs(), polyRel);
		if (rhsConstant == null) {
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final BvSignedness signedness = bvInequality.getRelationSymbol().getSignedness();
		// EQ and DISTINCT are symmetric, swapping their parameters does not change them.
		final RelationSymbol swappedPolyRelationSymbol = polyRelationSymbol.swapParameters();
		final RelationSymbol bvRelationSymbol = bvInequality.getRelationSymbol().swapParameters();
		final Rational polyConstant = toInteger(rhsConstant, signedness);
		final Rational bvConstant = toInteger(bvInequality.getRhsAsConstant(), signedness);
		final RationalRelComparisonResult result =
				compareHelper(true, swappedPolyRelationSymbol, bvRelationSymbol, polyConstant, bvConstant);
		assert compareHelperDoubleCheck(true, swappedPolyRelationSymbol, bvRelationSymbol, polyConstant, bvConstant,
				result) : "double check failed";
		if (result.entailmentStatus() != EntailmentStatus.FUSIBLE) {
			return new PolyRelComparisonResult(result.entailmentStatus(), null);
		}
		// Again, we have to reverse the direction of the RelationSymbol.
		final IPolynomialRelation fusedRelation = IPolynomialRelation.of(TransformInequality.NO_TRANFORMATION,
				result.fusedRelationSymbol().swapParameters(), bvInequality.getLhs(),
				AffineTerm.constructConstant(bvInequality.getSort(), PolynomialTermUtils
						.bringBitvectorValueInRange(result.fusedConstant(), bvInequality.getSort())));
		return new PolyRelComparisonResult(result.entailmentStatus(), fusedRelation);
	}

	/**
	 * @return the integer that the bitvector {@code bv} represents if it is read with the given signedness.
	 */
	private static Rational toInteger(final BitvectorConstant bv, final BvSignedness signedness) {
		final BigInteger value = switch (signedness) {
		case SIGNED -> bv.toSignedInt();
		case UNSIGNED -> bv.getValue();
		};
		return Rational.valueOf(value, BigInteger.ONE);
	}

	/**
	 * Compares two {@link BitvectorInequalityWithoutConstant}s only syntactically, i.e., if they have the same or
	 * swapped sides. Both use one of the four "less" symbols (canonical form). {@code a <= b} and {@code b <= a} are
	 * fused to {@code a = b}.
	 */
	private static PolyRelComparisonResult compareRepresentations(final BitvectorInequalityWithoutConstant lhs,
			final BitvectorInequalityWithoutConstant rhs) {
		final RelationSymbol lhsSymbol = lhs.getRelationSymbol();
		final RelationSymbol rhsSymbol = rhs.getRelationSymbol();
		if (lhsSymbol.getSignedness() != rhsSymbol.getSignedness()) {
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final boolean lhsStrict = lhsSymbol.isStrictRelation();
		final boolean rhsStrict = rhsSymbol.isStrictRelation();
		if (lhs.getLhs().equals(rhs.getLhs()) && lhs.getRhs().equals(rhs.getRhs())) {
			if (lhsStrict == rhsStrict) {
				return new PolyRelComparisonResult(EntailmentStatus.EQUIVALENT, null);
			}
			// a < b implies a <= b
			return lhsStrict ? new PolyRelComparisonResult(EntailmentStatus.IMPLIES, null)
					: new PolyRelComparisonResult(EntailmentStatus.EXPLIES, null);
		}
		if (lhs.getLhs().equals(rhs.getRhs()) && lhs.getRhs().equals(rhs.getLhs())) {
			if (lhsStrict || rhsStrict) {
				// a < b together with b < a or b <= a is inconsistent
				return new PolyRelComparisonResult(EntailmentStatus.INCONSISTENT, null);
			}
			// a <= b and b <= a is a = b. For an equality, subtracting both sides is sound also for bitvectors.
			final IPolynomialRelation fusedRelation = IPolynomialRelation.of(TransformInequality.NO_TRANFORMATION,
					RelationSymbol.EQ, lhs.getLhs(), lhs.getRhs());
			return new PolyRelComparisonResult(EntailmentStatus.FUSIBLE, fusedRelation);
		}
		return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
				null);
	}

	/**
	 * For {@code P} = {@code lhsPolynomial} and the (dis)equality {@code Q = 0} (resp. {@code Q != 0}), returns
	 * {@code r} such that {@code P = r} (resp. {@code P != r}) is equivalent, namely {@code r = c(P) - c(Q)} for the
	 * constants {@code c}. Sound under wraparound because adding a constant is invertible modulo 2^n, which does not
	 * hold for inequalities. {@code P} and {@code Q} must have the same variable part. Returns {@code null} if
	 * {@code P} is constant or the sort is not a bitvector sort.
	 */
	private static BitvectorConstant computeRhsConstantForLhs(final AbstractGeneralizedAffineTerm<?> lhsPolynomial,
			final PolynomialRelation equalityOrDisequality) {
		final Sort sort = lhsPolynomial.getSort();
		final AbstractGeneralizedAffineTerm<?> relationTerm = equalityOrDisequality.getPolynomialTerm();
		if (!SmtSortUtils.isBitvecSort(sort) || !sort.equals(relationTerm.getSort())) {
			return null;
		}
		if (lhsPolynomial.getAbstractVariable2Coefficient().isEmpty()) {
			// a constant has no unknown value
			return null;
		}
		if (!lhsPolynomial.getAbstractVariable2Coefficient().equals(relationTerm.getAbstractVariable2Coefficient())) {
			throw new AssertionError("different variable parts: " + lhsPolynomial + " and " + relationTerm);
		}
		final BitvectorConstant expressionConstant =
				BitvectorUtils.constructBitvectorConstant(lhsPolynomial.getConstant().numerator(), sort);
		final BitvectorConstant relationConstant =
				BitvectorUtils.constructBitvectorConstant(relationTerm.getConstant().numerator(), sort);
		return BitvectorConstant.bvsub(expressionConstant, relationConstant);
	}

	/**
	 * Compares two {@link PolynomialRelation}s {@code V + c ▷ 0} if they have the same variable part {@code V}. The
	 * caller ensures that both relations have the same sort.
	 */
	private static PolyRelComparisonResult compareRepresentations(final PolynomialRelation lhs,
			final PolynomialRelation rhs) {
		final AbstractGeneralizedAffineTerm<?> lhsTerm = lhs.getPolynomialTerm();
		final AbstractGeneralizedAffineTerm<?> rhsTerm = rhs.getPolynomialTerm();
		if (!lhsTerm.getAbstractVariable2Coefficient().equals(rhsTerm.getAbstractVariable2Coefficient())) {
			return new PolynomialRelationUtils.PolyRelComparisonResult(PolynomialRelationUtils.EntailmentStatus.UNKNOWN,
					null);
		}
		final RelationSymbol lhsRelationSymbol = lhs.getRelationSymbol();
		final RelationSymbol rhsRelationSymbol = rhs.getRelationSymbol();
		final Rational lhsConstant = lhsTerm.getConstant();
		final Rational rhsConstant = rhsTerm.getConstant();
		final boolean haveIntegralSort =
				SmtSortUtils.isIntSort(lhs.getSort()) || SmtSortUtils.isBitvecSort(lhs.getSort());
		final RationalRelComparisonResult result =
				compareHelper(haveIntegralSort, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant);
		assert compareHelperDoubleCheck(haveIntegralSort, lhsRelationSymbol, rhsRelationSymbol, lhsConstant,
				rhsConstant, result) : "double check failed";

		if (result.entailmentStatus() != EntailmentStatus.FUSIBLE) {
			return new PolyRelComparisonResult(result.entailmentStatus(), null);
		}
		// replace the constant of lhs by the fused constant
		final AbstractGeneralizedAffineTerm<?> fusedPoly = lhsTerm.add(result.fusedConstant().sub(lhsConstant));
		final IPolynomialRelation fusedRelation = PolynomialRelation.of(fusedPoly, result.fusedRelationSymbol());
		return new PolyRelComparisonResult(result.entailmentStatus(), fusedRelation);
	}

	/** For assertions: comparing in the other direction must give the reversed result. */
	private static boolean compareHelperDoubleCheck(final boolean haveIntegralSort,
			final RelationSymbol lhsRelationSymbol, final RelationSymbol rhsRelationSymbol, final Rational lhsConstant,
			final Rational rhsConstant, final RationalRelComparisonResult result) {
		final RationalRelComparisonResult otherDirection =
				compareHelper(haveIntegralSort, rhsRelationSymbol, lhsRelationSymbol, rhsConstant, lhsConstant);
		return result.reverseDirection().equals(otherDirection);
	}

	/**
	 * Compares {@code t + lc ▷ 0} and {@code t + rc ▷' 0}. For integral sorts (Int, bitvector) both relations are first
	 * made non-strict ({@code t < 6} becomes {@code t <= 5}), so that, e.g., {@code t < 6} and {@code t >= 5} are fused
	 * to {@code t = 5}. The fusion of a disequality with an inequality is strict in the non-strict form, we return it
	 * with the strictness of the original inequality and adjust the constant if necessary.
	 */
	private static RationalRelComparisonResult compareHelper(final boolean haveIntegralSort,
			final RelationSymbol lhsRelationSymbol, final RelationSymbol rhsRelationSymbol, final Rational lhsConstant,
			final Rational rhsConstant) {
		if (!haveIntegralSort) {
			return compareHelper(lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant);
		}

		final Rational lhsOffset = lhsRelationSymbol.getOffsetForStrictToNonstrictTransformation();
		final Rational rhsOffset = rhsRelationSymbol.getOffsetForStrictToNonstrictTransformation();
		final RelationSymbol newLhsRelationSymbol = lhsRelationSymbol.getCorrespondingNonStrictRelationSymbol();
		final Rational newLhsConstant = lhsConstant.add(lhsOffset);
		final RelationSymbol newRhsRelationSymbol = rhsRelationSymbol.getCorrespondingNonStrictRelationSymbol();
		final Rational newRhsConstant = rhsConstant.add(rhsOffset);
		final RationalRelComparisonResult nonStrictResult =
				compareHelper(newLhsRelationSymbol, newRhsRelationSymbol, newLhsConstant, newRhsConstant);
		if (nonStrictResult.entailmentStatus() != EntailmentStatus.FUSIBLE
				|| nonStrictResult.fusedRelationSymbol() == RelationSymbol.EQ) {
			return nonStrictResult;
		}
		assert nonStrictResult.fusedRelationSymbol() == RelationSymbol.GREATER
				|| nonStrictResult.fusedRelationSymbol() == RelationSymbol.LESS
				: "fused relation symbol must be one of =, <, >, but is " + nonStrictResult.fusedRelationSymbol();
		assert lhsRelationSymbol == RelationSymbol.DISTINCT || rhsRelationSymbol == RelationSymbol.DISTINCT;
		final RelationSymbol fusionRelationSymbol;
		if (lhsRelationSymbol == RelationSymbol.DISTINCT) {
			fusionRelationSymbol = rhsRelationSymbol;
		} else {
			assert rhsRelationSymbol == RelationSymbol.DISTINCT;
			fusionRelationSymbol = lhsRelationSymbol;
		}
		Rational fusedConstant = nonStrictResult.fusedConstant();
		if (!fusionRelationSymbol.isStrictRelation()) {
			// the fused relation is strict, but we are in the integral case, so we have to adjust the constant
			final Rational offset = nonStrictResult.fusedRelationSymbol().getOffsetForStrictToNonstrictTransformation();
			fusedConstant = fusedConstant.add(offset);
		}
		return new RationalRelComparisonResult(nonStrictResult.entailmentStatus(), fusionRelationSymbol, fusedConstant);
	}

	/**
	 * Compares {@code t + lc ▷ 0} and {@code t + rc ▷' 0} with the constants read as rationals, i.e., {@code t > 0} and
	 * {@code t >= 1} are not equivalent here. Note that a larger constant means a smaller {@code t}. Bitvector symbols
	 * are treated like their Int counterparts (the caller converted the constants to integers). Fusible iff both
	 * constants are equal and the symbols are {@code <=} and {@code >=} (fused {@code =}), {@code !=} and {@code <=}
	 * (fused {@code <}), or {@code !=} and {@code >=} (fused {@code >}).
	 */
	private static RationalRelComparisonResult compareHelper(final RelationSymbol lhsRelationSymbol,
			final RelationSymbol rhsRelationSymbol, final Rational lhsConstant, final Rational rhsConstant) {
		final RationalRelComparisonResult result;
		switch (lhsRelationSymbol) {
		case DISTINCT:
			result = compareHelperDistinct(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case EQ:
			result = compareHelperEq(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			result = compareHelperGeq(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			result = compareHelperGreater(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			result = compareHelperLeq(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			result = compareHelperLess(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		default:
			throw new AssertionError("unknown value: " + lhsRelationSymbol);
		}
		return result;
	}

	/**
	 * Compares {@code t + lc != 0} with {@code t + rc relationSymbol 0}.
	 */
	private static RationalRelComparisonResult compareHelperDistinct(final Rational lhsConstant,
			final RelationSymbol relationSymbol, final Rational rhsConstant) {
		final RationalRelComparisonResult result;
		switch (relationSymbol) {
		case DISTINCT:
			if (lhsConstant.equals(rhsConstant)) {
				result = new RationalRelComparisonResult(EntailmentStatus.EQUIVALENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case EQ:
			if (lhsConstant.equals(rhsConstant)) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lhsConstant.compareTo(rhsConstant) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else if (lhsConstant.equals(rhsConstant)) {
				// t + c != 0 and t + c >= 0 is t + c > 0
				result = new RationalRelComparisonResult(EntailmentStatus.FUSIBLE, RelationSymbol.GREATER, lhsConstant);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lhsConstant.compareTo(rhsConstant) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}

			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lhsConstant.compareTo(rhsConstant) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else if (lhsConstant.equals(rhsConstant)) {
				// t + c != 0 and t + c <= 0 is t + c < 0
				result = new RationalRelComparisonResult(EntailmentStatus.FUSIBLE, RelationSymbol.LESS, lhsConstant);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lhsConstant.compareTo(rhsConstant) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		default:
			throw new AssertionError("unknown value: " + relationSymbol);
		}
		return result;
	}

	/**
	 * Compares {@code t + lc = 0} with {@code t + rc rRel 0}.
	 */
	private static RationalRelComparisonResult compareHelperEq(final Rational lc, final RelationSymbol rRel,
			final Rational rc) {
		final RationalRelComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.equals(rc)) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case EQ:
			if (lc.equals(rc)) {
				result = new RationalRelComparisonResult(EntailmentStatus.EQUIVALENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		default:
			throw new AssertionError("unknown value: " + rRel);
		}
		return result;
	}

	/**
	 * Compares {@code t + lc >= 0} with {@code t + rc rRel 0}.
	 */
	private static RationalRelComparisonResult compareHelperGeq(final Rational lc, final RelationSymbol rRel,
			final Rational rc) {
		final RationalRelComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			} else if (lc.equals(rc)) {
				// t + c >= 0 and t + c != 0 is t + c > 0
				result = new RationalRelComparisonResult(EntailmentStatus.FUSIBLE, RelationSymbol.GREATER, lc);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case EQ:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else if (lc.equals(rc)) {
				result = new RationalRelComparisonResult(EntailmentStatus.EQUIVALENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else if (lc.equals(rc)) {
				// t + c >= 0 and t + c <= 0 is t + c = 0
				result = new RationalRelComparisonResult(EntailmentStatus.FUSIBLE, RelationSymbol.EQ, lc);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		default:
			throw new AssertionError("unknown value: " + rRel);
		}
		return result;
	}

	/**
	 * Compares {@code t + lc > 0} with {@code t + rc rRel 0}.
	 */
	private static RationalRelComparisonResult compareHelperGreater(final Rational lc, final RelationSymbol rRel,
			final Rational rc) {
		final RationalRelComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case EQ:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else if (lc.equals(rc)) {
				result = new RationalRelComparisonResult(EntailmentStatus.EQUIVALENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		default:
			throw new AssertionError("unknown value: " + rRel);
		}
		return result;
	}

	/**
	 * Compares {@code t + lc <= 0} with {@code t + rc rRel 0}.
	 */
	private static RationalRelComparisonResult compareHelperLeq(final Rational lc, final RelationSymbol rRel,
			final Rational rc) {
		final RationalRelComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			} else if (lc.equals(rc)) {
				// t + c <= 0 and t + c != 0 is t + c < 0
				result = new RationalRelComparisonResult(EntailmentStatus.FUSIBLE, RelationSymbol.LESS, lc);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case EQ:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else if (lc.equals(rc)) {
				// t + c <= 0 and t + c >= 0 is t + c = 0
				result = new RationalRelComparisonResult(EntailmentStatus.FUSIBLE, RelationSymbol.EQ, lc);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else if (lc.equals(rc)) {
				result = new RationalRelComparisonResult(EntailmentStatus.EQUIVALENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		default:
			throw new AssertionError("unknown value: " + rRel);
		}
		return result;
	}

	/**
	 * Compares {@code t + lc < 0} with {@code t + rc rRel 0}.
	 */
	private static RationalRelComparisonResult compareHelperLess(final Rational lc, final RelationSymbol rRel,
			final Rational rc) {
		final RationalRelComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case EQ:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.INCONSISTENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.UNKNOWN, null, null);
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) < 0) {
				result = new RationalRelComparisonResult(EntailmentStatus.EXPLIES, null, null);
			} else if (lc.equals(rc)) {
				result = new RationalRelComparisonResult(EntailmentStatus.EQUIVALENT, null, null);
			} else {
				result = new RationalRelComparisonResult(EntailmentStatus.IMPLIES, null, null);
			}
			break;
		default:
			throw new AssertionError("unknown value: " + rRel);
		}
		return result;
	}

}
