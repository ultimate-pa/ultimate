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
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public final class PolynomialRelationUtils {

	private PolynomialRelationUtils() {
		// utility class
	}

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

		EntailmentStatus reverseDirection() {
			return switch (this) {
			case INCONSISTENT, EQUIVALENT, FUSIBLE, UNKNOWN -> this;
			case IMPLIES -> EXPLIES;
			case EXPLIES -> IMPLIES;
			};
		}
	}

	/**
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

		public PolyRelComparisonResult reverseDirection() {
			return new PolyRelComparisonResult(entailmentStatus.reverseDirection(), fusedRelation);
		}
	}

	/**
	 * Result of a comparison of two relations {@code lhs} and {@code rhs}.
	 *
	 * @param entailmentStatus
	 *            the {@link EntailmentStatus}, {@link EntailmentStatus#FUSIBLE} if the relations can be fused,
	 *            {@link EntailmentStatus#UNKNOWN} if no relationship was detected
	 * @param fusedRelationSymbol
	 *            the relation symbol {@code ▷} of the fused relation, or {@code null} if the relations are not fusible.
	 *            The conjunction of {@code lhs} and {@code rhs} is equivalent to the fused relation {@code t + c ▷ 0}
	 *            where {@code c} is the fused constant and {@code t} is the term that is shared by both relations. The
	 *            fused relation is expressed with respect to {@code lhs}:
	 *            <ul>
	 *            <li>If {@code lhs} is a {@link PolynomialRelation} {@code V + d ▷ 0} with variable part {@code V},
	 *            then {@code t} is {@code V}.
	 *            <li>If {@code lhs} is a {@link BitvectorInequalityWithConstant} {@code P ▷ k}, then {@code t} is
	 *            {@code -P}, i.e., the fused relation is {@code c ▷ P}, where {@code c} is an integer in the range of
	 *            the signedness of the relation. For an equality this is {@code P = c}.
	 *            </ul>
	 *            The fused relation symbol is one of {@code =}, {@code <}, {@code >}, also for bitvectors. For
	 *            bitvectors {@code <} and {@code >} have to be read as comparisons in the signedness of the compared
	 *            relations. The fused relation does not change if the direction is reversed, since both relations have
	 *            the same term {@code t}.
	 * @param fusedConstant
	 *            the constant of the fused relation, or {@code null} if the relations are not fusible. Non-null iff
	 *            {@code fusedRelationSymbol} is non-null iff {@code entailmentStatus} is
	 *            {@link EntailmentStatus#FUSIBLE}.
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

		/**
		 * @return the result of the comparison of {@code rhs} and {@code lhs}. Only the {@link EntailmentStatus} is
		 *         reversed, the fused relation does not change because both relations have the same term {@code t}.
		 */
		public RationalRelComparisonResult reverseDirection() {
			return new RationalRelComparisonResult(entailmentStatus.reverseDirection(), fusedRelationSymbol,
					fusedConstant);
		}
	}

	/**
	 * Compares two arbitrary {@link IPolynomialRelation}s. Works for every combination of subtypes, for relations of
	 * different sorts, and for relations about different expressions. If direct comparison of the current
	 * representations does not yield a result, the alternative representation of {@code rhs} (see
	 * {@link IPolynomialRelation#constructAlternativeRepresentation()}) is tried as well. Since the alternative
	 * representation is equivalent to {@code rhs}, its result applies to {@code rhs} unchanged.
	 *
	 * @return the relationship of {@code lhs} to {@code rhs}, {@link PolyRelComparisonResult#UNKNOWN} if no
	 *         relationship was detected. An unknown result does not mean that there is no relationship.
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
	 * that).
	 *
	 * @return the relationship of {@code lhs} to {@code rhs}, {@link PolyRelComparisonResult#UNKNOWN} if no
	 *         relationship was detected.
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
	 * Compares two {@link BitvectorInequalityWithConstant}s with the same non-constant side {@code P}. Both relations
	 * are reduced to relations over the integers: {@code P ▷ k} is {@code k ▷' P}, where {@code ▷'} is {@code ▷} with
	 * swapped parameters (see {@link RelationSymbol#swapParameters()}), i.e., {@code (-P) + k ▷' 0}, where {@code k} is
	 * read as an integer in the signedness of the relation. Since the value of {@code P} (read with the same
	 * signedness) is an integer in the range of that signedness, every result that holds over the integers also holds
	 * here. Hence we can use {@link #compareHelper(boolean, RelationSymbol, RelationSymbol, Rational, Rational)}.
	 * Because we swap instead of negating, the constant {@code k} is passed unchanged and a fused constant {@code c}
	 * directly means {@code P = c}. Returns {@link PolyRelComparisonResult#UNKNOWN} if the signedness differs or if the
	 * constants of the non-constant sides differ.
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
	 * Compares a bitvector equality or disequality with a {@link BitvectorInequalityWithConstant} {@code P ▷ k} about
	 * the same expression {@code P}. The equality (resp. disequality) is first rewritten to {@code P = r} (resp.
	 * {@code P != r}), see {@link #computeRhsConstantForLhs}. Now both relations have the form {@code P ▷ constant}. As
	 * in {@link #compareRepresentations(BitvectorInequalityWithConstant, BitvectorInequalityWithConstant)} they are
	 * reduced to relations over the integers by swapping the parameters ({@code (-P) + r = 0} resp.
	 * {@code (-P) + r != 0} and {@code (-P) + k ▷' 0}), where {@code r} and {@code k} are read as integers in the
	 * signedness of the inequality, and compared via
	 * {@link #compareHelper(boolean, RelationSymbol, RelationSymbol, Rational, Rational)}.
	 */
	private static PolyRelComparisonResult compareRepresentations(final PolynomialRelation polyRel,
			final BitvectorInequalityWithConstant bvInequality) {
		final RelationSymbol polyRelationSymbol = polyRel.getRelationSymbol();
		if (polyRelationSymbol != RelationSymbol.EQ && polyRelationSymbol != RelationSymbol.DISTINCT) {
			throw new AssertionError("expected equality or disequality, got " + polyRelationSymbol);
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
	 * Compares two {@link BitvectorInequalityWithoutConstant}s with the same sides. Both are in canonical form, i.e.,
	 * they use one of the four "less" symbols. Two non-strict relations with swapped sides ({@code a <= b} and
	 * {@code b <= a}) are fused to the equality {@code a = b}.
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
	 * Converts a strict bound into its equivalent non-strict form (e.g. {@code x <u 9} behaves like {@code x <=u 8}).
	 * Returns {@code null} if that conversion would underflow/overflow.
	 */
	static BitvectorConstant effectiveInclusiveBoundary(final BitvectorInequalityWithConstant rel) {
		final BitvectorConstant constant = rel.getRhsAsConstant();
		if (!rel.getRelationSymbol().isStrictRelation()) {
			return constant;
		}
		final BvSignedness signedness = rel.getRelationSymbol().getSignedness();
		final Sort sort = rel.getSort();
		final int width = SmtSortUtils.getBitvectorLength(sort);
		final BitvectorConstant one = BitvectorUtils.constructBitvectorConstant(BigInteger.ONE, sort);
		if (rel.constantIsUpperBound()) {
			// "x < c" -> "x <= c-1"; underflow if c is already the minimum
			if (constant.equals(BitvectorConstant.minValue(width, signedness))) {
				return null;
			}
			return BitvectorConstant.bvsub(constant, one);
		} else {
			// "c < x" -> "c+1 <= x"; overflow if c is already the maximum
			if (constant.equals(BitvectorConstant.maxValue(width, signedness))) {
				return null;
			}
			return BitvectorConstant.bvadd(constant, one);
		}
	}

	/**
	 * Rewrites the bitvector equality {@code Q = 0} (resp. disequality {@code Q != 0}) such that {@code lhsPolynomial}
	 * {@code P} is on the left-hand side: returns the constant {@code r} such that {@code P = r} (resp. {@code P != r})
	 * is equivalent to the given relation. Returns {@code null} if this is not possible, i.e., if the variables of
	 * {@code P} and {@code Q} differ (also after negating the coefficients), if {@code P} has no variables, or if the
	 * sort is not a bitvector sort. Let {@code c} be the constant part of a polynomial. With the same coefficients
	 * {@code r = c(P) - c(Q)}, with negated coefficients {@code r = c(P) + c(Q)}. This is also correct if the numbers
	 * wrap around, because adding a constant is invertible modulo 2^n. This does not hold for inequalities, which is
	 * why {@code P} keeps its own constant.
	 */
	static BitvectorConstant computeRhsConstantForLhs(final AbstractGeneralizedAffineTerm<?> lhsPolynomial,
			final IPolynomialRelation equalityOrDisequality) {
		final Sort sort = lhsPolynomial.getSort();
		final AbstractGeneralizedAffineTerm<?> relationTerm = equalityOrDisequality.getPolynomialTerm();
		if (!SmtSortUtils.isBitvecSort(sort) || !sort.equals(relationTerm.getSort())) {
			return null;
		}
		if (lhsPolynomial.getAbstractVariable2Coefficient().isEmpty()) {
			// a constant has no unknown value
			return null;
		}
		final BitvectorConstant expressionConstant =
				BitvectorUtils.constructBitvectorConstant(lhsPolynomial.getConstant().numerator(), sort);
		final BitvectorConstant relationConstant =
				BitvectorUtils.constructBitvectorConstant(relationTerm.getConstant().numerator(), sort);
		switch (variablePartSign(lhsPolynomial, relationTerm)) {
		case 1:
			return BitvectorConstant.bvsub(expressionConstant, relationConstant);
		case -1:
			return BitvectorConstant.bvadd(expressionConstant, relationConstant);
		default:
			return null;
		}
	}

	/**
	 * Compares the variable parts of two polynomials, the constants are ignored.
	 *
	 * @return 1 if {@code p} and {@code q} have the same variables with the same coefficients, -1 if they have the same
	 *         variables and all coefficients of {@code q} are the negated coefficients of {@code p}, and 0 otherwise.
	 */
	private static int variablePartSign(final AbstractGeneralizedAffineTerm<?> p,
			final AbstractGeneralizedAffineTerm<?> q) {
		if (p.getAbstractVariable2Coefficient().equals(q.getAbstractVariable2Coefficient())) {
			return 1;
		}
		final AbstractGeneralizedAffineTerm<?> negated =
				(AbstractGeneralizedAffineTerm<?>) PolynomialTermOperations.mul(p, Rational.MONE);
		if (negated.getAbstractVariable2Coefficient().equals(q.getAbstractVariable2Coefficient())) {
			return -1;
		}
		return 0;
	}

	/**
	 * Compares two {@link PolynomialRelation}s {@code V + c ▷ 0} with the same variable part {@code V}. The caller
	 * ensures that both relations have the same sort.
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

	private static boolean compareHelperDoubleCheck(final boolean haveIntegralSort,
			final RelationSymbol lhsRelationSymbol, final RelationSymbol rhsRelationSymbol, final Rational lhsConstant,
			final Rational rhsConstant, final RationalRelComparisonResult result) {
		final RationalRelComparisonResult otherDirection =
				compareHelper(haveIntegralSort, rhsRelationSymbol, lhsRelationSymbol, rhsConstant, lhsConstant);
		return result.reverseDirection().equals(otherDirection);
	}

	/**
	 * Compare the relations lc lrel 0 and rc rrel 0.
	 * 
	 * @param haveIntegralSort
	 *            whether the sort of the relations is integral (int or bitvector) or real. This is relevant for
	 *            non-strict relations, since e.g., c >= 1 and c > 0 are equivalent for integral sorts, but not for real
	 *            sorts.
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
	 * Compare the relations lc lrel 0 and rc rrel 0.
	 *
	 * Consider lc and rc as rationals, so that e.g., c > 0 and c >=1 are not considered equivalent.
	 * <p>
	 * Besides the {@link EntailmentStatus} the result also contains the fused relation if the conjunction of both
	 * relations is equivalent to a single relation that is different from both. This is the case iff both constants are
	 * the same ({@code c}) and
	 * <ul>
	 * <li>one relation is {@code <=} and the other is {@code >=}, the fused relation is {@code t + c = 0},
	 * <li>one relation is {@code !=} and the other is {@code <=}, the fused relation is {@code t + c < 0},
	 * <li>one relation is {@code !=} and the other is {@code >=}, the fused relation is {@code t + c > 0}.
	 * </ul>
	 * The fused relation symbol is always one of {@code =}, {@code <}, {@code >}, also for bitvectors. For integral
	 * sorts the strict relations were normalized to non-strict relations before (see
	 * {@link #compareHelper(boolean, RelationSymbol, RelationSymbol, Rational, Rational)}), hence e.g. {@code x < 6}
	 * and {@code x >= 5} are fused as well. For reals two strict relations and a strict and a non-strict relation in
	 * opposite directions with the same constant are inconsistent, hence there is nothing to fuse.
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
	 * Compare the relations lc neq 0 and rc rrel 0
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
	 * Compare the relations lc = 0 and rc rrel 0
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
	 * Compare the relations lc >= 0 and rc rrel 0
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
	 * Compare the relations lc > 0 and rc rrel 0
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
	 * Compare the relations lc <= 0 and rc rrel 0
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
	 * Compare the relations lc < 0 and rc rrel 0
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
