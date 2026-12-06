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

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.BitvectorUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant.BvSignedness;

/**
 * Provides static methods for IPolynomialRelations
 * 
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public class PolynomialRelationUtils {

	public enum ComparisonResult {
		INCONSISTENT, IMPLIES, EXPLIES, EQUIVALENT;

		public ComparisonResult reverseDirection() {
			final ComparisonResult result;
			switch (this) {
			case EQUIVALENT:
				result = this;
				break;
			case EXPLIES:
				result = IMPLIES;
				break;
			case IMPLIES:
				result = EXPLIES;
				break;
			case INCONSISTENT:
				result = this;
				break;
			default:
				throw new AssertionError("unknown value " + this);
			}
			return result;
		}
	}

	/**
	 * Compares two arbitrary {@link IPolynomialRelation}s. Works for every combination of subtypes, for relations of
	 * different sorts, and for relations about different expressions. If direct comparison of the current
	 * representations does not yield a result, the alternative representation of {@code rhs} (see
	 * {@link IPolynomialRelation#constructAlternativeRepresentation()}) is tried as well. Since the alternative
	 * representation is equivalent to {@code rhs}, its result applies to {@code rhs} unchanged.
	 *
	 * @return the relationship of {@code lhs} to {@code rhs}, or {@code null} if no relationship was detected. A
	 *         {@code null} result does not mean that there is no relationship.
	 */
	public static ComparisonResult compare(final IPolynomialRelation lhs, final IPolynomialRelation rhs) {
		if (!lhs.getSort().equals(rhs.getSort())) {
			return null;
		}
		final ComparisonResult result = compareRepresentations(lhs, rhs);
		if (result != null) {
			return result;
		}
		return compareRepresentations(lhs, rhs.constructAlternativeRepresentation());
	}

	/**
	 * Compares two relations as they are, i.e., without trying alternative representations (use {@link #compare} for
	 * that).
	 *
	 * @return the relationship of {@code lhs} to {@code rhs}, or {@code null} if no relationship was detected.
	 */
	public static ComparisonResult compareRepresentations(final IPolynomialRelation lhs, final IPolynomialRelation rhs) {
		if (!lhs.getSort().equals(rhs.getSort())) {
			return null;
		}
		if (lhs instanceof PolynomialRelation && rhs instanceof PolynomialRelation) {
			return compareRepresentations((PolynomialRelation) lhs, (PolynomialRelation) rhs);
		}
		if (lhs instanceof BitvectorInequalityWithConstant && rhs instanceof BitvectorInequalityWithConstant) {
			return compareRepresentations((BitvectorInequalityWithConstant) lhs,
					(BitvectorInequalityWithConstant) rhs);
		}
		if (lhs instanceof PolynomialRelation && rhs instanceof BitvectorInequalityWithConstant) {
			return compareRepresentations((PolynomialRelation) lhs,
					(BitvectorInequalityWithConstant) rhs);
		}
		if (lhs instanceof BitvectorInequalityWithConstant && rhs instanceof PolynomialRelation) {
			final ComparisonResult result = compareRepresentations((PolynomialRelation) rhs,
					(BitvectorInequalityWithConstant) lhs);
			return result == null ? null : result.reverseDirection();
		}
		if (lhs instanceof BitvectorInequalityWithoutConstant && rhs instanceof BitvectorInequalityWithoutConstant) {
			return compareRepresentations((BitvectorInequalityWithoutConstant) lhs,
					(BitvectorInequalityWithoutConstant) rhs);
		}
		return null;
	}

	private static boolean areEqualPolynomials(final AbstractGeneralizedAffineTerm<?> p1,
			final AbstractGeneralizedAffineTerm<?> p2) {
		return p1.getConstant().equals(p2.getConstant())
				&& p1.getAbstractVariable2Coefficient().equals(p2.getAbstractVariable2Coefficient());
	}

	private static boolean sameOrientation(final IBitvectorInequalityRelation l, final IBitvectorInequalityRelation r) {
		return areEqualPolynomials(l.getLhs(), r.getLhs()) && areEqualPolynomials(l.getRhs(), r.getRhs());
	}

	private static boolean swappedOrientation(final IBitvectorInequalityRelation l,
			final IBitvectorInequalityRelation r) {
		return areEqualPolynomials(l.getLhs(), r.getRhs()) && areEqualPolynomials(l.getRhs(), r.getLhs());
	}

	/**
	 * Compares two {@link BitvectorInequalityWithConstant}s with the same non-constant side {@code P}. Both
	 * relations are reduced to relations over the integers: {@code P ▷ k} is {@code P + (-k) ▷ 0}, where {@code k}
	 * is read as an integer in the signedness of the relation. Since the value of {@code P} (read with the same
	 * signedness) is an integer in the range of that signedness, every result that holds over the integers also holds
	 * here. Hence we can use {@link #compare(boolean, RelationSymbol, RelationSymbol, Rational, Rational)}. Returns
	 * {@code null} if the signedness differs or if the constants of the non-constant sides differ.
	 */
	private static ComparisonResult compareRepresentations(final BitvectorInequalityWithConstant lhs,
			final BitvectorInequalityWithConstant rhs) {
		if (!lhs.getLhs().getAbstractVariable2Coefficient().equals(rhs.getLhs().getAbstractVariable2Coefficient())) {
			return null;
		}
		if (!lhs.getLhs().getConstant().equals(rhs.getLhs().getConstant())) {
			// E.g. x+1 <=u 5 vs. x <=u 5: because of wraparound the bounds are not related (consider x = 255).
			return null;
		}
		final BvSignedness signedness = lhs.getRelationSymbol().getSignedness();
		if (signedness != rhs.getRelationSymbol().getSignedness()) {
			// Unsigned and signed comparisons read the same bits as different numbers.
			return null;
		}
		final RelationSymbol lhsRelationSymbol = lhs.getRelationSymbol();
		final RelationSymbol rhsRelationSymbol = rhs.getRelationSymbol();
		final Rational lhsConstant = toInteger(lhs.getRhsAsConstant(), signedness).negate();
		final Rational rhsConstant = toInteger(rhs.getRhsAsConstant(), signedness).negate();
		final ComparisonResult result = compare(true, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant);
		assert doubleCheck(true, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant, result)
				: "double check failed";
		return result;
	}

	/**
	 * Compares a bitvector equality or disequality with a {@link BitvectorInequalityWithConstant} {@code P ▷ k} about
	 * the same expression {@code P}. The equality (resp. disequality) is first rewritten to {@code P = r} (resp.
	 * {@code P != r}), see {@link #computeRhsConstantForLhs}. Now both relations have the form {@code P ▷ constant}.
	 * They are reduced to relations over the integers ({@code P - r = 0} resp. {@code P - r != 0} and
	 * {@code P - k ▷ 0}), where {@code r} and {@code k} are read as integers in the signedness of the inequality, and
	 * compared via {@link #compare(boolean, RelationSymbol, RelationSymbol, Rational, Rational)}.
	 */
	private static ComparisonResult compareRepresentations(final PolynomialRelation polyRel,
			final BitvectorInequalityWithConstant bvInequality) {
		final RelationSymbol polyRelationSymbol = polyRel.getRelationSymbol();
		if (polyRelationSymbol != RelationSymbol.EQ && polyRelationSymbol != RelationSymbol.DISTINCT) {
			throw new AssertionError("expected equality or disequality, got " + polyRelationSymbol);
		}
		final BitvectorConstant rhsConstant = computeRhsConstantForLhs(bvInequality.getLhs(), polyRel);
		if (rhsConstant == null) {
			return null;
		}
		final RelationSymbol bvRelationSymbol = bvInequality.getRelationSymbol();
		final BvSignedness signedness = bvRelationSymbol.getSignedness();
		final Rational polyConstant = toInteger(rhsConstant, signedness).negate();
		final Rational bvConstant = toInteger(bvInequality.getRhsAsConstant(), signedness).negate();
		final ComparisonResult result = compare(true, polyRelationSymbol, bvRelationSymbol, polyConstant, bvConstant);
		assert doubleCheck(true, polyRelationSymbol, bvRelationSymbol, polyConstant, bvConstant, result)
				: "double check failed";
		return result;
	}

	/**
	 * @return the integer that the bitvector {@code bv} represents if it is read with the given signedness.
	 */
	private static Rational toInteger(final BitvectorConstant bv, final BvSignedness signedness) {
		final BigInteger value;
		switch (signedness) {
		case SIGNED:
			value = bv.toSignedInt();
			break;
		case UNSIGNED:
			value = bv.getValue();
			break;
		default:
			throw new AssertionError("unknown value " + signedness);
		}
		return Rational.valueOf(value, BigInteger.ONE);
	}

	/**
	 * Compares two {@link BitvectorInequalityWithoutConstant}s with the same sides. Both are in canonical form, i.e.,
	 * they use one of the four "less" symbols.
	 */
	private static ComparisonResult compareRepresentations(final BitvectorInequalityWithoutConstant lhs,
			final BitvectorInequalityWithoutConstant rhs) {
		final RelationSymbol lhsSymbol = lhs.getRelationSymbol();
		final RelationSymbol rhsSymbol = rhs.getRelationSymbol();
		if (isUnsigned(lhsSymbol) != isUnsigned(rhsSymbol)) {
			return null;
		}
		final boolean lhsStrict = lhsSymbol.isStrictRelation();
		final boolean rhsStrict = rhsSymbol.isStrictRelation();
		if (sameOrientation(lhs, rhs)) {
			if (lhsStrict == rhsStrict) {
				return ComparisonResult.EQUIVALENT;
			}
			// a < b implies a <= b
			return lhsStrict ? ComparisonResult.IMPLIES : ComparisonResult.EXPLIES;
		}
		if (swappedOrientation(lhs, rhs)) {
			// a < b together with b < a or b <= a is inconsistent, a <= b and b <= a is a = b
			return lhsStrict || rhsStrict ? ComparisonResult.INCONSISTENT : null;
		}
		return null;
	}

	private static boolean isUnsigned(final RelationSymbol symbol) {
		return symbol.getSignedness() == BvSignedness.UNSIGNED;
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
		final Sort sort = rel.getLhs().getSort();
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
	 * Rewrites the bitvector equality {@code Q = 0} (resp. disequality {@code Q != 0}) such that
	 * {@code lhsPolynomial} {@code P} is on the left-hand side: returns the constant {@code r} such that
	 * {@code P = r} (resp. {@code P != r}) is equivalent to the given relation. Returns {@code null} if this is not
	 * possible, i.e., if the variables of {@code P} and {@code Q} differ (also after negating the coefficients), if
	 * {@code P} has no variables, or if the sort is not a bitvector sort. Let {@code c} be the constant part of a
	 * polynomial. With the same coefficients {@code r = c(P) - c(Q)}, with negated coefficients
	 * {@code r = c(P) + c(Q)}. This is also correct if the numbers wrap around, because adding a constant is
	 * invertible modulo 2^n. This does not hold for inequalities, which is why {@code P} keeps its own constant.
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
	 * @return 1 if {@code p} and {@code q} have the same variables with the same coefficients, -1 if they have the
	 *         same variables and all coefficients of {@code q} are the negated coefficients of {@code p}, and 0
	 *         otherwise.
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

	private static ComparisonResult compareRepresentations(final PolynomialRelation lhs,
			final PolynomialRelation rhs) {
		if (!lhs.getPolynomialTerm().getSort().equals(rhs.getPolynomialTerm().getSort())) {
			return null;
		}
		final AbstractGeneralizedAffineTerm<?> lhsTerm = lhs.getPolynomialTerm();
		final AbstractGeneralizedAffineTerm<?> rhsTerm = rhs.getPolynomialTerm();
		if (!lhsTerm.getAbstractVariable2Coefficient().equals(rhsTerm.getAbstractVariable2Coefficient())) {
			return null;
		}
		final RelationSymbol lhsRelationSymbol = lhs.getRelationSymbol();
		final RelationSymbol rhsRelationSymbol = rhs.getRelationSymbol();
		final Rational lhsConstant = lhs.getPolynomialTerm().getConstant();
		final Rational rhsConstant = rhs.getPolynomialTerm().getConstant();
		boolean haveIntegralSort = SmtSortUtils.isIntSort(lhs.getSort()) || SmtSortUtils.isBitvecSort(lhs.getSort());
		final ComparisonResult result =
				compare(haveIntegralSort, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant);
		assert doubleCheck(haveIntegralSort, lhsRelationSymbol, rhsRelationSymbol, lhsConstant, rhsConstant, result)
				: "double check failed";
		return result;
	}

	private static boolean doubleCheck(boolean haveIntegralSort, final RelationSymbol lhsRelationSymbol,
			final RelationSymbol rhsRelationSymbol, final Rational lhsConstant, final Rational rhsConstant,
			final ComparisonResult result) {
		final ComparisonResult otherDirection =
				compare(haveIntegralSort, rhsRelationSymbol, lhsRelationSymbol, rhsConstant, lhsConstant);
		if (result == null) {
			return (otherDirection == null);
		} else {
			return result.reverseDirection().equals(otherDirection);
		}
	}

	/**
	 * Compare the relations lc lrel 0 and rc rrel 0.
	 * 
	 * @param haveIntegralSort
	 *            whether the sort of the relations is integral (int or bitvector) or real. This is relevant for
	 *            non-strict relations, since e.g., c >= 1 and c > 0 are equivalent for integral sorts, but not for real
	 *            sorts.
	 */
	private static ComparisonResult compare(boolean haveIntegralSort, final RelationSymbol lhsRelationSymbol,
			final RelationSymbol rhsRelationSymbol, final Rational lhsConstant, final Rational rhsConstant) {
		final RelationSymbol newLhsRelationSymbol;
		final Rational newLhsConstant;
		final RelationSymbol newRhsRelationSymbol;
		final Rational newRhsConstant;
		if (haveIntegralSort) {
			newLhsRelationSymbol = lhsRelationSymbol.getCorrespondingNonStrictRelationSymbol();
			newLhsConstant = lhsConstant.add(lhsRelationSymbol.getOffsetForStrictToNonstrictTransformation());
			newRhsRelationSymbol = rhsRelationSymbol.getCorrespondingNonStrictRelationSymbol();
			newRhsConstant = rhsConstant.add(rhsRelationSymbol.getOffsetForStrictToNonstrictTransformation());
		} else {
			newLhsRelationSymbol = lhsRelationSymbol;
			newLhsConstant = lhsConstant;
			newRhsRelationSymbol = rhsRelationSymbol;
			newRhsConstant = rhsConstant;
		}
		return compare(newLhsRelationSymbol, newRhsRelationSymbol, newLhsConstant, newRhsConstant);
	}

	/**
	 * Compare the relations lc lrel 0 and rc rrel 0.
	 *
	 * Consider lc and rc as rationals, so that e.g., c > 0 and c >=1 are not considered equivalent.
	 * 
	 */
	private static ComparisonResult compare(final RelationSymbol lhsRelationSymbol,
			final RelationSymbol rhsRelationSymbol, final Rational lhsConstant, final Rational rhsConstant) {
		final ComparisonResult result;
		switch (lhsRelationSymbol) {
		case DISTINCT:
			result = compareDistinct(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case EQ:
			result = compareEq(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			result = compareGeq(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			result = compareGreater(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			result = compareLeq(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			result = compareLess(lhsConstant, rhsRelationSymbol, rhsConstant);
			break;
		default:
			throw new AssertionError("unknown value: " + lhsRelationSymbol);
		}
		return result;
	}

	/**
	 * Compare the relations lc neq 0 and rc rrel 0
	 */
	private static ComparisonResult compareDistinct(final Rational lhsConstant, final RelationSymbol relationSymbol,
			final Rational rhsConstant) {
		final ComparisonResult result;
		switch (relationSymbol) {
		case DISTINCT:
			if (lhsConstant.equals(rhsConstant)) {
				result = ComparisonResult.EQUIVALENT;
			} else {
				result = null;
			}
			break;
		case EQ:
			if (lhsConstant.equals(rhsConstant)) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.EXPLIES;
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lhsConstant.compareTo(rhsConstant) > 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = null;
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lhsConstant.compareTo(rhsConstant) >= 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = null;
			}

			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lhsConstant.compareTo(rhsConstant) < 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = null;
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lhsConstant.compareTo(rhsConstant) <= 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = null;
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
	private static ComparisonResult compareEq(final Rational lc, final RelationSymbol rRel, final Rational rc) {
		final ComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.equals(rc)) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case EQ:
			if (lc.equals(rc)) {
				result = ComparisonResult.EQUIVALENT;
			} else {
				result = ComparisonResult.INCONSISTENT;
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.IMPLIES;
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
	private static ComparisonResult compareGeq(final Rational lc, final RelationSymbol rRel, final Rational rc) {
		final ComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.IMPLIES;
			} else {
				result = null;
			}
			break;
		case EQ:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.EXPLIES;
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.EXPLIES;
			} else if (lc.equals(rc)) {
				result = ComparisonResult.EQUIVALENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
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
	private static ComparisonResult compareGreater(final Rational lc, final RelationSymbol rRel, final Rational rc) {
		final ComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.IMPLIES;
			} else {
				result = null;
			}
			break;
		case EQ:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.EXPLIES;
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.EXPLIES;
			} else if (lc.equals(rc)) {
				result = ComparisonResult.EQUIVALENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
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
	private static ComparisonResult compareLeq(final Rational lc, final RelationSymbol rRel, final Rational rc) {
		final ComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.IMPLIES;
			} else {
				result = null;
			}
			break;
		case EQ:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.EXPLIES;
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) > 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.EXPLIES;
			} else if (lc.equals(rc)) {
				result = ComparisonResult.EQUIVALENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) <= 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = ComparisonResult.IMPLIES;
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
	private static ComparisonResult compareLess(final Rational lc, final RelationSymbol rRel, final Rational rc) {
		final ComparisonResult result;
		switch (rRel) {
		case DISTINCT:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.IMPLIES;
			} else {
				result = null;
			}
			break;
		case EQ:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = ComparisonResult.EXPLIES;
			}
			break;
		case GEQ:
		case BVSGE:
		case BVUGE:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
			}
			break;
		case GREATER:
		case BVSGT:
		case BVUGT:
			if (lc.compareTo(rc) >= 0) {
				result = ComparisonResult.INCONSISTENT;
			} else {
				result = null;
			}
			break;
		case LEQ:
		case BVSLE:
		case BVULE:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.EXPLIES;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		case LESS:
		case BVSLT:
		case BVULT:
			if (lc.compareTo(rc) < 0) {
				result = ComparisonResult.EXPLIES;
			} else if (lc.equals(rc)) {
				result = ComparisonResult.EQUIVALENT;
			} else {
				result = ComparisonResult.IMPLIES;
			}
			break;
		default:
			throw new AssertionError("unknown value: " + rRel);
		}
		return result;
	}

}
