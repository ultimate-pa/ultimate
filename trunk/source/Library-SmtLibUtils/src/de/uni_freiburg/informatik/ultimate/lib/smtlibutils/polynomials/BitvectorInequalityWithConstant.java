/*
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
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant.BvSignedness;

/**
 * {@link IBitvectorInequalityRelation} in which exactly one side is a constant, e.g. {@code x <=u 5}, {@code x >u 5},
 * {@code x + y <=u 5} or {@code (bvnot x) <=u 100}. The other side is any polynomial. {@link PolyPoNe} treats that
 * polynomial as one unknown value and compares such relations only by their constants. A relation that collapses at the
 * sort boundary (e.g., {@code x <=u 0} is {@code x = 0}, see {@link #checkCollapseAtSortBoundary}) is represented by a
 * {@link PolynomialRelation} instead, hence the constant is never the minimum or maximum of the sort.
 * <p>
 * <b>Canonical form.</b> The constant is always the right-hand side and is stored as a {@link BitvectorConstant}, the
 * polynomial is the left-hand side. Hence all eight symbols occur: with one of the four "less" symbols the constant is
 * an upper bound of the polynomial ({@code x <=u 5}), with one of the four "greater" symbols it is a lower bound
 * ({@code x >=u 5}), see {@link #constantIsUpperBound()}. {@link #toTerm(Script)} writes a lower bound with the
 * mirrored "less" symbol and the constant first ({@code 5 <=u x}), so the four "greater" symbols never occur in terms.
 * <p>
 * If the polynomial is a variable or its complement, the relation can in addition be solved for this variable, see
 * {@link IBitvectorInequalityRelation#solveForSubject(Script, Term)}.
 *
 * @author Roman Vintonyak
 * @author Matthias Heizmann (matthias.heizmann@iste.uni-stuttgart.de)
 */
public class BitvectorInequalityWithConstant implements IBitvectorInequalityRelation {

	private final RelationSymbol mRelationSymbol;
	private final AbstractGeneralizedAffineTerm<?> mLhs;
	private final BitvectorConstant mRhs;

	/**
	 * Constructs the relation {@code polynomial relationSymbol constant}. Use
	 * {@link IBitvectorInequalityRelation#of(Script, Term)} to construct instances.
	 */
	BitvectorInequalityWithConstant(final RelationSymbol relationSymbol, final AbstractGeneralizedAffineTerm<?> lhs,
			final BitvectorConstant rhs) {
		assert !lhs.isConstant() : "left-hand side must not be constant";
		assert SmtSortUtils.getBitvectorLength(lhs.getSort()) == rhs.getIndex().intValueExact()
				: "polynomial and constant have different bit widths";
		assert checkCollapseAtSortBoundary(relationSymbol, lhs, rhs) == null
				: "constant is the minimum or maximum of the sort, the relation collapses";
		mRelationSymbol = relationSymbol;
		mLhs = lhs;
		mRhs = rhs;
	}

	@Override
	public RelationSymbol getRelationSymbol() {
		return mRelationSymbol;
	}

	/**
	 * @return the constant side of this relation
	 */
	public BitvectorConstant getRhsAsConstant() {
		return mRhs;
	}

	/**
	 * @return the non-constant side.
	 */
	@Override
	public AbstractGeneralizedAffineTerm<?> getLhs() {
		return mLhs;
	}

	/**
	 * @return the constant side as a polynomial term, see {@link #getRhsAsConstant()}
	 */
	@Override
	public AbstractGeneralizedAffineTerm<?> getRhs() {
		return AffineTerm.constructConstant(mLhs.getSort(), mRhs.getValue());
	}

	/**
	 * The polynomial and the constant stay where they are, only the symbol is negated: the negation of {@code x <=u 5}
	 * is {@code x >u 5}.
	 */
	@Override
	public BitvectorInequalityWithConstant negate() {
		return new BitvectorInequalityWithConstant(mRelationSymbol.negate(), mLhs, mRhs);
	}

	/**
	 * {@code p op c} becomes {@code complement(c) op complement(p)}. To keep the constant on the right-hand side we
	 * store it as {@code complement(p) op' complement(c)}, where {@code op'} is the mirrored symbol: the alternative
	 * representation of {@code x <=u 5} is {@code bvnot(x) >=u 250} (8 bit).
	 */
	@Override
	public BitvectorInequalityWithConstant constructAlternativeRepresentation() {
		return new BitvectorInequalityWithConstant(mRelationSymbol.swapParameters(), mLhs.complement(),
				BitvectorConstant.bvnot(mRhs));
	}

	@Override
	public String toString() {
		return String.format("(%s, %s, %s)", mRelationSymbol, mLhs, mRhs);
	}

	private Term getConstantTerm(final Script script) {
		return BitvectorUtils.constructTerm(script, mRhs);
	}

	/**
	 * The result never contains one of the four "greater" symbols: a lower bound {@code x >=u 5} is written as
	 * {@code 5 <=u x}. There is nothing to collapse here, because the constant is never the minimum or maximum of the
	 * sort (see {@link #checkCollapseAtSortBoundary}).
	 */
	@Override
	public Term toTerm(final Script script) {
		final Term polynomial = mLhs.toTerm(script);
		final Term constant = getConstantTerm(script);
		if (mRelationSymbol.isSomeLessRelationSymbol()) {
			return mRelationSymbol.constructTerm(script, polynomial, constant);
		}
		return mRelationSymbol.swapParameters().constructTerm(script, constant, polynomial);
	}

	/**
	 * @return the relation that {@code lhs relationSymbol rhs} collapses to because {@code rhs} is at or next to the
	 *         minimum or maximum of the sort (MIN and MAX in the signedness of the symbol), otherwise {@code null}. For
	 *         upper bounds (lower bounds are symmetric):
	 *         <ul>
	 *         <li>{@code x < MIN} is false, {@code x <= MAX} is true,
	 *         <li>{@code x <= MIN} and {@code x < MIN+1} are {@code x = MIN},
	 *         <li>{@code x < MAX} and {@code x <= MAX-1} are {@code x != MAX}.
	 *         </ul>
	 *         {@link #negate()} and {@link #constructAlternativeRepresentation()} never produce a collapsing relation:
	 *         negation keeps the constant and the signedness, the complement swaps minimum and maximum.
	 */
	static IPolynomialRelation checkCollapseAtSortBoundary(final RelationSymbol relationSymbol,
			final AbstractGeneralizedAffineTerm<?> lhs, final BitvectorConstant rhs) {
		final BvSignedness signedness = relationSymbol.getSignedness();
		final boolean strict = relationSymbol.isStrictRelation();
		final boolean constantIsUpperBound = !relationSymbol.isSomeGreaterRelationSymbol();
		final Sort sort = lhs.getSort();
		final BitvectorConstant min = BitvectorConstant.minValue(rhs.getIndex(), signedness);
		final BitvectorConstant max = BitvectorConstant.maxValue(rhs.getIndex(), signedness);
		final boolean constantIsMin = rhs.equals(min);
		final boolean constantIsMax = rhs.equals(max);
		final BitvectorConstant one = new BitvectorConstant(BigInteger.ONE, rhs.getIndex());
		final BitvectorConstant minPlusOne = BitvectorConstant.bvadd(min, one);
		final BitvectorConstant maxMinusOne = BitvectorConstant.bvsub(max, one);

		if (strict) {
			// Strict bounds at the boundary or directly next to it.
			if (constantIsUpperBound) {
				if (constantIsMin) {
					return PolynomialRelation.constructTrivialRelation(sort, false);
				}
				if (rhs.equals(minPlusOne)) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.EQ, lhs,
							AffineTerm.constructConstant(sort, min.getValue()));
				}
				if (constantIsMax) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.DISTINCT, lhs,
							AffineTerm.constructConstant(sort, max.getValue()));
				}
			} else {
				if (constantIsMax) {
					return PolynomialRelation.constructTrivialRelation(sort, false);
				}
				if (rhs.equals(maxMinusOne)) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.EQ, lhs,
							AffineTerm.constructConstant(sort, max.getValue()));
				}
				if (constantIsMin) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.DISTINCT, lhs,
							AffineTerm.constructConstant(sort, min.getValue()));
				}
			}
		} else {
			// Non-strict bounds at the boundary or directly next to it.
			if (constantIsUpperBound) {
				if (constantIsMin) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.EQ, lhs,
							AffineTerm.constructConstant(sort, min.getValue()));
				}
				if (rhs.equals(maxMinusOne)) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.DISTINCT, lhs,
							AffineTerm.constructConstant(sort, max.getValue()));
				}
				if (constantIsMax) {
					return PolynomialRelation.constructTrivialRelation(sort, true);
				}
			} else {
				if (constantIsMax) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.EQ, lhs,
							AffineTerm.constructConstant(sort, max.getValue()));
				}
				if (rhs.equals(minPlusOne)) {
					return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.DISTINCT, lhs,
							AffineTerm.constructConstant(sort, min.getValue()));
				}
				if (constantIsMin) {
					return PolynomialRelation.constructTrivialRelation(sort, true);
				}
			}
		}
		return null;
	}

}
