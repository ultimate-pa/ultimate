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
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.SolvedBinaryRelation;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant.BvSignedness;

/**
 * {@link IBitvectorInequalityRelation} in which exactly one side is a constant, e.g. {@code x <=u 5},
 * {@code x >u 5}, {@code x + y <=u 5} or {@code (bvnot x) <=u 100}. The other side is any polynomial. {@link PolyPoNe}
 * treats that polynomial as one unknown value and compares such relations only by their constants. The constant is
 * never the minimum or maximum of the sort, such a relation collapses to true, false, an equality or a disequality
 * and is represented by a {@link PolynomialRelation} (see {@link #checkCollapseAtSortBoundary}).
 * <p>
 * <b>Canonical form.</b> The constant is always the right-hand side and is stored as a {@link BitvectorConstant}, the
 * polynomial is the left-hand side. Hence all eight symbols occur: with one of the four "less" symbols the constant
 * is an upper bound of the polynomial ({@code x <=u 5}), with one of the four "greater" symbols it is a lower bound
 * ({@code x >=u 5}), see {@link #constantIsUpperBound()}. {@link #toTerm(Script)} writes a lower bound with the mirrored
 * "less" symbol and the constant first ({@code 5 <=u x}), so the four "greater" symbols never occur in terms.
 * <p>
 * If the polynomial is a bare variable (coefficient 1, no offset, see {@link #isBareVariableVsBareConstant()}),
 * the relation can in addition be solved for its variable ({@link #solveForSubject(Script, Term)}).
 *
 * @author Roman Vintonyak
 */
public class BitvectorInequalityWithConstant implements IBitvectorInequalityRelation {

	private final RelationSymbol mRelationSymbol;
	private final AbstractGeneralizedAffineTerm<?> mLhs;
	private final BitvectorConstant mRhs;

	/**
	 * Constructs the relation {@code polynomial relationSymbol constant}. Use
	 * {@link IBitvectorInequalityRelation#of(Script, Term)} to construct instances.
	 */
	BitvectorInequalityWithConstant(final RelationSymbol relationSymbol,
			final AbstractGeneralizedAffineTerm<?> lhs, final BitvectorConstant rhs) {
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
	 * @return true iff the constant is an upper bound of the polynomial ({@code p <u c}, {@code p <=u c},
	 *         {@code p <s c}, {@code p <=s c}), false iff it is a lower bound ({@code p >u c}, {@code p >=u c},
	 *         {@code p >s c}, {@code p >=s c}).
	 */
	public boolean constantIsUpperBound() {
		return !mRelationSymbol.isSomeGreaterRelationSymbol();
	}

	/**
	 * The polynomial and the constant stay where they are, only the symbol is negated: the negation of
	 * {@code x <=u 5} is {@code x >u 5}.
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

	/**
	 * @return true iff the non-constant side of this relation is a bare variable (coefficient 1, no offset). Only for
	 *         this shape can the relation be solved for the variable.
	 */
	public boolean isBareVariableVsBareConstant() {
		return mLhs.getConstant().equals(Rational.ZERO)
				&& mLhs.getAbstractVariable2Coefficient().size() == 1
				&& mLhs.getAbstractVariable2Coefficient().values().iterator().next().equals(Rational.ONE);
	}

	/**
	 * Only meaningful if {@link #isBareVariableVsBareConstant()} is true.
	 */
	Term getBareVariableTerm(final Script script) {
		return mLhs.getAbstractVariableAsTerm2Coefficient(script).keySet().iterator().next();
	}

	private Term getConstantTerm(final Script script) {
		return BitvectorUtils.constructTerm(script, mRhs);
	}

	/**
	 * Extracts the key and the constant side in one call. The key is the whole non-constant expression (offset
	 * included), so two relations only share a key if their non-constant sides are the same expression.
	 */
	PolynomialAndConstant asPolynomialVsConstant(final Script script) {
		return new PolynomialAndConstant(mLhs.toTerm(script), mRhs);
	}

	/** Holds the key and the constant side of a {@link BitvectorInequalityWithConstant} together. */
	static final record PolynomialAndConstant(Term key, BitvectorConstant constantTerm) {
		public Term getKey() {
			return key();
		}

		public BitvectorConstant getConstantTerm() {
			return constantTerm;
		}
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
	 * Checks whether the relation {@code lhs relationSymbol rhs} collapses because the constant {@code rhs} is the
	 * minimum or maximum of the sort (unsigned or signed, depending on the symbol), independent of the value of
	 * {@code lhs}. In addition, strict/non-strict bounds one step away from the boundary can collapse to equality or
	 * disequality.
	 *
	 * Every relation whose constant is the minimum or maximum collapses:
	 * <ul>
	 * <li>{@code x <u MIN} and {@code x >u MAX} -&gt; {@code false} (no value is left)
	 * <li>{@code x <=u MIN} and {@code x >=u MAX} -&gt; {@code x = c} (exactly one value is left)
	 * <li>{@code x <=u MAX} and {@code x >=u MIN} -&gt; {@code true} (no value is excluded)
	 * <li>{@code x <u MAX} and {@code x >u MIN} -&gt; {@code x != c} (exactly one value is excluded)
	 * </ul>
	 * Also, adjacent constants collapse as follows:
	 * <ul>
	 * <li>strict upper bound at {@code MIN+1} and strict lower bound at {@code MAX-1} -&gt; equality (single value left),
	 * <li>non-strict upper bound at {@code MAX-1} and non-strict lower bound at {@code MIN+1} -&gt; disequality
	 *     (single value excluded).
	 * </ul>
	 * The signed symbols behave the same way against the signed minimum and maximum. Hence an instance of this class
	 * never has its constant at the minimum or maximum: the factory {@link IBitvectorInequalityRelation#of} returns a
	 * {@link PolynomialRelation} instead. {@link #negate()} and {@link #constructAlternativeRepresentation()} preserve
	 * this, because negation keeps the constant and the signedness, and the complement swaps minimum and maximum.
	 *
	 * @return the collapsed relation if the inequality collapses, otherwise {@code null}.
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

	/**
	 * Only handles the case where {@code subject} is already alone on the left-hand side (see
	 * {@link #isBareVariableVsBareConstant()}) - there is nothing to move or compute in that case, the answer is just
	 * the stored fields read back out. Returns {@code null} for anything else (a compound side, or another variable).
	 * Solving for a subject inside a bitvector expression would mean moving terms across the relation, which is
	 * unsound for bitvectors under wraparound, so it is not attempted.
	 */
	@Override
	public SolvedBinaryRelation solveForSubject(final Script script, final Term subject) {
		if (!isBareVariableVsBareConstant() || !subject.equals(getBareVariableTerm(script))) {
			// Wrong shape, or the subject is not the variable of this relation.
			return null;
		}
		return new SolvedBinaryRelation(subject, getConstantTerm(script), mRelationSymbol);
	}

}
