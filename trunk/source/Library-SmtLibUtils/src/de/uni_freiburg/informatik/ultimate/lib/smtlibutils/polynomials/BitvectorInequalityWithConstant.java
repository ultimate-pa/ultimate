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

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.BitvectorUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.SolvedBinaryRelation;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant.BvSignedness;

/**
 * {@link IBitvectorInequalityRelation} in which exactly one side is a constant, e.g. {@code x <=u 5},
 * {@code x >u 5}, {@code x + y <=u 5} or {@code (bvnot x) <=u 100}. The other side is any polynomial. {@link PolyPoNe}
 * treats that polynomial as one unknown value and compares such relations only by their constants. If the constant
 * sits at the minimum or maximum of the sort, the relation collapses to true, false or an equality (see
 * {@link #toTerm(Script)}).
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
	 * First tries {@link #tryCollapseAtSortBoundary(Script)} - a relation like {@code x <u 0} is always false, or
	 * {@code x <=u 0} is really just {@code x = 0}, purely because of where the constant sits relative to the
	 * sort's min/max, regardless of what the variable actually is. Falls back to the ordinary term construction
	 * when that doesn't apply (which is most of the time). The result never contains one of the four "greater"
	 * symbols: a lower bound {@code x >=u 5} is written as {@code 5 <=u x}.
	 */
	@Override
	public Term toTerm(final Script script) {
		final Term collapsed = tryCollapseAtSortBoundary(script);
		if (collapsed != null) {
			return collapsed;
		}
		final Term polynomial = mLhs.toTerm(script);
		final Term constant = getConstantTerm(script);
		if (mRelationSymbol.isSomeLessRelationSymbol()) {
			return mRelationSymbol.constructTerm(script, polynomial, constant);
		}
		return mRelationSymbol.swapParameters().constructTerm(script, constant, polynomial);
	}

	/**
	 * Detects relations that are always true, always false, or reducible to an equality, purely because the
	 * constant sits exactly at the sort's unsigned/signed minimum or maximum - independent of the actual value of
	 * the non-constant side. Returns {@code null} if the constant doesn't sit at a boundary (the common case - most
	 * relations don't collapse at all).
	 * <p>
	 * The 6 boundary patterns (shown unsigned; the signed symbols follow the same shape against the signed
	 * min/max instead). {@code x} stands for the non-constant side, which may be any polynomial, e.g.
	 * {@code x + y}:
	 * <ul>
	 * <li>{@code x <u MIN} -&gt; {@code false} (nothing is strictly below the minimum)
	 * <li>{@code x <=u MIN} -&gt; {@code x = MIN} (only the minimum itself satisfies "at most the minimum")
	 * <li>{@code x <=u MAX} -&gt; {@code true} (every value satisfies "at most the maximum")
	 * <li>{@code x >=u MIN} -&gt; {@code true} (every value satisfies "at least the minimum")
	 * <li>{@code x >u MAX} -&gt; {@code false} (nothing is strictly above the maximum)
	 * <li>{@code x >=u MAX} -&gt; {@code x = MAX} (only the maximum itself satisfies "at least the maximum")
	 * </ul>
	 * ({@code x >u MIN} and {@code x <u MAX} are deliberately not in this list - each only excludes exactly one
	 * value, so they're genuine constraints, not a collapse.)
	 */
	Term tryCollapseAtSortBoundary(final Script script) {
		final BvSignedness signedness = mRelationSymbol.getSignedness();
		final boolean strict = mRelationSymbol.isStrictRelation();
		final int width = SmtSortUtils.getBitvectorLength(mLhs.getSort());
		final boolean constantIsMin = mRhs.equals(BitvectorConstant.minValue(width, signedness));
		final boolean constantIsMax = mRhs.equals(BitvectorConstant.maxValue(width, signedness));

		if (constantIsUpperBound()) {
			if (constantIsMin) {
				return strict ? script.term("false") : buildBoundaryEquality(script);
			}
			if (constantIsMax && !strict) {
				return script.term("true");
			}
		} else {
			if (constantIsMax) {
				return strict ? script.term("false") : buildBoundaryEquality(script);
			}
			if (constantIsMin && !strict) {
				return script.term("true");
			}
		}
		// The constant is not at the boundary, the common case. Nothing to collapse.
		return null;
	}

	private Term buildBoundaryEquality(final Script script) {
		return RelationSymbol.EQ.constructTerm(script, mLhs.toTerm(script), getConstantTerm(script));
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
