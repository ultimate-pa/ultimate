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

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * {@link IBitvectorInequalityRelation} in which no side is a constant, e.g. {@code x <=u y}. In canonical form only the
 * four "less" symbols occur, a "greater" symbol is mirrored by swapping the sides. Two such relations are only compared
 * syntactically, i.e., if they have the same or swapped sides (see {@link PolynomialRelationUtils}), e.g.,
 * {@code x <=u y} and {@code y <=u x} are fused to {@code x = y}.
 *
 * @author Roman Vintonyak
 * @author Matthias Heizmann (matthias.heizmann@iste.uni-stuttgart.de)
 */
public class BitvectorInequalityWithoutConstant implements IBitvectorInequalityRelation {

	enum Side {
		LHS, RHS
	}

	private final RelationSymbol mRelationSymbol;
	private final AbstractGeneralizedAffineTerm<?> mLhs;
	private final AbstractGeneralizedAffineTerm<?> mRhs;

	/**
	 * See {@link #getKeySide()}. The choice must not depend on which side is the left-hand side, otherwise a relation
	 * and its negation (which swaps the sides) would get different keys and would not be compared.
	 */
	private final Side mKey;

	/**
	 * Expects the canonical form, see {@link IBitvectorInequalityRelation}. Use
	 * {@link IBitvectorInequalityRelation#of(Script, Term)} to construct instances.
	 */
	BitvectorInequalityWithoutConstant(final RelationSymbol relationSymbol, final AbstractGeneralizedAffineTerm<?> lhs,
			final AbstractGeneralizedAffineTerm<?> rhs) {
		assert !relationSymbol.isSomeGreaterRelationSymbol() : "not in canonical form";
		mRelationSymbol = relationSymbol;
		mLhs = lhs;
		mRhs = rhs;
		assert !lhs.isConstant() && !rhs.isConstant() : "no side may be constant";
		// Symmetric choice of the key side, see mKey.
		final int lhsHashCode = lhs.hashCode();
		final int rhsHashCode = rhs.hashCode();
		if (lhsHashCode > rhsHashCode) {
			mKey = Side.LHS;
		} else if (lhsHashCode < rhsHashCode) {
			mKey = Side.RHS;
		} else {
			// If both hash codes are equal, we take the lexicographic order of the string representations.
			mKey = lhs.toString().compareTo(rhs.toString()) > 0 ? Side.LHS : Side.RHS;
		}
	}

	@Override
	public RelationSymbol getRelationSymbol() {
		return mRelationSymbol;
	}

	@Override
	public AbstractGeneralizedAffineTerm<?> getLhs() {
		return mLhs;
	}

	@Override
	public AbstractGeneralizedAffineTerm<?> getRhs() {
		return mRhs;
	}

	/**
	 * @return one of the two sides, chosen independently of their order, hence a relation and its negation return the
	 *         same side. {@link PolyPoNe} stores the relation under the variable part of this side.
	 */
	public AbstractGeneralizedAffineTerm<?> getKeySide() {
		return switch (mKey) {
		case LHS -> mLhs;
		case RHS -> mRhs;
		};
	}

	/**
	 * Negating one of the 4 "less" symbols gives a "greater" symbol. We mirror it and swap the sides to stay in
	 * canonical form: the negation of {@code x <u y} is {@code x >=u y}, which is stored as {@code y <=u x}.
	 */
	@Override
	public BitvectorInequalityWithoutConstant negate() {
		return new BitvectorInequalityWithoutConstant(mRelationSymbol.negate().swapParameters(), mRhs, mLhs);
	}

	/**
	 * {@code lhs op rhs} becomes {@code complement(rhs) op complement(lhs)}. The symbol does not change, so the result
	 * is in canonical form.
	 */
	@Override
	public BitvectorInequalityWithoutConstant constructAlternativeRepresentation() {
		return new BitvectorInequalityWithoutConstant(mRelationSymbol, mRhs.complement(), mLhs.complement());
	}

	@Override
	public String toString() {
		return String.format("(%s, %s, %s)", mRelationSymbol, mLhs, mRhs);
	}

	@Override
	public Term toTerm(final Script script) {
		return getRelationSymbol().constructTerm(script, getLhs().toTerm(script), getRhs().toTerm(script));
	}

}
