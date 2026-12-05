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
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.BitvectorUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.BinaryNumericRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.SolvedBinaryRelation;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant;
import de.uni_freiburg.informatik.ultimate.util.datastructures.BitvectorConstant.BvOp;

/**
 * {@link IPolynomialRelation} for bitvector inequalities, i.e. {@code bvult}, {@code bvule}, {@code bvslt},
 * {@code bvsle} and their "greater" counterparts.
 * <p>
 * <b>Why a separate interface.</b> {@link PolynomialRelation} brings a relation {@code lhs op rhs} into the form
 * {@code lhs - rhs op 0}. That is sound for Int/Real inequalities and for equalities of every sort, but not for
 * bitvector inequalities, because the subtraction wraps around modulo 2^n: {@code x <=u 5} holds for
 * {@code x = 0..5}, while {@code x - 5 <=u 0} only holds for {@code x = 5}. The implementations therefore keep the
 * left-hand side ({@link #getLhs()}) and the right-hand side ({@link #getRhs()}) as two separate polynomial terms and
 * never combine them. Equalities and disequalities of bitvectors are not handled here, they stay on
 * {@link PolynomialRelation}.
 * <p>
 * <b>Canonical form.</b> Each implementation has its own canonical form, which is established by the factory. The
 * constructors of the implementations expect it. {@link #negate()} and {@link #constructAlternativeRepresentation()}
 * are implemented by the implementations and stay inside it.
 * <ul>
 * <li>{@link BitvectorInequalityWithConstant}: the constant is always the right-hand side. If the constant is on the
 * left, the sides are swapped and the symbol is mirrored, so all eight symbols occur. For example,
 * {@code (bvule 5 x)} is stored as {@code x bvuge 5}.
 * <li>{@link BitvectorInequalityWithoutConstant}: the four "greater" symbols are mirrored to their "less" counterpart
 * and the sides are swapped, so only BVULT, BVULE, BVSLT and BVSLE occur. For example, {@code (bvuge x y)} is
 * stored as {@code y bvule x}.
 * </ul>
 * {@link #toTerm(Script)} never produces one of the four "greater" symbols.
 * <p>
 * <b>Implementations.</b> What can be done with a relation depends on which sides are constants:
 * <ul>
 * <li>{@link BitvectorInequalityWithConstant}: exactly one side is a constant ({@code x <=u 5},
 * {@code x + y <=u 5}, {@code (bvnot x) <=u 100}). {@link PolyPoNe} treats the other side as one unknown value and
 * compares such relations only by their constants. If the other side is a bare variable, the relation can also be
 * solved for its variable. If the constant is the minimum or maximum of the sort, the factory returns a
 * {@link PolynomialRelation} instead (true, false, an equality or a disequality).
 * <li>{@link BitvectorInequalityWithoutConstant}: no side is a constant ({@code x <=u y}). There is no useful way
 * to compare these, {@link PolyPoNe} keeps them as they are.
 * </ul>
 * A relation with constants on both sides is not supported, it can be evaluated to true or false immediately.
 * <p>
 * <b>Alternative representation.</b> A fact about an expression {@code e} can also be written as a fact about its
 * bitwise complement {@code -e-1}. For 8 bit, {@code x <=u 5} says the same as {@code 250 <=u bvnot(x)}.
 * {@link #constructAlternativeRepresentation()} computes this second spelling, and {@link PolyPoNe} uses it to compare
 * facts that are written differently. Plain negation {@code v -> -v} cannot be used for this: it reverses the order
 * of the values except at 0 (unsigned) and at the most negative value (signed), which is also why {@link #mul} is not
 * supported. The complement {@code v -> -v-1} reverses the order of all values without an exception.
 * <p>
 * <b>Usage.</b> The shared factory methods of {@link IPolynomialRelation} deliberately never build these classes and
 * return {@code null} for bitvector inequalities; {@link PolyPoNe} calls {@link #of(Script, Term)} itself (see its
 * class documentation for how these relations are simplified). {@code equals} and {@code hashCode} are deliberately
 * not overridden: {@link PolyPoNe} relies on object identity.
 *
 * @author Roman Vintonyak
 */
public interface IBitvectorInequalityRelation extends IPolynomialRelation {

	/**
	 * Constructs a canonicalized {@link IBitvectorInequalityRelation} for a bitvector inequality {@code term}, or
	 * {@code null} if {@code term} is not a binary relation, isn't a bitvector inequality (e.g. an equality, or an
	 * Int/Real relation - this factory is not for those; equalities stay on {@link PolynomialRelation}, which is
	 * already sound for bitvector equality), or one of its sides could not be converted to a polynomial term.
	 * Null-safe on purpose - callers like {@link PolyPoNe} need to safely "try this, and if it doesn't apply, move
	 * on to something else" for an arbitrary atom, rather than assert a precondition only some callers could
	 * guarantee.
	 *
	 * @return a {@link BitvectorInequalityWithConstant} if exactly one side is a constant, otherwise a
	 *         {@link BitvectorInequalityWithoutConstant}. If one side is a constant and it is the minimum or maximum
	 *         of the sort, the relation is equivalent to true, false, an equality or a disequality and the result is
	 *         a {@link PolynomialRelation} (see {@link BitvectorInequalityWithConstant#checkCollapseAtSortBoundary}).
	 *         If both sides are constants, the relation is evaluated and the result is the trivial
	 *         {@link PolynomialRelation} {@code 0 = 0} (true) or {@code 1 = 0} (false).
	 */
	static IPolynomialRelation of(final Script script, final Term term) {
		final BinaryNumericRelation bnr = BinaryNumericRelation.convert(term);
		if (bnr == null || !bnr.getRelationSymbol().isConvexInequality()
				|| !SmtSortUtils.isBitvecSort(bnr.getLhs().getSort())) {
			// Not a bitvector inequality, so this interface is not responsible for it.
			return null;
		}
		final AbstractGeneralizedAffineTerm<?> polyLhs = transformToPolynomialTerm(script, bnr.getLhs());
		final AbstractGeneralizedAffineTerm<?> polyRhs = transformToPolynomialTerm(script, bnr.getRhs());
		if (polyLhs.isErrorTerm() || polyRhs.isErrorTerm()) {
			return null;
		}
		final RelationSymbol relationSymbol = bnr.getRelationSymbol();
		final boolean lhsIsConstant = polyLhs.isConstant();
		final boolean rhsIsConstant = polyRhs.isConstant();
		if (lhsIsConstant && rhsIsConstant) {
			// Evaluate the relation on the two constants. Subtracting the sides (as PolynomialRelation does) would be
			// unsound under wraparound, hence we use the bitvector semantics of BitvectorConstant.
			final boolean value = BitvectorConstant.apply(BvOp.valueOf(relationSymbol.toString()),
					toBitvectorConstant(polyLhs), toBitvectorConstant(polyRhs)).getBooleanResult();
			return PolynomialRelation.constructTrivialRelation(polyLhs.getSort(), value);
		}
		if (rhsIsConstant) {
			return constructWithConstant(relationSymbol, polyLhs, toBitvectorConstant(polyRhs));
		}
		if (lhsIsConstant) {
			return constructWithConstant(relationSymbol.swapParameters(), polyRhs, toBitvectorConstant(polyLhs));
		}
		if (relationSymbol.isSomeGreaterRelationSymbol()) {
			return new BitvectorInequalityWithoutConstant(relationSymbol.swapParameters(), polyRhs, polyLhs);
		}
		return new BitvectorInequalityWithoutConstant(relationSymbol, polyLhs, polyRhs);
	}

	/**
	 * Constructs {@code lhs relationSymbol rhs}. If the constant is the minimum or maximum of the sort, the relation
	 * collapses (see {@link BitvectorInequalityWithConstant#checkCollapseAtSortBoundary}) and the result is a
	 * {@link PolynomialRelation}: {@code 0 = 0} for true, {@code 1 = 0} for false, {@code lhs = rhs} for an equality
	 * and {@code lhs != rhs} for a disequality. Otherwise the result is a {@link BitvectorInequalityWithConstant}.
	 */
	private static IPolynomialRelation constructWithConstant(final RelationSymbol relationSymbol,
			final AbstractGeneralizedAffineTerm<?> lhs, final BitvectorConstant rhs) {
		final Sort sort = lhs.getSort();
		switch (BitvectorInequalityWithConstant.checkCollapseAtSortBoundary(relationSymbol, rhs)) {
		case NONE:
			return new BitvectorInequalityWithConstant(relationSymbol, lhs, rhs);
		case TRUE:
			return PolynomialRelation.constructTrivialRelation(sort, true);
		case FALSE:
			return PolynomialRelation.constructTrivialRelation(sort, false);
		case EQUALITY:
			return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.EQ, lhs,
					AffineTerm.constructConstant(sort, rhs.getValue()));
		case DISTINCT:
			return PolynomialRelation.of(TransformInequality.NO_TRANFORMATION, RelationSymbol.DISTINCT, lhs,
					AffineTerm.constructConstant(sort, rhs.getValue()));
		default:
			throw new AssertionError("unknown value");
		}
	}


	private static AbstractGeneralizedAffineTerm<?> transformToPolynomialTerm(final Script script, final Term term) {
		return (AbstractGeneralizedAffineTerm<?>) PolynomialTermTransformer.convert(script, term);
	}

	private static BitvectorConstant toBitvectorConstant(final AbstractGeneralizedAffineTerm<?> constantTerm) {
		assert constantTerm.isConstant();
		return BitvectorUtils.constructBitvectorConstant(constantTerm.getConstant().numerator(),
				constantTerm.getSort());
	}

	AbstractGeneralizedAffineTerm<?> getLhs();

	AbstractGeneralizedAffineTerm<?> getRhs();

	@Override
	default Sort getSort() {
		return getLhs().getSort();
	}

	@Override
	default AbstractGeneralizedAffineTerm<?> getPolynomialTerm() {
		// There is no single polynomial term for a two-sided relation - see getLhs()/getRhs() instead. Callers of
		// IPolynomialRelation.of never receive this type, because the shared factories return null for bitvector
		// inequalities. PolyPoNe checks for this type before it calls this method.
		throw new UnsupportedOperationException(
				"BitvectorInequalityRelation has no single polynomial term - see getLhs()/getRhs() instead");
	}

	@Override
	default MultiCaseSolvedBinaryRelation solveForSubject(final ManagedScript mgdScript, final Term subject,
			final MultiCaseSolvedBinaryRelation.Xnf xnf, final Set<TermVariable> bannedForDivCapture,
			final boolean allowDivModBasedSolution) {
		// moving terms across the relation is unsound under wraparound
		throw new UnsupportedOperationException("solving for a subject is not supported for bitvector inequalities");
	}

	@Override
	default boolean isAffine() {
		return getLhs().isAffine() && getRhs().isAffine();
	}

	@Override
	default boolean isVariable(final Term var) {
		return getLhs().isVariable(var) || getRhs().isVariable(var);
	}

	/**
	 * Returns the negation of this relation in the canonical form of the implementation. The shape (which sides are
	 * constants) does not change, so the result has the same implementation class.
	 */
	@Override
	IBitvectorInequalityRelation negate();

	/**
	 * Not supported: multiplying both sides is not equivalent under bitvector wraparound. Example, signed 8 bit:
	 * {@code 0 <s -128} is false, but {@code -(-128) <s -0}, i.e. {@code -128 <s 0}, is true. See
	 * {@link #constructAlternativeRepresentation()} for the sound transformation.
	 */
	@Override
	default IPolynomialRelation mul(final Script script, final Rational r) {
		throw new UnsupportedOperationException(
				"mul is unsound for bitvector inequalities, use constructAlternativeRepresentation");
	}

	/**
	 * Returns the alternative representation of this relation: {@code lhs op rhs} becomes
	 * {@code (-rhs-1) op (-lhs-1)}, same symbol, sides swapped. The map {@code v -> -v-1} (the bitwise complement,
	 * see {@link AbstractGeneralizedAffineTerm#complement()}) reverses the order of all values, signed and unsigned,
	 * without an edge case, so the result is logically equivalent. Plain negation {@code v -> -v} is not: it fails
	 * at 0 (unsigned) and at the most negative value (signed). The shape does not change: the complement of a
	 * constant is a constant, the complement of a non-constant is a non-constant. Hence the result has the same
	 * implementation class and is in its canonical form.
	 */
	IBitvectorInequalityRelation constructAlternativeRepresentation();

	/**
	 * This type is specifically for inequalities (bvult/bvule/bvslt/bvsle after canonicalization) - equality
	 * already stays on {@link PolynomialRelation}, since equality IS safe to reduce to "one term vs zero"
	 * even for bitvectors. So there is never a simple equality to report here.
	 */
	@Override
	default SolvedBinaryRelation isSimpleEquality(final Script script) {
		return null;
	}

	@Override
	default IBitvectorInequalityRelation tryToConvertToEquivalentNonStrictRelation() {
		// The Int version (PolynomialRelation) adds an offset that RelationSymbol refuses to compute for bitvectors,
		// and a strict bound at the sort minimum or maximum has no non-strict form.
		throw new UnsupportedOperationException("not supported for bitvector inequalities");
	}

}
