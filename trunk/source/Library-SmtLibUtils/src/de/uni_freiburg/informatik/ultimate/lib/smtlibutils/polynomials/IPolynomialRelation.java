/*
 * Copyright (C) 2019 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2019 University of Freiburg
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

import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ITermProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.IBinaryRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.SolvedBinaryRelation;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Represents a term of the form &psi; &#9657; &phi;, where &psi; and &phi; are polynomial terms and &#9657; is a binary
 * relation symbol, either one of {@code = != <= < >= >} or one of the eight bitvector inequality symbols.
 * <p>
 * There are two implementations of this interface:
 * <ul>
 * <li>{@link PolynomialRelation} - the original representation. Reduces the relation to a single polynomial term
 * compared against zero (&psi; &#9657; 0, where &psi; = lhs - rhs). Sound for Int/Real inequalities and for equalities
 * of any sort, including bitvectors.
 * <li>{@link IBitvectorInequalityRelation} - keeps the left-hand side and right-hand side as two separate polynomial
 * terms, never combined via subtraction. Needed for bitvector inequalities, where reducing to a single term compared
 * against zero is unsound under two's-complement wraparound.
 * </ul>
 * </p>
 *
 * @author Leonard Fichtner
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public interface IPolynomialRelation extends IBinaryRelation, ITermProvider {

	enum TransformInequality {
		NO_TRANFORMATION, STRICT2NONSTRICT, NONSTRICT2STRICT
	}

	enum TrivialityStatus {
		EQUIVALENT_TO_TRUE, EQUIVALENT_TO_FALSE, NONTRIVIAL
	}

	// --- static factories ---
	// The factories build a PolynomialRelation. They return null for bitvector inequalities on purpose: subtracting
	// both sides is unsound under wraparound. PolyPoNe builds a BitvectorInequalityRelation itself, see
	// BitvectorInequalityRelation.of.

	static IPolynomialRelation of(final AbstractGeneralizedAffineTerm<?> agat, final RelationSymbol relationSymbol) {
		return PolynomialRelation.of(agat, relationSymbol);
	}

	static IPolynomialRelation of(final Script script, final Term term) {
		return PolynomialRelation.of(script, term);
	}

	static IPolynomialRelation of(final Script script, final Term term, final TransformInequality transformInequality) {
		return PolynomialRelation.of(script, term, transformInequality);
	}

	static IPolynomialRelation of(final Script script, final RelationSymbol relationSymbol, final Term lhs,
			final Term rhs) {
		return PolynomialRelation.of(script, relationSymbol, lhs, rhs);
	}

	static IPolynomialRelation of(final TransformInequality transformInequality, final RelationSymbol relationSymbol,
			final AbstractGeneralizedAffineTerm<?> polyLhs, final AbstractGeneralizedAffineTerm<?> polyRhs) {
		switch (relationSymbol) {
		case BVSGE:
		case BVSGT:
		case BVSLE:
		case BVSLT:
		case BVUGE:
		case BVUGT:
		case BVULE:
		case BVULT:
			return IBitvectorInequalityRelation.of(relationSymbol, polyLhs, polyRhs);
		case DISTINCT:
		case EQ:
		case GEQ:
		case GREATER:
		case LEQ:
		case LESS:
			return PolynomialRelation.of(transformInequality, relationSymbol, polyLhs, polyRhs);
		default:
			throw new AssertionError("Unsupported relation symbol: " + relationSymbol);
		}
	}

	// --- instance methods ---

	RelationSymbol getRelationSymbol();

	/**
	 * @return the sort of the terms that are related, e.g., Int, Real, or a bitvector sort (not Bool).
	 */
	Sort getSort();

	/**
	 * @return the single polynomial term &psi; such that &psi; &#9657; 0 is equivalent to this relation. Only
	 *         {@link PolynomialRelation} has such a term, {@link IBitvectorInequalityRelation} throws an
	 *         {@link UnsupportedOperationException}. Kept on this interface because
	 *         {@link ExplicitLhsPolynomialRelation} and {@link PolyPoNeWithContext} call it on values typed as
	 *         {@link IPolynomialRelation}.
	 */
	AbstractGeneralizedAffineTerm<?> getPolynomialTerm();

	@Override
	Term toTerm(Script script);

	@Override
	SolvedBinaryRelation solveForSubject(Script script, Term subject);

	/**
	 * Not supported by {@link IBitvectorInequalityRelation}: solving for a subject means moving terms across the
	 * relation, which is unsound for bitvectors under wraparound.
	 */
	MultiCaseSolvedBinaryRelation solveForSubject(ManagedScript mgdScript, Term subject,
			MultiCaseSolvedBinaryRelation.Xnf xnf, Set<TermVariable> bannedForDivCapture,
			boolean allowDivModBasedSolution);

	boolean isAffine();

	boolean isVariable(Term var);

	IPolynomialRelation negate();

	/**
	 * Not supported by {@link IBitvectorInequalityRelation}: multiplying both sides of a bitvector inequality is not
	 * equivalent under wraparound, see {@link IBitvectorInequalityRelation#constructAlternativeRepresentation()}.
	 */
	IPolynomialRelation mul(Script script, Rational r);

	/**
	 * Returns an equivalent relation that is written differently, e.g., {@code -x + 5 >= 0} for {@code x - 5 <= 0}.
	 * Every implementation narrows the return type to its own class. Used to compare relations that are written
	 * differently, see {@link PolynomialRelationUtils#compare}.
	 */
	IPolynomialRelation constructAlternativeRepresentation();

	SolvedBinaryRelation isSimpleEquality(Script script);

	IPolynomialRelation tryToConvertToEquivalentNonStrictRelation();

}