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

import java.util.Arrays;
import java.util.Collection;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Critical constraint (context) of a subformula as a {@link PolyPoNe}, i.e., a conjunction of facts that is assumed to
 * hold. Unlike a critical constraint that is a {@link Term}, the facts are converted to {@link IPolynomialRelation}s
 * only once. The context of a child is a copy of the parent's context to which the siblings are added (see
 * {@link #constructChildContextForConDis}). A context must not be modified after it was used to construct a child
 * context, passed to a {@link PolyPoNeWithContext}, or after its term was computed (see {@link #toTerm()}).
 * <p>
 * Facts are stored like the parameters of a conjunction, hence they are fused, e.g., {@code x >= 0} and
 * {@code x != 0} become {@code x >= 1}. This matters: the fused fact may imply parameters that none of the original
 * facts implies. Because a child context is a copy, fusion does not modify the parent's context. A fused relation has
 * the same variables as its partners, hence fusion does not interfere with
 * {@link #constructChildContextForQuantifiedFormula}.
 * <p>
 * Unlike the parameters of a {@link PolyPoNe}, facts are normalized before they are added: a conjunction is split into
 * its conjuncts and a negated disjunction into its negated disjuncts (recursively). E.g., if a sibling of a disjunction
 * is the (not flattened) disjunction {@code (or (= x 1) (= y 2))}, we add the facts {@code (not (= x 1))} and
 * {@code (not (= y 2))}.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public final class PolyPoNeContext extends PolyPoNe {

	/**
	 * The conjunction of the facts, computed on demand (see {@link #toTerm()}). Afterwards, no facts must be added.
	 */
	private Term mTerm;

	private PolyPoNeContext(final Script script) {
		super(script);
	}

	private PolyPoNeContext(final PolyPoNeContext other) {
		super(other);
	}

	/**
	 * Copy of {@code other} without the facts that contain some variable of {@code vars}.
	 */
	private PolyPoNeContext(final PolyPoNeContext other, final Set<TermVariable> vars) {
		super(other, x -> !containsSomeVar(x, vars), x -> !containsSomeVar(x, vars));
	}

	/**
	 * @return the context whose facts are the conjuncts of {@code criticalConstraint}
	 */
	public static PolyPoNeContext of(final Script script, final Term criticalConstraint) {
		final PolyPoNeContext result = new PolyPoNeContext(script);
		result.add(criticalConstraint, false);
		return result;
	}

	/**
	 * Construct the context of the parameter at position {@code selectedParam} of a conjunction or disjunction
	 * ({@code connective}) whose parameters are {@code allParams}. This is the conjunction of this context and the
	 * siblings (for a conjunction) resp. the negated siblings (for a disjunction).
	 */
	public PolyPoNeContext constructChildContextForConDis(final String connective, final List<Term> allParams,
			final int selectedParam) {
		final boolean negate;
		if (connective.equals("and")) {
			negate = false;
		} else if (connective.equals("or")) {
			negate = true;
		} else {
			throw new AssertionError("Supported: conjunction and disjunction. Got: " + connective);
		}
		if (isInconsistent()) {
			// Contexts are not modified, hence we can share.
			return this;
		}
		final PolyPoNeContext result = new PolyPoNeContext(this);
		for (int i = 0; i < allParams.size(); i++) {
			if (i == selectedParam) {
				continue;
			}
			result.add(allParams.get(i), negate);
			if (result.isInconsistent()) {
				break;
			}
		}
		return result;
	}

	/**
	 * Construct the context of the subformula of a quantified formula that quantifies {@code quantifiedVars}. The
	 * critical constraint of the subformula is ∃quantifiedVars. c, where c is this context. We overapproximate it by
	 * the facts of c that do not contain any of the quantified variables. This also ensures that facts about a free
	 * variable are not used for a quantified variable of the same name.
	 */
	public PolyPoNeContext constructChildContextForQuantifiedFormula(final Collection<TermVariable> quantifiedVars) {
		if (isInconsistent()) {
			// ∃x. false is false. Contexts are not modified, hence we can share.
			return this;
		}
		final Set<TermVariable> vars = new HashSet<>(quantifiedVars);
		final boolean someFactContainsVar = getStoredPolyRels().stream().anyMatch(x -> containsSomeVar(x, vars))
				|| getStoredPositive().stream().anyMatch(x -> containsSomeVar(x, vars))
				|| getStoredNegative().stream().anyMatch(x -> containsSomeVar(x, vars));
		if (!someFactContainsVar) {
			// Contexts are not modified, hence we can share.
			return this;
		}
		return new PolyPoNeContext(this, vars);
	}

	/**
	 * @return the facts that are {@link IPolynomialRelation}s
	 */
	public List<IPolynomialRelation> getPolynomialRelations() {
		return getStoredPolyRels();
	}

	/**
	 * @return the free variables of the facts. They include the free variables of {@link #toTerm()}.
	 */
	public Set<TermVariable> getFreeVars() {
		final Set<TermVariable> result = new HashSet<>();
		for (final IPolynomialRelation polyRel : getStoredPolyRels()) {
			for (final AbstractGeneralizedAffineTerm<?> polynomial : getPolynomials(polyRel)) {
				addFreeVars(polynomial, result);
			}
		}
		for (final Term term : getStoredPositive()) {
			result.addAll(Arrays.asList(term.getFreeVars()));
		}
		for (final Term term : getStoredNegative()) {
			result.addAll(Arrays.asList(term.getFreeVars()));
		}
		return result;
	}

	/**
	 * @return the conjunction of the facts. The term is computed only once, hence no facts must be added afterwards.
	 */
	public Term toTerm() {
		if (mTerm == null) {
			mTerm = and();
		}
		return mTerm;
	}

	/**
	 * Normalizes the fact before adding it, see class documentation.
	 */
	@Override
	protected boolean addParam(final Term param, final boolean negate) {
		if (mTerm != null) {
			throw new IllegalStateException("Context must not be modified after its term was computed");
		}
		final Term unzipped = SmtUtils.unzipNot(param);
		// The fact that we add is `core` if `positive` is true and `(not core)` otherwise.
		final Term core;
		final boolean positive;
		if (unzipped == null) {
			core = param;
			positive = !negate;
		} else {
			core = unzipped;
			positive = negate;
		}
		if (SmtUtils.isTrueLiteral(core)) {
			return !positive;
		}
		if (SmtUtils.isFalseLiteral(core)) {
			return positive;
		}
		if (SmtUtils.isFunctionApplication(core, positive ? "and" : "or")) {
			for (final Term junct : ((ApplicationTerm) core).getParameters()) {
				if (addParam(junct, !positive)) {
					return true;
				}
			}
			return false;
		}
		return super.addParam(param, negate);
	}

	private static boolean containsSomeVar(final Term term, final Set<TermVariable> vars) {
		return Arrays.stream(term.getFreeVars()).anyMatch(vars::contains);
	}

	private static boolean containsSomeVar(final IPolynomialRelation polyRel, final Set<TermVariable> vars) {
		return getPolynomials(polyRel).stream().anyMatch(x -> containsSomeVar(x, vars));
	}

	/**
	 * @return the polynomials that contain the variables of the relation
	 */
	private static List<AbstractGeneralizedAffineTerm<?>> getPolynomials(final IPolynomialRelation polyRel) {
		return switch (polyRel) {
		case final PolynomialRelation rel -> List.of(rel.getPolynomialTerm());
		case final BitvectorInequalityWithConstant rel -> List.of(rel.getLhs());
		case final BitvectorInequalityWithoutConstant rel -> List.of(rel.getLhs(), rel.getRhs());
		default -> throw new IllegalArgumentException("Unexpected value: " + polyRel);
		};
	}

	private static <AVAR> void addFreeVars(final AbstractGeneralizedAffineTerm<AVAR> polynomial,
			final Set<TermVariable> result) {
		for (final AVAR abstractVar : polynomial.getAbstractVariable2Coefficient().keySet()) {
			for (final Term freeVar : polynomial.getFreeVars(abstractVar)) {
				result.add((TermVariable) freeVar);
			}
		}
	}

	private static <AVAR> boolean containsSomeVar(final AbstractGeneralizedAffineTerm<AVAR> polynomial,
			final Set<TermVariable> vars) {
		for (final AVAR abstractVar : polynomial.getAbstractVariable2Coefficient().keySet()) {
			if (polynomial.getFreeVars(abstractVar).stream().anyMatch(vars::contains)) {
				return true;
			}
		}
		return false;
	}
}
