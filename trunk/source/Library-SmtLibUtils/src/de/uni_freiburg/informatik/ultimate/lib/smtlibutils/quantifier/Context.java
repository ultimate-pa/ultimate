/*
 * Copyright (C) 2021 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2021 University of Freiburg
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
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier;

import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolyPoNeContext;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.CriticalConstraintUtils.CcTransformation;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.util.datastructures.DataStructureUtils;

/**
 * While considering a subformula φ of a formula. The <i>context</i> provides some information about siblings and
 * ancestors of φ. The <i>critical constraint</i> is explained in "Small Formulas for Large Programms: On-Line
 * Constraint Simplification in Scalable Static Analysis" by Isil Dillig, Thomas Dillig and Alex Aiken.
 * <p>
 * The critical constraint is stored as a {@link PolyPoNeContext}, whose facts are converted to polynomial relations
 * only once. The facts that a child adds to the critical constraint are computed by {@link CriticalConstraintUtils}.
 * The critical constraint as a {@link Term} is computed on demand from the {@link PolyPoNeContext}.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public class Context {
	private static final CcTransformation OPTION_CCTRANSFORMATION = CcTransformation.OVERAPPROXIMATE_QUANTIFIERS;

	private final PolyPoNeContext mCriticalConstraint;
	private final CcTransformation mCcTransformation;
	/**
	 * Contains the variables that are bound in {@link QuantifiedFormula}s that are ancestors of this context's
	 * subformula.
	 */
	private final Set<TermVariable> mBoundByAncestors;

	public Context(final Script script) {
		this(PolyPoNeContext.of(script, script.term("true")), Collections.emptySet(), OPTION_CCTRANSFORMATION);
	}

	/**
	 * Context with an initial critical constraint. If the {@link CcTransformation} is
	 * {@link CcTransformation#OVERAPPROXIMATE_QUANTIFIERS}, we replace the quantified formulas of the critical
	 * constraint by true.
	 */
	public Context(final Script script, final Term criticalConstraint, final Set<TermVariable> boundByAncestors) {
		this(PolyPoNeContext.of(script, CriticalConstraintUtils.transformInitialCriticalConstraint(script,
				Objects.requireNonNull(criticalConstraint), OPTION_CCTRANSFORMATION)), boundByAncestors,
				OPTION_CCTRANSFORMATION);
	}

	/**
	 * Context whose critical constraint was already transformed according to the {@link CcTransformation}.
	 */
	private Context(final PolyPoNeContext criticalConstraint, final Set<TermVariable> boundByAncestors,
			final CcTransformation ccTransformation) {
		mCcTransformation = ccTransformation;
		Objects.requireNonNull(criticalConstraint);
		Objects.requireNonNull(boundByAncestors);
		mCriticalConstraint = criticalConstraint;
		mBoundByAncestors = boundByAncestors;
	}

	/**
	 * @return the critical constraint as a {@link Term}, the conjunction of the facts of {@link #getPolyPoNeContext()}
	 */
	public Term getCriticalConstraint() {
		return mCriticalConstraint.toTerm();
	}

	/**
	 * @return the critical constraint as a {@link PolyPoNeContext}, e.g., for the PolyPac simplification
	 */
	public PolyPoNeContext getPolyPoNeContext() {
		return mCriticalConstraint;
	}

	public Set<TermVariable> getBoundByAncestors() {
		return Collections.unmodifiableSet(mBoundByAncestors);
	}

	public Context constructChildContextForQuantifiedFormula(final Script script,
			final Collection<TermVariable> quantifiedVars) {
		final Set<TermVariable> freeVars = mCriticalConstraint.getFreeVars();
		{
			// Throw UnsupportedOperationException if there are different variables with same name.
			final Set<TermVariable> all = new HashSet<>(freeVars);
			all.addAll(quantifiedVars);
			final String nameOfTwoDifferentVars = checkForDifferentVariablesWithSameName(all);
			if (nameOfTwoDifferentVars != null) {
				throw new UnsupportedOperationException(
						"Different variables with same name: " + nameOfTwoDifferentVars);
			}
		}
		final Set<TermVariable> boundByAncestors = new HashSet<>(mBoundByAncestors);
		boundByAncestors.addAll(quantifiedVars);
		if (quantifiedVars.stream().noneMatch(freeVars::contains)) {
			// No quantified variable occurs in the critical constraint, hence it is also the critical constraint of
			// the subformula.
			return new Context(mCriticalConstraint, boundByAncestors, mCcTransformation);
		}
		final Term criticalConstraint = CriticalConstraintUtils.buildCriticalContraintForQuantifiedFormula(script,
				getCriticalConstraint(), quantifiedVars, mCcTransformation);
		return new Context(PolyPoNeContext.of(script, criticalConstraint), boundByAncestors, mCcTransformation);
	}

	public Context constructChildContextForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final FunctionSymbol symb, final List<Term> allParams,
			final int selectedParam) {
		final List<Term> otherParams = DataStructureUtils.copyAllButOne(allParams, selectedParam);
		return constructChildContextForConDis(services, mgdScript, symb.getApplicationString(), otherParams);
	}

	public Context constructChildContextForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final String connective, final List<Term> otherParams) {
		final List<Term> newConjuncts = CriticalConstraintUtils.buildNewConjunctsForConDis(services, mgdScript,
				connective, otherParams, mCcTransformation);
		assert mCcTransformation != CcTransformation.OVERAPPROXIMATE_QUANTIFIERS
				|| newConjuncts.stream().allMatch(QuantifierUtils::isQuantifierFree) : "not overapproximated";
		if (newConjuncts.isEmpty()) {
			return this;
		}
		// The new conjuncts are already transformed, hence we add them as conjuncts.
		final PolyPoNeContext criticalConstraint =
				mCriticalConstraint.constructChildContextForConDis("and", newConjuncts, -1);
		return new Context(criticalConstraint, mBoundByAncestors, mCcTransformation);
	}

	/**
	 * @return Context with the same critical constraint but with the given variables as variables that are bound by
	 *         ancestors.
	 */
	public Context constructContextWithBoundByAncestors(final Set<TermVariable> boundByAncestors) {
		return new Context(mCriticalConstraint, boundByAncestors, mCcTransformation);
	}

	/**
	 * Return null if all variables have different names. Otherwise, return a name that occurs in several TermVariables.
	 */
	public String checkForDifferentVariablesWithSameName(final Collection<TermVariable> termVariables) {
		final Map<String, TermVariable> map = new HashMap<>();
		for (final TermVariable tv : termVariables) {
			final TermVariable old = map.put(tv.getName(), tv);
			if (old != null && !old.equals(tv)) {
				return old.getName();
			}
		}
		return null;
	}

}
