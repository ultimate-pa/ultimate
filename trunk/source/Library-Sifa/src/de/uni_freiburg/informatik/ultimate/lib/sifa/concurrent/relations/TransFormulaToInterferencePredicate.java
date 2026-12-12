/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Library-Sifa plug-in.
 *
 * The ULTIMATE Library-Sifa plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Library-Sifa plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Library-Sifa plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Library-Sifa plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Library-Sifa plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Objects;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.BasicPredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostVariableManager;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.Substitution;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Translates the transformula of an edge into a relation on the global variables. Unprimed variables describe the state
 * before the step and primed variables the state afterwards. We project out local and auxiliary variables and use the
 * source and target locations to determine the values of the thread's location ghost variable before and after the
 * step.
 */
public class TransFormulaToInterferencePredicate {

	private final IUltimateServiceProvider mServices;
	private final ManagedScript mManagedScript;
	private final BasicPredicateFactory mPredicateFactory;
	private final PrimedDefaultIcfgSymbolTable mSymbolTable;
	private final GhostVariableManager mGhostVariables;
	private final Map<IcfgLocation, Integer> mAbstractLocationIds;
	private final Map<String, IcfgLocation> mInitialLocations;

	public TransFormulaToInterferencePredicate(final IUltimateServiceProvider services,
			final ManagedScript managedScript, final BasicPredicateFactory predicateFactory,
			final PrimedDefaultIcfgSymbolTable symbolTable, final GhostVariableManager ghostVariables) {
		this(services, managedScript, predicateFactory, symbolTable, ghostVariables, Map.of(), Map.of());
	}

	public TransFormulaToInterferencePredicate(final IUltimateServiceProvider services,
			final ManagedScript managedScript, final BasicPredicateFactory predicateFactory,
			final PrimedDefaultIcfgSymbolTable symbolTable, final GhostVariableManager ghostVariables,
			final Map<IcfgLocation, Integer> abstractLocationIds, final Map<String, IcfgLocation> initialLocations) {
		mServices = services;
		mManagedScript = managedScript;
		mPredicateFactory = predicateFactory;
		mSymbolTable = symbolTable;
		mGhostVariables = ghostVariables;
		mAbstractLocationIds = Map.copyOf(Objects.requireNonNull(abstractLocationIds));
		mInitialLocations = Map.copyOf(Objects.requireNonNull(initialLocations));
	}

	public IPredicate translateForInterference(final TransFormula tf, final String interferingProcedureName,
			final IcfgLocation sourceLocation, final IcfgLocation targetLocation) {
		return translateForInterference(tf, interferingProcedureName, sourceLocation, targetLocation, Set.of());
	}

	public IPredicate translateForInterference(final TransFormula tf, final String interferingProcedureName,
			final IcfgLocation sourceLocation, final IcfgLocation targetLocation,
			final Set<IProgramVar> additionallyModifiedGlobals) {
		return translateForInterferenceInternal(tf, interferingProcedureName, sourceLocation, targetLocation, null,
				null, additionallyModifiedGlobals);
	}

	public IPredicate translateForInterferenceWithFork(final TransFormula tf, final String interferingProcedureName,
			final IcfgLocation sourceLocation, final IcfgLocation targetLocation, final String forkedProcedureName,
			final IcfgLocation forkedInitialLocation) {
		return translateForInterferenceWithFork(tf, interferingProcedureName, sourceLocation, targetLocation,
				forkedProcedureName, forkedInitialLocation, Set.of());
	}

	public IPredicate translateForInterferenceWithFork(final TransFormula tf, final String interferingProcedureName,
			final IcfgLocation sourceLocation, final IcfgLocation targetLocation, final String forkedProcedureName,
			final IcfgLocation forkedInitialLocation, final Set<IProgramVar> additionallyModifiedGlobals) {
		return translateForInterferenceInternal(tf, interferingProcedureName, sourceLocation, targetLocation,
				forkedProcedureName, forkedInitialLocation, additionallyModifiedGlobals);
	}

	private IPredicate translateForInterferenceInternal(final TransFormula tf, final String interferingProcedureName,
			final IcfgLocation sourceLocation, final IcfgLocation targetLocation, final String forkedProcedureName,
			final IcfgLocation forkedInitialLocation, final Set<IProgramVar> additionallyModifiedGlobals) {
		final Set<IProgramVar> extraModified =
				additionallyModifiedGlobals == null ? Set.of() : Set.copyOf(additionallyModifiedGlobals);
		final List<Term> conjuncts = new ArrayList<>();
		conjuncts.add(translateBase(tf));
		conjuncts.add(createIdentityConstraintsForUnchangedGlobals(tf, interferingProcedureName, forkedProcedureName,
				extraModified));
		addLocationConstraints(conjuncts, interferingProcedureName, sourceLocation, targetLocation, forkedProcedureName,
				forkedInitialLocation);
		return mPredicateFactory.newPredicate(SmtUtils.and(mManagedScript.getScript(), conjuncts));
	}

	private Term translateBase(final TransFormula tf) {
		final Set<TermVariable> projectedVars = new HashSet<>();
		final Map<Term, Term> substitution = buildSubstitution(tf, projectedVars);

		final Term formula = applySubstitution(tf.getFormula(), substitution);
		addProjectedTransitionVars(tf, formula, projectedVars);
		return projectAwayVariables(formula, projectedVars);
	}

	private void addProjectedTransitionVars(final TransFormula tf, final Term formula,
			final Set<TermVariable> projectedVars) {
		projectedVars.addAll(tf.getAuxVars());
		if (tf instanceof final UnmodifiableTransFormula utf) {
			projectedVars.addAll(utf.getBranchEncoders());
		}
		for (final TermVariable freeVar : formula.getFreeVars()) {
			if (mSymbolTable.getProgramVar(freeVar) == null) {
				projectedVars.add(freeVar);
			}
		}
	}

	private Term createIdentityConstraintsForUnchangedGlobals(final TransFormula tf,
			final String interferingProcedureName, final String forkedProcedureName,
			final Set<IProgramVar> additionallyModifiedGlobals) {
		final var script = mManagedScript.getScript();
		final Set<IProgramVar> modified = InterferenceUtils.getChangedGlobals(tf, additionallyModifiedGlobals);
		final TermVariable interferingLoc = getLocationTermVariableOrNull(interferingProcedureName);
		final TermVariable forkedLoc = getLocationTermVariableOrNull(forkedProcedureName);
		final List<Term> conjuncts = new ArrayList<>();
		// For each unchanged global variable x, we add "x' == x". Without this equality, the interference
		// step could change x arbitrarily.
		for (final IProgramVar pv : mSymbolTable.getAllGlobalBaseVars()) {
			if (shouldKeepIdentityConstraint(pv, modified, interferingLoc, forkedLoc)) {
				final TermVariable primed = mSymbolTable.getPrimedVar(pv);
				if (primed != null) {
					conjuncts.add(SmtUtils.binaryEquality(script, primed, pv.getTermVariable()));
				}
			}
		}
		return SmtUtils.and(script, conjuncts);
	}

	private void addLocationConstraints(final List<Term> conjuncts, final String interferingProcedureName,
			final IcfgLocation sourceLocation, final IcfgLocation targetLocation, final String forkedProcedureName,
			final IcfgLocation forkedInitialLocation) {
		if (mGhostVariables == null) {
			return;
		}
		conjuncts.add(mGhostVariables.createLocationConstraint(interferingProcedureName, sourceLocation));
		conjuncts.add(
				mGhostVariables.createPrimedLocationConstraint(interferingProcedureName, targetLocation, mSymbolTable));
		if (forkedProcedureName != null && forkedInitialLocation != null) {
			conjuncts.add(mGhostVariables.createNotForkedConstraint(forkedProcedureName));
			conjuncts.add(mGhostVariables.createPrimedLocationConstraint(forkedProcedureName, forkedInitialLocation,
					mSymbolTable));
		}
	}

	private static boolean shouldKeepIdentityConstraint(final IProgramVar variable, final Set<IProgramVar> modified,
			final TermVariable interferingLoc, final TermVariable forkedLoc) {
		if (modified.contains(variable)) {
			return false;
		}
		final TermVariable termVariable = variable.getTermVariable();
		return !termVariable.equals(interferingLoc) && !termVariable.equals(forkedLoc);
	}

	private Map<Term, Term> buildSubstitution(final TransFormula tf, final Set<TermVariable> localVars) {
		final Map<Term, Term> substitution = new HashMap<>();
		addInVarSubstitutions(tf, substitution, localVars);
		addOutVarSubstitutions(tf, substitution, localVars);
		return substitution;
	}

	private static void addInVarSubstitutions(final TransFormula tf, final Map<Term, Term> substitution,
			final Set<TermVariable> localVars) {
		for (final Entry<IProgramVar, TermVariable> entry : tf.getInVars().entrySet()) {
			final IProgramVar pv = entry.getKey();
			if (pv.isGlobal()) {
				substitution.put(entry.getValue(), pv.getTermVariable());
			} else {
				localVars.add(entry.getValue());
			}
		}
	}

	private void addOutVarSubstitutions(final TransFormula tf, final Map<Term, Term> substitution,
			final Set<TermVariable> localVars) {
		for (final Entry<IProgramVar, TermVariable> entry : tf.getOutVars().entrySet()) {
			final IProgramVar pv = entry.getKey();
			if (pv.isGlobal()) {
				if (entry.getValue() == tf.getInVars().get(pv)) {
					continue;
				}
				substitution.put(entry.getValue(), mSymbolTable.getPrimedVar(pv));
			} else {
				localVars.add(entry.getValue());
			}
		}
	}

	private Term applySubstitution(final Term formula, final Map<Term, Term> substitution) {
		return Substitution.apply(mManagedScript, substitution, formula);
	}

	private Term projectAwayVariables(final Term formula, final Set<TermVariable> projectedVars) {
		return RelationalPredicateUtils.existentiallyProject(formula, projectedVars, mServices, mManagedScript);
	}

	public IUltimateServiceProvider getServices() {
		return mServices;
	}

	public ManagedScript getManagedScript() {
		return mManagedScript;
	}

	public BasicPredicateFactory getPredicateFactory() {
		return mPredicateFactory;
	}

	public boolean isLocationStutterStep(final IcfgLocation sourceLocation, final IcfgLocation targetLocation) {
		final Integer sourceAbs = mAbstractLocationIds.get(sourceLocation);
		final Integer targetAbs = mAbstractLocationIds.get(targetLocation);
		if (sourceAbs == null || targetAbs == null) {
			return false;
		}
		return sourceAbs.equals(targetAbs);
	}

	public Integer getAbstractLocationIdOrNull(final IcfgLocation location) {
		return mAbstractLocationIds.get(location);
	}

	public IcfgLocation getInitialLocation(final String threadProcedureName) {
		return mInitialLocations.get(threadProcedureName);
	}

	public TermVariable getLocationTermVariableOrNull(final String threadProcedureName) {
		if (mGhostVariables == null || threadProcedureName == null) {
			return null;
		}
		return mGhostVariables.getLocationTermVariable(threadProcedureName);
	}

	public IPredicate projectToSharedState(final IPredicate state) {
		final Set<TermVariable> ghostVarsToProject = mGhostVariables == null ? Set.of()
				: SmtUtils.projectToFreeVars(mGhostVariables.getLocationTermVariables(), state.getFormula());
		return InterferenceUtils.projectToGlobalState(state, ghostVarsToProject, mServices, mManagedScript,
				mPredicateFactory::newPredicate);
	}
}
