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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.lockset.publication;

import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.IcfgUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.lockset.MustLocksetAnalysis;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.RelationalPredicateUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.ThreadActivityPreanalysis;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.ConcurrentSymbolicTools;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Computes which values the protected global variables may have when a thread acquires a mutex. To do so, we consider
 * the values of these variables when threads release the mutex and when the only running thread forks another thread.
 */
public final class MutexPublication {

	private record Publication(Set<IProgramVar> protectedGlobals, Set<IcfgEdge> publicationEdges) {
	}

	private final IUltimateServiceProvider mServices;
	private final MustLocksetAnalysis mLocksetInfo;
	private final ConcurrentSymbolicTools mTools;
	private final Map<IProgramVar, Publication> mPublications = new LinkedHashMap<>();
	private final Map<IProgramVar, IPredicate> mPublishedStates = new LinkedHashMap<>();

	public MutexPublication(final IUltimateServiceProvider services, final IIcfg<IcfgLocation> icfg,
			final MustLocksetAnalysis locksetInfo, final ThreadActivityPreanalysis activity,
			final ConcurrentSymbolicTools tools) {
		mServices = services;
		mLocksetInfo = locksetInfo;
		mTools = tools;
		if (locksetInfo.getLockVars().isEmpty()) {
			return;
		}
		final List<IcfgEdge> edges =
				IcfgUtils.getAllLocations(icfg).flatMap(location -> location.getOutgoingEdges().stream()).toList();
		final Set<IProgramVar> globals = new LinkedHashSet<>(icfg.getCfgSmtToolkit().getSymbolTable().getGlobals());
		globals.removeAll(locksetInfo.getLockVars());
		for (final IProgramVar lock : locksetInfo.getLockVars()) {
			final Set<IProgramVar> protectedGlobals = findProtectedGlobals(lock, globals, edges, activity);
			final Set<IcfgEdge> publicationEdges = findPublicationEdges(lock, edges, activity);
			if (!protectedGlobals.isEmpty() && !publicationEdges.isEmpty()) {
				mPublications.put(lock, new Publication(protectedGlobals, publicationEdges));
			}
		}
	}

	private Set<IProgramVar> findProtectedGlobals(final IProgramVar lock, final Set<IProgramVar> globals,
			final List<IcfgEdge> edges, final ThreadActivityPreanalysis activity) {
		final Set<IProgramVar> protectedGlobals = new LinkedHashSet<>(globals);
		for (final IcfgEdge edge : edges) {
			final IcfgLocation source = edge.getSource();
			if (activity.mayHaveOtherActiveThreadsAt(source) && !mLocksetInfo.mustLocksetAt(source).contains(lock)) {
				protectedGlobals.removeAll(InterferenceUtils.getChangedGlobals(edge.getTransformula(),
						InterferenceUtils.getAdditionalChangedGlobals(edge)));
			}
		}
		return protectedGlobals;
	}

	private Set<IcfgEdge> findPublicationEdges(final IProgramVar lock, final List<IcfgEdge> edges,
			final ThreadActivityPreanalysis activity) {
		final Set<IcfgEdge> publicationEdges = new LinkedHashSet<>();
		for (final IcfgEdge edge : edges) {
			final boolean startsThread = !activity.mayHaveOtherActiveThreadsAt(edge.getSource())
					&& edge instanceof IIcfgForkTransitionThreadCurrent<?>;
			final boolean heldBefore = mLocksetInfo.mustLocksetAt(edge.getSource()).contains(lock);
			final boolean heldAfter = mLocksetInfo.mustLocksetAt(edge.getTarget()).contains(lock);
			// Suppose x is initialized to 0 before the fork and every thread sets x to 1 before releasing the mutex.
			// If we only considered mutex releases, we would miss that the first thread to acquire the mutex
			// may see x == 0.
			if (startsThread || heldBefore && !heldAfter) {
				publicationEdges.add(edge);
			}
		}
		return publicationEdges;
	}

	public Set<IcfgLocation> getPublicationSources(final String threadProcedureName) {
		return mPublications.values().stream().flatMap(publication -> publication.publicationEdges().stream())
				.map(IcfgEdge::getSource).filter(source -> source.getProcedure().equals(threadProcedureName))
				.collect(Collectors.toSet());
	}

	/**
	 * For each mutex, we join the states after the corresponding forks and releases. We keep only information about the
	 * global variables protected by that mutex.
	 */
	public boolean collectPublishedStates(final Map<IcfgLocation, IPredicate> invariants, final IDomain domain) {
		for (final var entry : mPublications.entrySet()) {
			IPredicate publishedState = mTools.bottom();
			for (final IcfgEdge edge : entry.getValue().publicationEdges()) {
				final IPredicate sourceInvariant = invariants.get(edge.getSource());
				final IPredicate postState =
						sourceInvariant == null ? mTools.top() : mTools.postWithoutInterference(sourceInvariant, edge);
				publishedState = domain.join(publishedState,
						projectToProtectedGlobals(postState, entry.getValue().protectedGlobals()));
			}
			if (!SmtUtils.isTrueLiteral(publishedState.getFormula())) {
				mPublishedStates.put(entry.getKey(), publishedState);
			}
		}
		return !mPublishedStates.isEmpty();
	}

	public IPredicate refineAtAcquire(final IPredicate state, final IIcfgTransition<IcfgLocation> transition) {
		IPredicate result = state;
		for (final var entry : mPublishedStates.entrySet()) {
			final IProgramVar lock = entry.getKey();
			if (mLocksetInfo.mustLocksetAt(transition.getTarget()).contains(lock)
					&& !mLocksetInfo.mustLocksetAt(transition.getSource()).contains(lock)) {
				result = mTools.and(result, entry.getValue());
			}
		}
		return result;
	}

	private IPredicate projectToProtectedGlobals(final IPredicate state, final Set<IProgramVar> protectedGlobals) {
		final Set<TermVariable> protectedTerms =
				protectedGlobals.stream().map(IProgramVar::getTermVariable).collect(Collectors.toSet());
		final Set<TermVariable> variablesToRemove = Arrays.stream(state.getFormula().getFreeVars())
				.filter(variable -> !protectedTerms.contains(variable)).collect(Collectors.toSet());
		final Term projectedFormula = RelationalPredicateUtils.existentiallyProject(state.getFormula(),
				variablesToRemove, mServices, mTools.getManagedScript());
		return mTools.getFactory().newPredicate(projectedFormula);
	}
}
