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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup;

import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.SymbolicTools;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostLocationStateUpdater;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostVariableManager;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.ThreadForkGraph;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;

/**
 * Computes the possible initial states of each thread. For a forked thread, we use the invariant at the source location
 * of the fork transition. If the same thread procedure is forked at several locations, we join the resulting states.
 */
public final class InitialStateFactory {

	private final SymbolicTools mTools;
	private final IUltimateServiceProvider mServices;
	private final ThreadForkGraph mForkGraph;
	private final GhostVariableManager mGhostVariables;
	private final GhostLocationStateUpdater mLocationStateUpdater;

	public InitialStateFactory(final SymbolicTools tools, final IUltimateServiceProvider services,
			final ThreadForkGraph forkGraph, final GhostVariableManager ghostVariables,
			final GhostLocationStateUpdater locationStateUpdater) {
		mTools = Objects.requireNonNull(tools);
		mServices = Objects.requireNonNull(services);
		mForkGraph = Objects.requireNonNull(forkGraph);
		mGhostVariables = ghostVariables;
		mLocationStateUpdater = locationStateUpdater;
	}

	public IPredicate getInitialState(final String threadProcedureName,
			final Map<IcfgLocation, IPredicate> locationInvariants, final IDomain domain) {
		if (threadProcedureName.equals(ThreadForkGraph.MAIN_THREAD)) {
			return getMainThreadInitialState();
		}

		final Set<IPredicate> forkStates = collectForkStates(threadProcedureName, locationInvariants);
		if (forkStates.isEmpty()) {
			return mTools.bottom();
		}
		IPredicate result = null;
		for (final IPredicate pred : forkStates) {
			result = result == null ? pred : domain.join(result, pred);
		}
		return result;
	}

	private IPredicate getMainThreadInitialState() {
		if (mGhostVariables == null) {
			return mTools.top();
		}
		return mTools.predicate(mGhostVariables.createInitialLocationState(ThreadForkGraph.MAIN_THREAD));
	}

	/*
	 * Collects the possible initial states of a thread from the fork transitions that can create it.
	 */
	private Set<IPredicate> collectForkStates(final String threadProcedureName,
			final Map<IcfgLocation, IPredicate> locationInvariants) {
		final Set<IPredicate> states = new LinkedHashSet<>();
		for (final IIcfgForkTransitionThreadCurrent<IcfgLocation> fork : mForkGraph
				.getForksForThread(threadProcedureName)) {
			final IPredicate forkState = locationInvariants.get(fork.getSource());
			if (forkState == null) {
				continue;
			}
			states.add(applyForkEffects(forkState, fork));
		}
		return states;
	}

	/*
	 * The state at the target location of the fork transition may already include interference from the new thread. We
	 * use the state at the source location instead and update the ghost variables that store the locations of the
	 * parent and the new thread.
	 */
	private IPredicate applyForkEffects(final IPredicate forkState,
			final IIcfgForkTransitionThreadCurrent<IcfgLocation> fork) {
		final IPredicate sharedForkState = projectToSharedState(forkState);
		if (mGhostVariables == null) {
			return sharedForkState;
		}
		final String forkedProcedureName = fork.getNameOfForkedProcedure();
		final String forkingProcedureName = fork.getSource().getProcedure();
		final IcfgLocation forkedInitialLocation = mGhostVariables.getInitialLocation(forkedProcedureName);

		final IPredicate updated =
				mLocationStateUpdater.updateLocation(sharedForkState, forkingProcedureName, fork.getTarget());
		return mLocationStateUpdater.updateLocation(updated, forkedProcedureName, forkedInitialLocation);
	}

	private IPredicate projectToSharedState(final IPredicate predicate) {
		return InterferenceUtils.projectToGlobalState(predicate, mServices, mTools.getManagedScript(),
				mTools::predicate);
	}
}
