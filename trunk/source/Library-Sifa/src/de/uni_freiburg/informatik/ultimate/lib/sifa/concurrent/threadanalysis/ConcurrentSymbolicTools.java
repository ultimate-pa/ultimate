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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis;

import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgCallTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgJoinTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgReturnTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.SymbolicTools;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostLocationStateUpdater;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostVariableManager;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.IInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.lockset.MustLocksetAnalysis;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.lockset.publication.MutexPublication;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.PrimedDefaultIcfgSymbolTable;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.InitialStateFactory;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.ThreadModularSifaSettings;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.ThreadActivityPreanalysis;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.ThreadForkGraph;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.statistics.SifaStats;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;

/**
 * Extends {@link SymbolicTools} to account for interferences from other threads. We compute the interference closure at
 * the initial location of each thread, after forks and joins, and after transitions that access global variables.
 */
public class ConcurrentSymbolicTools extends SymbolicTools {

	private final ILogger mLogger;
	private final SifaStats mStats;
	private final ThreadModularSifaSettings mSettings;
	private final InitialStateFactory mInitialStateFactory;
	private final JoinHandler mJoinHandler;
	private final GhostVariableManager mGhostVariables;
	private final MustLocksetAnalysis mLocksetInfo;
	private final MutexPublication mMutexPublication;
	private final ThreadActivityPreanalysis mThreadActivityPreanalysis;
	private final GhostLocationStateUpdater mLocationStateUpdater;
	private ThreadAnalysisContext mThreadContext;

	public ConcurrentSymbolicTools(final IUltimateServiceProvider services, final SifaStats stats,
			final IIcfg<IcfgLocation> icfg, final SimplificationTechnique simplification,
			final PrimedDefaultIcfgSymbolTable symbolTable, final ThreadModularSifaSettings settings,
			final GhostVariableManager ghostVariables, final ThreadActivityPreanalysis activityPreanalysis,
			final MustLocksetAnalysis locksetInfo, final ThreadForkGraph forkGraph) {
		super(services, stats, icfg, simplification, symbolTable);
		mLogger = services.getLoggingService().getLogger(ConcurrentSymbolicTools.class);
		mStats = stats;
		mSettings = settings;
		mGhostVariables = ghostVariables;
		mThreadActivityPreanalysis = activityPreanalysis;
		mLocksetInfo = locksetInfo;
		mLocationStateUpdater =
				new GhostLocationStateUpdater(services, getManagedScript(), getFactory(), ghostVariables);
		mInitialStateFactory =
				new InitialStateFactory(this, services, forkGraph, ghostVariables, mLocationStateUpdater);
		mJoinHandler =
				new JoinHandler(this, services, icfg, ghostVariables, mLocationStateUpdater, activityPreanalysis);
		mMutexPublication = new MutexPublication(services, icfg,
				settings.useMutexPublication() ? locksetInfo : MustLocksetAnalysis.disabled(), activityPreanalysis,
				this);
	}

	public ThreadModularSifaSettings getSettings() {
		return mSettings;
	}

	public ThreadActivityPreanalysis getThreadActivityPreanalysis() {
		return mThreadActivityPreanalysis;
	}

	public void configureForThread(final String threadProcedureName, final IInterferenceSet interference,
			final Map<IcfgLocation, IPredicate> locationInvariants, final IDomain domain) {
		mThreadContext = new ThreadAnalysisContext(threadProcedureName, interference, domain, locationInvariants,
				mThreadActivityPreanalysis);
	}

	public void clearThreadContext() {
		mThreadContext = null;
	}

	@Override
	public IPredicate post(final IPredicate input, final IIcfgTransition<IcfgLocation> transition) {
		final IPredicate spResult = super.post(input, transition);
		final IPredicate joinProjected = mJoinHandler.projectJoinAssignedVars(spResult, transition);
		final IPredicate acquired = mMutexPublication.refineAtAcquire(joinProjected, transition);
		return updateLocationsAndApplyInterferences(acquired, transition);
	}

	public IPredicate postWithoutInterference(final IPredicate input, final IIcfgTransition<IcfgLocation> transition) {
		return super.post(input, transition);
	}

	public boolean collectPublishedStates(final Map<IcfgLocation, IPredicate> invariants, final IDomain domain) {
		return mMutexPublication.collectPublishedStates(invariants, domain);
	}

	public Set<IcfgLocation> getPublicationSources(final String threadProcedureName) {
		return mMutexPublication.getPublicationSources(threadProcedureName);
	}

	@Override
	public IPredicate postCall(final IPredicate input, final IIcfgCallTransition<IcfgLocation> transition) {
		mLogger.error("Thread-modular SIFA encountered a procedure call at %s. Procedure calls are not supported; "
				+ "enable procedure inlining in the ICFG builder settings.", transition.getSource());
		throw new UnsupportedOperationException("Thread-modular SIFA does not support procedure calls (found at "
				+ transition.getSource() + "). Enable procedure inlining or restrict to fork/join concurrency.");
	}

	@Override
	public IPredicate postReturn(final IPredicate inputBeforeCall, final IPredicate inputBeforeReturn,
			final IIcfgReturnTransition<IcfgLocation, IIcfgCallTransition<IcfgLocation>> returnTransition) {
		mLogger.error("Thread-modular SIFA encountered a return transition at %s. Procedure calls are not supported; "
				+ "enable procedure inlining in the ICFG builder settings.", returnTransition.getSource());
		throw new UnsupportedOperationException("Thread-modular SIFA does not support procedure calls (found return at "
				+ returnTransition.getSource() + "). Enable procedure inlining or restrict to fork/join concurrency.");
	}

	/**
	 * Accounts for other threads taking any number of steps while this thread stays at the given location. This
	 * corresponds to an interference self-loop without adding an edge to the ICFG.
	 */
	public IPredicate applyInterferences(final IPredicate state, final IcfgLocation location) {
		if (interferenceCannotChangeState(state)) {
			return state;
		}
		final Set<String> activeProcedureNames =
				mThreadContext.activeInterferenceThreadsAt(location, mThreadActivityPreanalysis);
		if (activeProcedureNames.isEmpty()) {
			return state;
		}
		final Set<IProgramVar> analyzedThreadLockset =
				mSettings.locksetAwareInterference() ? mLocksetInfo.mustLocksetAt(location) : Set.of();
		return mThreadContext.interference().closeUnderInterference(state, mThreadContext.threadProcedureName(),
				activeProcedureNames, analyzedThreadLockset, mThreadContext.domain(),
				mSettings.innerWideningThreshold(), mStats);
	}

	private boolean interferenceCannotChangeState(final IPredicate state) {
		final IInterferenceSet interference = mThreadContext.interference();
		return interference == null || interference.isEmpty() || SmtUtils.isTrueLiteral(state.getFormula())
				|| SmtUtils.isFalseLiteral(state.getFormula());
	}

	private IPredicate updateLocationsAndApplyInterferences(final IPredicate state,
			final IIcfgTransition<IcfgLocation> transition) {
		IPredicate updated = updateLocation(state, transition);
		if (mLocationStateUpdater.isEnabled() && transition instanceof final IIcfgForkTransitionThreadCurrent<?> fork) {
			updated = mLocationStateUpdater.updateLocation(updated, fork.getNameOfForkedProcedure(),
					mGhostVariables.getInitialLocation(fork.getNameOfForkedProcedure()));
		}
		updated =
				mJoinHandler.refineWithJoinedThreadExitState(updated, transition, mThreadContext.locationInvariants());
		if (isThreadLocalTransition(transition)) {
			return updated;
		}
		return applyInterferences(updated, transition.getTarget());
	}

	private static boolean isThreadLocalTransition(final IIcfgTransition<IcfgLocation> transition) {
		if (transition instanceof IIcfgForkTransitionThreadCurrent<?>
				|| transition instanceof IIcfgJoinTransitionThreadCurrent<?>) {
			return false;
		}
		final var tf = transition.getTransformula();
		if (tf == null) {
			return true;
		}
		return tf.getInVars().keySet().stream().noneMatch(v -> v.isGlobal())
				&& tf.getOutVars().keySet().stream().noneMatch(v -> v.isGlobal());
	}

	private IPredicate updateLocation(final IPredicate postState, final IIcfgTransition<IcfgLocation> transition) {
		return mLocationStateUpdater.updateLocation(postState, mThreadContext.threadProcedureName(),
				transition.getTarget());
	}

	public IPredicate getInitialState() {
		return mInitialStateFactory.getInitialState(mThreadContext.threadProcedureName(),
				mThreadContext.locationInvariants(), mThreadContext.domain());
	}

}
