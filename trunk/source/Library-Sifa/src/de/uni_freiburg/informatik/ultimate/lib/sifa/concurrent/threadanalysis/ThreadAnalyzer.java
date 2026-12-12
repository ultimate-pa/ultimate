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

import java.util.Collection;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IProgressAwareTimer;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.DagInterpreter;
import de.uni_freiburg.informatik.ultimate.lib.sifa.IcfgInterpreter;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.cfg.SingleThreadIcfg;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.IInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.ThreadForkGraph;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.fluid.IFluid;
import de.uni_freiburg.informatik.ultimate.lib.sifa.statistics.SifaStats;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.ICallSummarizer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.ILoopSummarizer;

/**
 * Analyzes each thread procedure with a separate {@link IcfgInterpreter}. Since the ICFG and the locations of interest
 * remain fixed, we can reuse the interpreter across iterations.
 */
public final class ThreadAnalyzer {
	private final ILogger mLogger;
	private final IProgressAwareTimer mTimer;
	private final SifaStats mStats;
	private final ConcurrentSymbolicTools mConcurrentTools;
	private final Set<IcfgLocation> mAnalysisLocations;
	private final IDomain mDomain;
	private final IFluid mFluid;
	private final Function<IcfgInterpreter, Function<DagInterpreter, ILoopSummarizer>> mLoopSumFactory;
	private final Function<IcfgInterpreter, Function<DagInterpreter, ICallSummarizer>> mCallSumFactory;
	private final Set<String> mJoinCandidates;
	private final Map<String, SingleThreadIcfg> mThreadIcfgs = new HashMap<>();
	private final Map<String, IcfgInterpreter> mThreadInterpreters = new HashMap<>();
	private final ThreadForkGraph mForkGraph;

	public ThreadAnalyzer(final ILogger logger, final IProgressAwareTimer timer, final SifaStats stats,
			final ConcurrentSymbolicTools concurrentTools, final IIcfg<IcfgLocation> icfg,
			final Collection<IcfgLocation> analysisLocations, final IDomain domain, final IFluid fluid,
			final Function<IcfgInterpreter, Function<DagInterpreter, ILoopSummarizer>> loopSumFactory,
			final Function<IcfgInterpreter, Function<DagInterpreter, ICallSummarizer>> callSumFactory,
			final ThreadForkGraph forkGraph, final Set<String> joinCandidates) {
		mLogger = logger;
		mTimer = timer;
		mStats = stats;
		mConcurrentTools = concurrentTools;
		mAnalysisLocations = Set.copyOf(analysisLocations);
		mDomain = domain;
		mFluid = fluid;
		mLoopSumFactory = loopSumFactory;
		mCallSumFactory = callSumFactory;
		mForkGraph = forkGraph;
		mJoinCandidates = Set.copyOf(joinCandidates);
		for (final String procedure : mForkGraph.getThreadProcedureNames()) {
			mThreadIcfgs.put(procedure, new SingleThreadIcfg(icfg, procedure));
		}
	}

	public Set<IcfgLocation> getJoinCandidateExits() {
		final Set<IcfgLocation> exits = new LinkedHashSet<>();
		for (final String procedure : mJoinCandidates) {
			final IcfgLocation exit = mThreadIcfgs.get(procedure).getProcedureExitNodes().get(procedure);
			if (exit != null) {
				exits.add(exit);
			}
		}
		return Set.copyOf(exits);
	}

	public List<String> getThreadProcedureNames() {
		return mForkGraph.getThreadProcedureNames();
	}

	public Map<IcfgLocation, IPredicate> analyzeThread(final String procedure, final IInterferenceSet interference,
			final Map<IcfgLocation, IPredicate> locationInvariants) {
		final SingleThreadIcfg threadIcfg = mThreadIcfgs.get(procedure);
		mConcurrentTools.configureForThread(procedure, interference, locationInvariants, mDomain);
		try {
			final IcfgLocation entryLocation = threadIcfg.getProcedureEntryNodes().get(procedure);
			final IPredicate initialState =
					mConcurrentTools.applyInterferences(mConcurrentTools.getInitialState(), entryLocation);

			final IcfgInterpreter interpreter =
					mThreadInterpreters.computeIfAbsent(procedure, this::createThreadInterpreter);
			final Map<IcfgLocation, IPredicate> threadInvariants = interpreter.interpret(initialState);
			locationInvariants.putAll(threadInvariants);
			return threadInvariants;
		} finally {
			mConcurrentTools.clearThreadContext();
		}
	}

	/**
	 * Analyzes the threads once more with the invariants computed for mutex acquisitions. The set of interferences
	 * remains unchanged.
	 */
	public void refineWithPublishedStates(final IInterferenceSet interference,
			final Map<IcfgLocation, IPredicate> locationInvariants) {
		if (mConcurrentTools.collectPublishedStates(locationInvariants, mDomain)) {
			for (final String procedure : getThreadProcedureNames()) {
				analyzeThread(procedure, interference, locationInvariants);
			}
		}
	}

	private IcfgInterpreter createThreadInterpreter(final String procedure) {
		final SingleThreadIcfg threadIcfg = mThreadIcfgs.get(procedure);
		final List<IcfgLocation> locations = locationsOfInterest(procedure, threadIcfg);
		return new IcfgInterpreter(mLogger, mTimer, mStats, mConcurrentTools, threadIcfg, locations, mDomain, mFluid,
				mLoopSumFactory, mCallSumFactory);
	}

	private List<IcfgLocation> locationsOfInterest(final String procedure, final SingleThreadIcfg threadIcfg) {
		final Set<IcfgLocation> locations = new LinkedHashSet<>();
		threadIcfg.getProgramPoints().values().forEach(points -> locations.addAll(points.values()));
		locations.retainAll(mAnalysisLocations);

		final IcfgLocation exit = threadIcfg.getProcedureExitNodes().get(procedure);
		if (locations.isEmpty()) {
			// If no location of interest belongs to this thread, we still analyze its initial and exit locations.
			final IcfgLocation entry = threadIcfg.getProcedureEntryNodes().get(procedure);
			if (entry != null) {
				locations.add(entry);
			}
			if (exit != null) {
				locations.add(exit);
			}
		}

		// Other threads use the invariants at mutex releases to refine the state at subsequent acquisitions,
		// the invariants at forks to compute their initial states and the exit invariant to refine joins.
		locations.addAll(mConcurrentTools.getPublicationSources(procedure));
		locations.addAll(mForkGraph.getForkSources(procedure));
		if (mJoinCandidates.contains(procedure) && exit != null) {
			locations.add(exit);
		}
		return List.copyOf(locations);
	}
}
