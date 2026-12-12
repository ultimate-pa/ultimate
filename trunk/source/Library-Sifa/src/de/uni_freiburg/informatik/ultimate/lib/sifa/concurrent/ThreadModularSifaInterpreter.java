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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent;

import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IProgressAwareTimer;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.DagInterpreter;
import de.uni_freiburg.informatik.ultimate.lib.sifa.ISifaInterpreter;
import de.uni_freiburg.informatik.ultimate.lib.sifa.IcfgInterpreter;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.reporting.SifaResultPrinter;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.ThreadModularSetup.SetupResult;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.ConcurrentSymbolicTools;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.ThreadAnalyzer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.fixpoint.ThreadModularFixpoint;
import de.uni_freiburg.informatik.ultimate.lib.sifa.fluid.IFluid;
import de.uni_freiburg.informatik.ultimate.lib.sifa.statistics.SifaStats;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.ICallSummarizer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.ILoopSummarizer;

/**
 * Analyzes concurrent programs by analyzing each thread procedure separately with sequential Sifa.
 * {@link ThreadModularFixpoint} iterates between analyzing the threads under the current set of interferences and
 * extracting interferences from the resulting invariants. {@link ConcurrentSymbolicTools} computes the interference
 * closure at the initial location of each thread and after transitions that may interact with other threads.
 * <p>
 * All instances of a thread procedure are analyzed together. For example, if two instances of {@code worker} are
 * forked, Sifa computes a single set of invariants for both instances while accounting for possible interference
 * between them.
 */
public class ThreadModularSifaInterpreter implements ISifaInterpreter {
	private final IIcfg<IcfgLocation> mIcfg;
	private final Collection<IcfgLocation> mRequestedLocationsOfInterest;
	private final ConcurrentSymbolicTools mConcurrentTools;
	private final ThreadModularFixpoint<?> mThreadModularFixpoint;
	private final SifaResultPrinter mResultPrinter;

	public ThreadModularSifaInterpreter(final ILogger logger, final IProgressAwareTimer timer, final SifaStats stats,
			final ConcurrentSymbolicTools tools, final IIcfg<IcfgLocation> icfg,
			final Collection<IcfgLocation> locationsOfInterest, final SetupResult setup, final IFluid fluid,
			final Function<IcfgInterpreter, Function<DagInterpreter, ILoopSummarizer>> loopSumFactory,
			final Function<IcfgInterpreter, Function<DagInterpreter, ICallSummarizer>> callSumFactory) {
		mIcfg = icfg;
		mRequestedLocationsOfInterest = locationsOfInterest == null ? Set.of() : Set.copyOf(locationsOfInterest);
		mConcurrentTools = tools;

		setup.postcondition().setStats(stats);
		// An edge may affect an assertion in another thread even if no path in this thread leads to an assertion.
		final Set<IcfgLocation> analysisLocations = new LinkedHashSet<>(mRequestedLocationsOfInterest);
		analysisLocations.addAll(setup.interferenceSources());
		final ThreadAnalyzer threadAnalyzer =
				new ThreadAnalyzer(logger, timer, stats, mConcurrentTools, icfg, analysisLocations, setup.domain(),
						fluid, loopSumFactory, callSumFactory, setup.forkGraph(), setup.joinCandidates());
		mThreadModularFixpoint = new ThreadModularFixpoint<>(logger, setup.domain(), setup.interferenceFactory(),
				mConcurrentTools.getSettings().outerWideningThreshold(), threadAnalyzer);
		mResultPrinter =
				mConcurrentTools.getSettings().resultPrint()
						? new SifaResultPrinter(logger, setup.abstractLocationIds(),
								mConcurrentTools.getThreadActivityPreanalysis())
						: null;
	}

	@Override
	public Map<IcfgLocation, IPredicate> interpret() {
		final Map<IcfgLocation, IPredicate> invariants = mThreadModularFixpoint.compute();
		if (mResultPrinter != null) {
			mResultPrinter.printResults(invariants, mIcfg);
		}
		return invariantsAtRequestedLocations(invariants);
	}

	private Map<IcfgLocation, IPredicate>
			invariantsAtRequestedLocations(final Map<IcfgLocation, IPredicate> locationInvariants) {
		final Map<IcfgLocation, IPredicate> result = new LinkedHashMap<>();
		for (final IcfgLocation location : mRequestedLocationsOfInterest) {
			result.put(location, locationInvariants.getOrDefault(location, mConcurrentTools.bottom()));
		}
		return result;
	}
}
