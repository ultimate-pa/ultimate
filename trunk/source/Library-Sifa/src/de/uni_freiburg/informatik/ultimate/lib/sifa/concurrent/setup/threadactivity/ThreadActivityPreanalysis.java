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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity;

import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgJoinTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.MayActiveThreadAnalysis.ThreadActivity;

/**
 * The {@link MayActiveThreadAnalysis} ignores joins, so a thread may still be considered active after it has been
 * joined. We use the results of {@link DefinitelyJoinedThreadAnalysis} to exclude interference from threads that have
 * been joined on every path to a location.
 */
public final class ThreadActivityPreanalysis {

	private final Map<IcfgLocation, Set<String>> mActiveByLocation;
	private final Map<IcfgLocation, Set<String>> mDefinitelyJoinedByLocation;
	private final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> mJoinedProcedureByJoin;
	private final Set<String> mProceduresWithMultipleInstances;

	private ThreadActivityPreanalysis(final Map<IcfgLocation, Set<String>> activeByLocation,
			final Map<IcfgLocation, Set<String>> definitelyJoinedByLocation,
			final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> joinedProcedureByJoin,
			final Set<String> proceduresWithMultipleInstances) {
		mActiveByLocation = Map.copyOf(activeByLocation);
		mDefinitelyJoinedByLocation = Map.copyOf(definitelyJoinedByLocation);
		mJoinedProcedureByJoin = Map.copyOf(joinedProcedureByJoin);
		mProceduresWithMultipleInstances = Set.copyOf(proceduresWithMultipleInstances);
	}

	public static ThreadActivityPreanalysis compute(final IIcfg<IcfgLocation> icfg, final ThreadForkGraph forkGraph,
			final boolean enableJoinPrecision) {
		final Set<String> threadProcedureNames = Set.copyOf(forkGraph.getThreadProcedureNames());
		final ThreadActivity active = MayActiveThreadAnalysis.compute(icfg, threadProcedureNames, forkGraph);
		final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> joinedProcedureByJoin =
				enableJoinPrecision
						? DefinitelyJoinedThreadAnalysis.computeTrackedJoins(forkGraph,
								active.proceduresWithMultipleInstances())
						: Map.of();
		final Map<IcfgLocation, Set<String>> definitelyJoinedByLocation = joinedProcedureByJoin.isEmpty() ? Map.of()
				: DefinitelyJoinedThreadAnalysis.computeDefinitelyJoinedByLocation(icfg, joinedProcedureByJoin);
		return new ThreadActivityPreanalysis(active.activeByLocation(), definitelyJoinedByLocation,
				joinedProcedureByJoin, active.proceduresWithMultipleInstances());
	}

	public Set<String> getPossiblyActiveThreadsAt(final IcfgLocation location) {
		if (location == null) {
			return Set.of();
		}
		final Set<String> result = mActiveByLocation.get(location);
		return result != null ? result : Set.of();
	}

	public boolean mayHaveOtherActiveThreadsAt(final IcfgLocation location) {
		final String ownThread = location.getProcedure();
		return mProceduresWithMultipleInstances.contains(ownThread)
				|| getPossiblyActiveThreadsAt(location).stream().anyMatch(thread -> !thread.equals(ownThread));
	}

	public boolean mayBeActiveAt(final IcfgLocation location, final String threadProcedureName) {
		if (location == null) {
			return true;
		}
		final Set<String> result = mActiveByLocation.get(location);
		return result == null || result.contains(threadProcedureName);
	}

	public boolean isDefinitelyJoinedAt(final IcfgLocation location, final String threadProcedureName) {
		if (location == null) {
			return false;
		}
		final Set<String> result = mDefinitelyJoinedByLocation.get(location);
		return result != null && result.contains(threadProcedureName);
	}

	public String getJoinedProcedureName(final IIcfgJoinTransitionThreadCurrent<IcfgLocation> join) {
		return mJoinedProcedureByJoin.get(join);
	}

	/** Returns procedure names for which two instances may run at the same time. */
	public Set<String> getProceduresWithMultipleInstances() {
		return mProceduresWithMultipleInstances;
	}
}
