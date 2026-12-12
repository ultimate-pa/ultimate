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

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;

/**
 * Computes which threads may be active at each location and which thread procedures may have multiple active instances.
 * We propagate this information along the edges of the ICFG and take the union at control-flow merges. We account for
 * joins separately in {@link DefinitelyJoinedThreadAnalysis}.
 */
final class MayActiveThreadAnalysis {

	private MayActiveThreadAnalysis() {
	}

	static ThreadActivity compute(final IIcfg<IcfgLocation> icfg, final Set<String> threadProcedureNames,
			final ThreadForkGraph forkGraph) {
		final Map<IcfgLocation, Set<String>> activeThreadsByLocation = new HashMap<>();
		final Set<String> proceduresWithMultipleInstances = new HashSet<>();
		final ArrayDeque<IcfgLocation> pendingLocations = new ArrayDeque<>();

		for (final IcfgLocation initial : icfg.getInitialNodes()) {
			activeThreadsByLocation.put(initial, new HashSet<>(Set.of(initial.getProcedure())));
			pendingLocations.add(initial);
		}
		while (!pendingLocations.isEmpty()) {
			final IcfgLocation source = pendingLocations.removeFirst();
			final Set<String> activeAtSource = activeThreadsByLocation.get(source);

			for (final IcfgEdge edge : source.getOutgoingEdges()) {
				final IcfgLocation target = edge.getTarget();
				if (target == null) {
					continue;
				}

				final String forkedProcedureName = ThreadForkGraph.getForkedProcedureName(edge);
				Set<String> activeAfterEdge = activeAtSource;
				if (forkedProcedureName != null) {
					if (activeAtSource.contains(forkedProcedureName)) {
						proceduresWithMultipleInstances.add(forkedProcedureName);
					}
					activeAfterEdge = new HashSet<>(activeAtSource);
					activeAfterEdge.add(forkedProcedureName);

					final IcfgLocation initialLocationOfForkedThread =
							icfg.getProcedureEntryNodes().get(forkedProcedureName);
					propagate(activeThreadsByLocation, pendingLocations, initialLocationOfForkedThread,
							activeAfterEdge);
					// The child may itself fork other threads before the parent takes its next step.
					activeAfterEdge.addAll(forkGraph.getMayForkThreads(forkedProcedureName));
				}

				propagate(activeThreadsByLocation, pendingLocations, target, activeAfterEdge);
			}
		}
		return new ThreadActivity(closeUnderNestedForks(activeThreadsByLocation, threadProcedureNames, forkGraph,
				proceduresWithMultipleInstances), Set.copyOf(proceduresWithMultipleInstances));
	}

	private static Map<IcfgLocation, Set<String>> closeUnderNestedForks(
			final Map<IcfgLocation, Set<String>> activeThreadsByLocation, final Set<String> threadProcedureNames,
			final ThreadForkGraph forkGraph, final Set<String> proceduresWithMultipleInstances) {
		final Map<IcfgLocation, Set<String>> result = new HashMap<>();
		for (final var entry : activeThreadsByLocation.entrySet()) {
			final IcfgLocation location = entry.getKey();
			final String ownerThread = location.getProcedure();
			final Set<String> activeThreads = restrictToThreadProcedures(entry.getValue(), threadProcedureNames);
			final Set<String> closedActiveThreads = new HashSet<>(activeThreads);
			for (final String activeThread : activeThreads) {
				if (activeThread.equals(ownerThread) && !proceduresWithMultipleInstances.contains(ownerThread)) {
					continue;
				}
				closedActiveThreads.addAll(forkGraph.getMayForkThreads(activeThread));
			}
			if (!activeThreads.isEmpty()) {
				result.put(location, Set.copyOf(closedActiveThreads));
			}
		}
		return Map.copyOf(result);
	}

	private static Set<String> restrictToThreadProcedures(final Set<String> threads,
			final Set<String> threadProcedureNames) {
		final Set<String> restrictedThreads = new HashSet<>(threads);
		restrictedThreads.retainAll(threadProcedureNames);
		return restrictedThreads;
	}

	private static void propagate(final Map<IcfgLocation, Set<String>> active, final ArrayDeque<IcfgLocation> worklist,
			final IcfgLocation target, final Set<String> transferredActiveThreads) {
		if (target == null) {
			return;
		}
		final Set<String> existing = active.get(target);
		if (existing == null) {
			active.put(target, new HashSet<>(transferredActiveThreads));
			worklist.add(target);
		} else if (existing.addAll(transferredActiveThreads)) {
			worklist.add(target);
		}
	}

	static record ThreadActivity(Map<IcfgLocation, Set<String>> activeByLocation,
			Set<String> proceduresWithMultipleInstances) {
	}
}
