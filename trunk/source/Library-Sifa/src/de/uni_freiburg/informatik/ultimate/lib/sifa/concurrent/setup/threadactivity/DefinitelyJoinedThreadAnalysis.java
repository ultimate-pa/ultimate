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
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadOther;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgJoinTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgJoinTransitionThreadOther;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;

/**
 * Determines which threads have been joined on every path to a location. We can then exclude their interference at that
 * location. At control-flow merges, we take the intersection of the incoming sets of definitely joined threads. If a
 * new instance of a thread is forked, we remove that thread from the set.
 */
final class DefinitelyJoinedThreadAnalysis {

	private DefinitelyJoinedThreadAnalysis() {
	}

	static Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String>
			computeTrackedJoins(final ThreadForkGraph forkGraph, final Set<String> proceduresWithMultipleInstances) {
		final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> candidates =
				new LinkedHashMap<>(forkGraph.getJoinCandidates());
		final Map<String, Integer> joinCount = new HashMap<>();
		candidates.values().forEach(threadProcedureName -> joinCount.merge(threadProcedureName, 1, Integer::sum));
		// We require a single fork statement, a single matching join and at most one active instance.
		candidates.entrySet()
				.removeIf(entry -> forkGraph.getForksForThread(entry.getValue()).size() != 1
						|| joinCount.getOrDefault(entry.getValue(), 0) != 1
						|| proceduresWithMultipleInstances.contains(entry.getValue()));
		return Map.copyOf(candidates);
	}

	static Map<IcfgLocation, Set<String>> computeDefinitelyJoinedByLocation(final IIcfg<IcfgLocation> icfg,
			final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> joinedProcedureByJoin) {
		final Map<IcfgLocation, Set<String>> definitelyJoinedByLocation = new HashMap<>();
		final ArrayDeque<IcfgLocation> pendingLocations = new ArrayDeque<>();
		for (final IcfgLocation initialLocation : icfg.getProcedureEntryNodes().values()) {
			definitelyJoinedByLocation.put(initialLocation, new HashSet<>());
			pendingLocations.add(initialLocation);
		}

		while (!pendingLocations.isEmpty()) {
			final IcfgLocation source = pendingLocations.removeFirst();
			final Set<String> joinedAtSource = definitelyJoinedByLocation.get(source);

			for (final IcfgEdge edge : source.getOutgoingEdges()) {
				if (isCrossThreadEdge(edge)) {
					continue;
				}
				final IcfgLocation target = edge.getTarget();
				if (target == null) {
					continue;
				}

				final Set<String> joinedAfterEdge = updatedJoinedSet(joinedAtSource, edge, joinedProcedureByJoin);
				propagate(definitelyJoinedByLocation, pendingLocations, target, joinedAfterEdge);
			}
		}

		final Map<IcfgLocation, Set<String>> result = new HashMap<>();
		for (final var entry : definitelyJoinedByLocation.entrySet()) {
			if (!entry.getValue().isEmpty()) {
				result.put(entry.getKey(), Set.copyOf(entry.getValue()));
			}
		}
		return Map.copyOf(result);
	}

	private static Set<String> updatedJoinedSet(final Set<String> before, final IcfgEdge edge,
			final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> joinedProcedureByJoin) {
		Set<String> result = before;
		if (edge instanceof final IIcfgForkTransitionThreadCurrent<?> fork
				&& before.contains(fork.getNameOfForkedProcedure())) {
			result = new HashSet<>(before);
			result.remove(fork.getNameOfForkedProcedure());
		}
		if (edge instanceof final IIcfgJoinTransitionThreadCurrent<?> join) {
			final String joinedProcedureName = joinedProcedureByJoin.get(join);
			if (joinedProcedureName != null && !result.contains(joinedProcedureName)) {
				if (result == before) {
					result = new HashSet<>(before);
				}
				result.add(joinedProcedureName);
			}
		}
		return result;
	}

	private static void propagate(final Map<IcfgLocation, Set<String>> definitelyJoinedByLocation,
			final ArrayDeque<IcfgLocation> worklist, final IcfgLocation target, final Set<String> joinedAfterEdge) {
		final Set<String> existing = definitelyJoinedByLocation.get(target);
		if (existing == null) {
			definitelyJoinedByLocation.put(target, new HashSet<>(joinedAfterEdge));
			worklist.add(target);
			return;
		}
		final Set<String> intersection = new HashSet<>(existing);
		intersection.retainAll(joinedAfterEdge);
		if (!existing.equals(intersection)) {
			definitelyJoinedByLocation.put(target, intersection);
			worklist.add(target);
		}
	}

	private static boolean isCrossThreadEdge(final IcfgEdge edge) {
		return edge instanceof IIcfgForkTransitionThreadOther<?> || edge instanceof IIcfgJoinTransitionThreadOther<?>;
	}
}
