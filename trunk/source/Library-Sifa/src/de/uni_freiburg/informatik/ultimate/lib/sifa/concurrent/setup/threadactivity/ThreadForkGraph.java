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
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.ConcurrencyInformation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgForkTransitionThreadOther;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgJoinTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Records the thread procedures that each thread can fork, either directly or through nested forks. We also compare the
 * thread identifiers of fork and join statements to determine which thread a join may refer to.
 */
public final class ThreadForkGraph {
	public static final String MAIN_THREAD = "ULTIMATE.start";

	private final List<String> mThreadProcedureNames;
	private final Map<String, List<IIcfgForkTransitionThreadCurrent<IcfgLocation>>> mForksByForkedProcedure;
	private final Map<String, Set<IcfgLocation>> mForkSourcesByForkingProcedure;
	private final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> mJoinCandidates;
	private final Map<String, Set<String>> mMayForkThreads;

	private ThreadForkGraph(final List<String> threadProcedureNames,
			final Map<String, List<IIcfgForkTransitionThreadCurrent<IcfgLocation>>> forksByForkedProcedure,
			final Map<String, Set<IcfgLocation>> forkSourcesByForkingProcedure,
			final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> joinCandidates,
			final Map<String, Set<String>> mayForkThreads) {
		mThreadProcedureNames = List.copyOf(threadProcedureNames);
		forksByForkedProcedure.replaceAll((thread, forks) -> List.copyOf(forks));
		mForksByForkedProcedure = Collections.unmodifiableMap(new LinkedHashMap<>(forksByForkedProcedure));
		forkSourcesByForkingProcedure
				.replaceAll((thread, sources) -> Collections.unmodifiableSet(new LinkedHashSet<>(sources)));
		mForkSourcesByForkingProcedure = Map.copyOf(forkSourcesByForkingProcedure);
		mJoinCandidates = Collections.unmodifiableMap(new LinkedHashMap<>(joinCandidates));
		mMayForkThreads = Map.copyOf(mayForkThreads);
	}

	public static ThreadForkGraph compute(final IIcfg<IcfgLocation> icfg) {
		final var concurrency = icfg.getCfgSmtToolkit().getConcurrencyInformation();
		final Map<String, List<IIcfgForkTransitionThreadCurrent<IcfgLocation>>> forksByForkedProcedure =
				new LinkedHashMap<>();
		final Map<String, Set<String>> forkTargetsByThread = new LinkedHashMap<>();
		final var forks = concurrency.getThreadInstanceMap().keySet();
		for (final var fork : forks) {
			final String threadProcedureName = fork.getNameOfForkedProcedure();
			forksByForkedProcedure.computeIfAbsent(threadProcedureName, ignored -> new ArrayList<>()).add(fork);
			forkTargetsByThread.computeIfAbsent(fork.getSource().getProcedure(), ignored -> new LinkedHashSet<>())
					.add(threadProcedureName);
		}
		final List<String> threadProcedureNames =
				discoverThreadProcedureNames(forkTargetsByThread, forksByForkedProcedure.keySet());
		final var joinCandidates = findJoinCandidates(concurrency);

		final Map<String, Set<String>> directForkChildrenByThread = new HashMap<>();
		final Map<String, Set<IcfgLocation>> forkSourcesByForkingProcedure = new LinkedHashMap<>();
		for (final var programPoints : icfg.getProgramPoints().entrySet()) {
			final String threadProcedureName = programPoints.getKey();
			for (final IcfgLocation location : programPoints.getValue().values()) {
				for (final IcfgEdge edge : location.getOutgoingEdges()) {
					if (edge instanceof IIcfgForkTransitionThreadCurrent<?>) {
						forkSourcesByForkingProcedure
								.computeIfAbsent(location.getProcedure(), ignored -> new LinkedHashSet<>())
								.add(location);
					}
					final String forkedProcedureName = getForkedProcedureName(edge);
					if (forkedProcedureName != null) {
						directForkChildrenByThread.computeIfAbsent(threadProcedureName, ignored -> new HashSet<>())
								.add(forkedProcedureName);
					}
				}
			}
		}

		final Set<String> configuredThreads = Set.copyOf(threadProcedureNames);
		final Map<String, Set<String>> mayForkThreads = new HashMap<>();
		for (final String procedure : directForkChildrenByThread.keySet()) {
			if (configuredThreads.contains(procedure)) {
				mayForkThreads.put(procedure,
						computeMayForkThreads(procedure, directForkChildrenByThread, configuredThreads));
			}
		}
		return new ThreadForkGraph(threadProcedureNames, forksByForkedProcedure, forkSourcesByForkingProcedure,
				joinCandidates, mayForkThreads);
	}

	private static Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String>
			findJoinCandidates(final ConcurrencyInformation concurrency) {
		final var forks = concurrency.getThreadInstanceMap().keySet();
		final Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> joinCandidates = new LinkedHashMap<>();
		for (final var join : concurrency.getJoinTransitions()) {
			final Term[] joinId = join.getJoinSmtArguments().getThreadIdArguments().terms();
			final var candidates = forks.stream().filter(
					fork -> mayHaveSameThreadId(fork.getForkSmtArguments().getThreadIdArguments().terms(), joinId))
					.limit(2).toList();
			if (candidates.size() == 1) {
				joinCandidates.put(join, candidates.get(0).getNameOfForkedProcedure());
			}
		}
		return joinCandidates;
	}

	// The value of i may change between "fork i worker();" and "join i;".
	// "join j;" may also refer to this worker if j has the value that i had at the fork.
	private static boolean mayHaveSameThreadId(final Term[] forkId, final Term[] joinId) {
		if (forkId.length != joinId.length) {
			return false;
		}
		for (int i = 0; i < forkId.length; i++) {
			if (!forkId[i].getSort().equals(joinId[i].getSort())) {
				return false;
			}
			final Rational forkValue = SmtUtils.tryToConvertToLiteral(forkId[i]);
			final Rational joinValue = SmtUtils.tryToConvertToLiteral(joinId[i]);
			if (forkValue != null && joinValue != null && !forkValue.equals(joinValue)) {
				return false;
			}
		}
		return true;
	}

	public List<String> getThreadProcedureNames() {
		return mThreadProcedureNames;
	}

	public List<IIcfgForkTransitionThreadCurrent<IcfgLocation>> getForksForThread(final String threadProcedureName) {
		return mForksByForkedProcedure.getOrDefault(threadProcedureName, List.of());
	}

	public Set<IcfgLocation> getForkSources(final String threadProcedureName) {
		return mForkSourcesByForkingProcedure.getOrDefault(threadProcedureName, Set.of());
	}

	/**
	 * Maps a join to a thread procedure if only one fork statement can match its identifier. A fork statement inside a
	 * loop may create several instances of the same procedure. {@link DefinitelyJoinedThreadAnalysis} therefore also
	 * checks whether more than one instance may be active at the same time.
	 */
	public Map<IIcfgJoinTransitionThreadCurrent<IcfgLocation>, String> getJoinCandidates() {
		return mJoinCandidates;
	}

	/**
	 * Determines which locations of the forking thread can only be reached before the fork. Steps from these locations
	 * cannot interfere with the forked thread. If the fork occurs inside a loop, we must account for locations that can
	 * be reached again after the fork.
	 */
	public Map<String, Set<IcfgLocation>> computePreForkSourcesByThread(final IIcfg<IcfgLocation> icfg,
			final Set<String> proceduresWithMultipleInstances) {
		final Map<String, Set<IcfgLocation>> result = new LinkedHashMap<>();
		for (final var entry : mForksByForkedProcedure.entrySet()) {
			if (entry.getValue().size() != 1) {
				continue;
			}
			final IIcfgForkTransitionThreadCurrent<IcfgLocation> fork = entry.getValue().get(0);
			final IcfgLocation forkSource = fork.getSource();
			final IcfgLocation forkTarget = fork.getTarget();
			if (forkSource == null || forkTarget == null
					|| proceduresWithMultipleInstances.contains(forkSource.getProcedure())) {
				continue;
			}
			final Set<IcfgLocation> reachableAfterFork = reachableWithinProcedure(forkTarget, false);
			final Set<IcfgLocation> reachesFork = reachableWithinProcedure(forkSource, true);
			final Set<IcfgLocation> preForkSources = new LinkedHashSet<>();
			for (final IcfgLocation candidate : icfg.getProgramPoints()
					.getOrDefault(forkSource.getProcedure(), Map.of()).values()) {
				if (reachesFork.contains(candidate) && !reachableAfterFork.contains(candidate)) {
					preForkSources.add(candidate);
				}
			}
			if (!preForkSources.isEmpty()) {
				result.put(entry.getKey(), Set.copyOf(preForkSources));
			}
		}
		return Map.copyOf(result);
	}

	private static Set<IcfgLocation> reachableWithinProcedure(final IcfgLocation start, final boolean backwards) {
		final Set<IcfgLocation> result = new LinkedHashSet<>();
		final ArrayDeque<IcfgLocation> pending = new ArrayDeque<>();
		result.add(start);
		pending.add(start);
		while (!pending.isEmpty()) {
			final IcfgLocation location = pending.removeFirst();
			for (final IcfgEdge edge : backwards ? location.getIncomingEdges() : location.getOutgoingEdges()) {
				final IcfgLocation next = backwards ? edge.getSource() : edge.getTarget();
				if (next == null || !start.getProcedure().equals(next.getProcedure()) || !result.add(next)) {
					continue;
				}
				pending.add(next);
			}
		}
		return result;
	}

	private static List<String> discoverThreadProcedureNames(final Map<String, Set<String>> forkTargetsByThread,
			final Set<String> forkedThreads) {
		final List<String> ordered = new ArrayList<>();
		final Set<String> visited = new LinkedHashSet<>();
		ordered.add(MAIN_THREAD);
		visited.add(MAIN_THREAD);
		for (int i = 0; i < ordered.size(); i++) {
			for (final String child : forkTargetsByThread.getOrDefault(ordered.get(i), Set.of())) {
				if (visited.add(child)) {
					ordered.add(child);
				}
			}
		}
		forkedThreads.stream().filter(visited::add).forEach(ordered::add);
		return ordered;
	}

	private static Set<String> computeMayForkThreads(final String threadProcedureName,
			final Map<String, Set<String>> directForkChildrenByThread, final Set<String> threadProcedureNames) {
		final Set<String> mayForkThreads = new HashSet<>();
		final ArrayDeque<String> pendingForkThreads =
				new ArrayDeque<>(directForkChildrenByThread.getOrDefault(threadProcedureName, Set.of()));
		while (!pendingForkThreads.isEmpty()) {
			final String forkThread = pendingForkThreads.removeFirst();
			if (!mayForkThreads.add(forkThread)) {
				continue;
			}
			pendingForkThreads.addAll(directForkChildrenByThread.getOrDefault(forkThread, Set.of()));
		}
		mayForkThreads.retainAll(threadProcedureNames);
		return Set.copyOf(mayForkThreads);
	}

	Set<String> getMayForkThreads(final String threadProcedureName) {
		return mMayForkThreads.getOrDefault(threadProcedureName, Set.of());
	}

	static String getForkedProcedureName(final IcfgEdge edge) {
		if (edge instanceof final IIcfgForkTransitionThreadCurrent<?> fork) {
			return fork.getNameOfForkedProcedure();
		}
		if (edge instanceof final IIcfgForkTransitionThreadOther<?> forkOther) {
			final var corresponding = forkOther.getCorrespondingIIcfgForkTransitionCurrentThread();
			return corresponding != null ? corresponding.getNameOfForkedProcedure() : null;
		}
		return null;
	}
}
