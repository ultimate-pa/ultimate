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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.methods.guardedupdate;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.BasicPredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterference;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterferenceFactory;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.IInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceContext;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceEdgeCollector;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceGrouping.AbstractLocationPair;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.TranslatedEdgeInterference;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.methods.guardedupdate.GuardedUpdateInterference.GuardedUpdateGroup;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.lockset.MustLocksetAnalysis;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.RelationalPredicatePostcondition;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.TransFormulaToInterferencePredicate;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

public final class GuardedUpdateInterferenceFactory extends
		GroupedInterferenceFactory<Map<GroupedInterference.Key, Map<TranslatedEdgeInterference, GuardedUpdate>>> {

	private Map<String, Map<Integer, LocationMoveInterference>> mLocationMoveInterferenceByThread;

	private final Map<TranslatedEdgeInterference, CachedGuardedUpdate> mCachedUpdatesByEdge = new IdentityHashMap<>();
	private final Map<IPredicate, IPredicate> mSharedStateProjections = new IdentityHashMap<>();

	private record CachedGuardedUpdate(IPredicate sourceInvariant, GuardedUpdate update) {
	}

	public GuardedUpdateInterferenceFactory(final InterferenceEdgeCollector edgeCollector,
			final TransFormulaToInterferencePredicate translator, final RelationalPredicatePostcondition postcondition,
			final ManagedScript managedScript, final BasicPredicateFactory predicateFactory,
			final MustLocksetAnalysis locksetInfo, final Map<String, Set<IcfgLocation>> sourcesBeforeForkByThread) {
		super(edgeCollector, translator, postcondition, managedScript, predicateFactory, locksetInfo,
				sourcesBeforeForkByThread);
	}

	@Override
	protected boolean requiresChangedGlobals() {
		return false;
	}

	@Override
	public Map<GroupedInterference.Key, Map<TranslatedEdgeInterference, GuardedUpdate>> createInterferenceGroups() {
		return new LinkedHashMap<>();
	}

	@Override
	protected void addEdgeInterference(
			final Map<GroupedInterference.Key, Map<TranslatedEdgeInterference, GuardedUpdate>> updatesByGroup,
			final TranslatedEdgeInterference edge, final Map<IcfgLocation, IPredicate> threadInvariants) {
		final IPredicate sourceInvariant = threadInvariants.get(edge.source());
		if (sourceInvariant == null) {
			return;
		}
		if (isLocationMove(edge)) {
			addLocationMoveClosure(updatesByGroup, edge);
			return;
		}
		final CachedGuardedUpdate cachedUpdate = mCachedUpdatesByEdge.get(edge);
		final GuardedUpdate update;
		if (cachedUpdate != null && cachedUpdate.sourceInvariant() == sourceInvariant) {
			update = cachedUpdate.update();
		} else {
			final IPredicate sharedPreState =
					mSharedStateProjections.computeIfAbsent(sourceInvariant, mTranslator::projectToSharedState);
			final GuardedUpdate created = tryCreateUpdate(edge, sharedPreState);
			update = created != null && InterferenceUtils.isNullOrFalse(created.effect()) ? null : created;
			mCachedUpdatesByEdge.put(edge, new CachedGuardedUpdate(sourceInvariant, update));
		}
		if (update == null) {
			return;
		}
		final GroupedInterference.Key key = new GroupedInterference.Key(contextFor(edge), Set.of(edge.source()));
		updatesByGroup.computeIfAbsent(key, ignored -> new LinkedHashMap<>()).put(edge, update);
	}

	private void addLocationMoveClosure(
			final Map<GroupedInterference.Key, Map<TranslatedEdgeInterference, GuardedUpdate>> updatesByGroup,
			final TranslatedEdgeInterference edge) {
		final LocationMoveInterference interference =
				locationMoveInterferenceByThread().get(edge.source().getProcedure()).get(sourceAbstractLocation(edge));
		updatesByGroup.computeIfAbsent(interference.groupKey(), key -> new LinkedHashMap<>())
				.put(interference.representative(), interference.update());
	}

	private boolean isLocationMove(final TranslatedEdgeInterference edge) {
		return edge.changedGlobals().isEmpty() && edge.forkedProcedureName() == null
				&& sourceAbstractLocation(edge) != targetAbstractLocation(edge)
				&& mTranslator.getLocationTermVariableOrNull(edge.source().getProcedure()) != null;
	}

	private static int sourceAbstractLocation(final TranslatedEdgeInterference edge) {
		return edge.abstractLocationPair().sourceAbstractLocation();
	}

	private static int targetAbstractLocation(final TranslatedEdgeInterference edge) {
		return edge.abstractLocationPair().targetAbstractLocation();
	}

	private record LocationMoveInterference(GroupedInterference.Key groupKey, TranslatedEdgeInterference representative,
			GuardedUpdate update) {
	}

	/**
	 * Combines sequences of steps that only change the location ghost variable. For example, if a thread can move from
	 * abstract location 1 to 2 and from 2 to 3 along such edges, a single guarded update for location 1 allows the
	 * thread to move to either 2 or 3.
	 */
	private Map<String, Map<Integer, LocationMoveInterference>> locationMoveInterferenceByThread() {
		if (mLocationMoveInterferenceByThread != null) {
			return mLocationMoveInterferenceByThread;
		}
		final Map<String, Map<Integer, Set<Integer>>> moveGraph = new LinkedHashMap<>();
		final Map<String, Map<Integer, TranslatedEdgeInterference>> representatives = new LinkedHashMap<>();
		final Map<String, Map<Integer, Set<IcfgLocation>>> concreteSources = new LinkedHashMap<>();
		for (final TranslatedEdgeInterference edge : mEdgeCollector.getAllTranslatedEdges()) {
			if (!isLocationMove(edge)) {
				continue;
			}
			final String thread = edge.source().getProcedure();
			moveGraph.computeIfAbsent(thread, t -> new LinkedHashMap<>())
					.computeIfAbsent(sourceAbstractLocation(edge), s -> new LinkedHashSet<>())
					.add(targetAbstractLocation(edge));
			representatives.computeIfAbsent(thread, t -> new LinkedHashMap<>())
					.putIfAbsent(sourceAbstractLocation(edge), edge);
			// To check whether all steps in the group precede a fork, we need all concrete source locations.
			concreteSources.computeIfAbsent(thread, t -> new LinkedHashMap<>())
					.computeIfAbsent(sourceAbstractLocation(edge), s -> new LinkedHashSet<>()).add(edge.source());
		}
		final Map<String, Map<Integer, LocationMoveInterference>> interferenceByThread = new LinkedHashMap<>();
		moveGraph.forEach((thread, successors) -> {
			final TermVariable locationVariable = mTranslator.getLocationTermVariableOrNull(thread);
			final Map<Integer, LocationMoveInterference> perSource = new LinkedHashMap<>();
			successors.keySet()
					.forEach(src -> perSource.put(src,
							createLocationMoveInterference(thread, locationVariable, src,
									computeReachableLocations(src, successors), representatives.get(thread).get(src),
									concreteSources.get(thread).get(src))));
			interferenceByThread.put(thread, perSource);
		});
		mLocationMoveInterferenceByThread = interferenceByThread;
		return interferenceByThread;
	}

	private static Set<Integer> computeReachableLocations(final int start,
			final Map<Integer, Set<Integer>> successors) {
		final Set<Integer> reached = new LinkedHashSet<>();
		final ArrayDeque<Integer> pending = new ArrayDeque<>(successors.getOrDefault(start, Set.of()));
		while (!pending.isEmpty()) {
			final int next = pending.poll();
			if (reached.add(next)) {
				pending.addAll(successors.getOrDefault(next, Set.of()));
			}
		}
		return reached;
	}

	private LocationMoveInterference createLocationMoveInterference(final String thread,
			final TermVariable locationVariable, final int sourceAbstractLocation, final Set<Integer> reachable,
			final TranslatedEdgeInterference representative, final Set<IcfgLocation> sources) {
		final IPredicate guard =
				mPredicateFactory.newPredicate(locationEquality(locationVariable, sourceAbstractLocation));
		final IPredicate effect = mPredicateFactory.newPredicate(SmtUtils.or(mManagedScript.getScript(),
				reachable.stream().map(target -> locationEquality(locationVariable, target)).toList()));
		final GuardedUpdate update = new GuardedUpdate(guard, effect, Set.of(locationVariable));
		final InterferenceContext context = new InterferenceContext(thread,
				new AbstractLocationPair(sourceAbstractLocation, sourceAbstractLocation), Set.of(), null);
		final GroupedInterference.Key key = new GroupedInterference.Key(context, sources);
		return new LocationMoveInterference(key, representative, update);
	}

	private Term locationEquality(final TermVariable locationVariable, final int abstractLocation) {
		final var script = mManagedScript.getScript();
		return SmtUtils.binaryEquality(script, locationVariable,
				SmtUtils.constructIntValue(script, java.math.BigInteger.valueOf(abstractLocation)));
	}

	@Override
	public IInterferenceSet buildInterferenceSet(
			final Map<GroupedInterference.Key, Map<TranslatedEdgeInterference, GuardedUpdate>> updatesByGroup) {
		if (updatesByGroup.isEmpty()) {
			return null;
		}
		final List<GroupedInterference<GuardedUpdateGroup>> groupedInterferences = new ArrayList<>();
		updatesByGroup.forEach((key, updates) -> groupedInterferences
				.add(new GroupedInterference<>(key.context(), key.sourceLocations(), new GuardedUpdateGroup(updates))));
		return new GuardedUpdateInterference(groupedInterferences, mSourcesBeforeForkByThread, mManagedScript,
				mPredicateFactory);
	}

	private GuardedUpdate tryCreateUpdate(final TranslatedEdgeInterference edge, final IPredicate sharedPreState) {
		final Set<TermVariable> modified = modifiedTermVariablesOf(edge);
		if (modified.isEmpty() && edge.changedGlobals().isEmpty()) {
			return null;
		}
		final IPredicate relation = conjoin(sharedPreState, edge.transitionPredicate());
		if (InterferenceUtils.isNullOrFalse(relation)) {
			return null;
		}
		final IPredicate effect = mPostcondition.strongestPostcondition(mTruePredicate, relation);
		final IPredicate guard = GuardedUpdateUtils.extractGuard(relation, mPostcondition.getPrimedVariables(relation),
				mManagedScript, mPredicateFactory);
		if (guard != null && SmtUtils.isFalseLiteral(guard.getFormula())) {
			return null;
		}
		return new GuardedUpdate(guard, effect, modified);
	}

	private Set<TermVariable> modifiedTermVariablesOf(final TranslatedEdgeInterference edge) {
		final Set<TermVariable> modified = new HashSet<>();
		for (final IProgramVar changed : edge.changedGlobals()) {
			modified.add(changed.getTermVariable());
		}
		final IcfgLocation source = edge.source();
		final TermVariable interferingLoc = mTranslator.getLocationTermVariableOrNull(source.getProcedure());
		final boolean locationChanges =
				edge.forkedProcedureName() != null || !mTranslator.isLocationStutterStep(source, edge.target());
		if (interferingLoc != null && locationChanges) {
			modified.add(interferingLoc);
		}
		if (edge.forkedProcedureName() != null) {
			final TermVariable forkedLoc = mTranslator.getLocationTermVariableOrNull(edge.forkedProcedureName());
			if (forkedLoc != null) {
				modified.add(forkedLoc);
			}
		}
		return modified.isEmpty() ? Set.of() : Set.copyOf(modified);
	}
}
