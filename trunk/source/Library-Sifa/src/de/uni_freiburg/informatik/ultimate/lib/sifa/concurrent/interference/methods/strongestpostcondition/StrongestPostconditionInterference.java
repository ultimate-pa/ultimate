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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.methods.strongestpostcondition;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterference;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceGrouping.AbstractLocationPair;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.RelationalPredicatePostcondition;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.RelationalPredicatePostcondition.PreparedRelation;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.statistics.SifaStats;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Represents an interference step as a relation between the values of the global variables before and after the step.
 * We apply the step by computing the strongest postcondition of the current state with respect to this relation. For
 * example, applying {@code x' == x + 1} to {@code x == 2} yields {@code x == 3}.
 */
public final class StrongestPostconditionInterference
		extends GroupedInterferenceSet<StrongestPostconditionInterference.RelationalInterference> {

	public record RelationalInterference(IPredicate relation, PreparedRelation preparedRelation,
			IPredicate unconditionalPostState) {
	}

	private final RelationalPredicatePostcondition mPostcondition;
	private final boolean mIsWidened;
	private final IdentityHashMap<PreparedRelation, IdentityHashMap<Term, IPredicate>> mStrongestPostconditionCache =
			new IdentityHashMap<>();

	public StrongestPostconditionInterference(
			final Collection<GroupedInterference<RelationalInterference>> groupedInterferences,
			final Map<String, Set<IcfgLocation>> sourcesBeforeForkByThread,
			final RelationalPredicatePostcondition postcondition) {
		this(groupedInterferences, sourcesBeforeForkByThread, postcondition, false);
	}

	private StrongestPostconditionInterference(
			final Collection<GroupedInterference<RelationalInterference>> groupedInterferences,
			final Map<String, Set<IcfgLocation>> sourcesBeforeForkByThread,
			final RelationalPredicatePostcondition postcondition, final boolean isWidened) {
		super(groupedInterferences, sourcesBeforeForkByThread);
		mPostcondition = postcondition;
		mIsWidened = isWidened;
	}

	@Override
	public IPredicate closeUnderInterference(final IPredicate state, final String analyzedProcedureName,
			final Set<String> activeProcedureNames, final Set<IProgramVar> analyzedThreadLockset, final IDomain domain,
			final int wideningThreshold, final SifaStats stats) {
		if (isEmpty() || SmtUtils.isTrueLiteral(state.getFormula()) || SmtUtils.isFalseLiteral(state.getFormula())) {
			return state;
		}
		final List<GroupedInterference<RelationalInterference>> applicable =
				selectApplicableGroups(analyzedProcedureName, activeProcedureNames, analyzedThreadLockset, stats);
		if (applicable.isEmpty()) {
			return state;
		}
		// Steps with the same abstract source and target locations may have different must-locksets.
		// We therefore apply the lockset filter before merging the groups.
		final List<RelationalInterference> merged = mergeByLocationPair(applicable, domain);
		final Set<RelationalInterference> fallbackApplied =
				mIsWidened ? Collections.newSetFromMap(new IdentityHashMap<>()) : Set.of();
		return computeClosure(state, merged,
				(frontier, step) -> applyInterferenceToState(frontier, step, fallbackApplied), domain,
				wideningThreshold, stats);
	}

	private record LocationPairKey(String threadProcedureName, AbstractLocationPair pair) {
	}

	private List<RelationalInterference> mergeByLocationPair(
			final List<GroupedInterference<RelationalInterference>> applicable, final IDomain domain) {
		final Map<LocationPairKey, RelationalInterference> byPair = new LinkedHashMap<>();
		for (final GroupedInterference<RelationalInterference> group : applicable) {
			final LocationPairKey pairKey =
					new LocationPairKey(group.context().threadProcedureName(), group.context().abstractLocations());
			byPair.merge(pairKey, group.mergedInterference(), (a, b) -> joinRelationalInterferences(a, b, domain));
		}
		return new ArrayList<>(byPair.values());
	}

	private RelationalInterference joinRelationalInterferences(final RelationalInterference left,
			final RelationalInterference right, final IDomain domain) {
		final IPredicate joinedRelation = domain.join(left.relation(), right.relation());
		final IPredicate joinedPostState = domain.join(left.unconditionalPostState(), right.unconditionalPostState());
		return new RelationalInterference(joinedRelation, mPostcondition.prepareRelation(joinedRelation),
				joinedPostState);
	}

	private IPredicate applyInterferenceToState(final IPredicate frontier, final RelationalInterference interference,
			final Set<RelationalInterference> fallbackApplied) {
		final PreparedRelation prepared = interference.preparedRelation();
		final IPredicate sp = mStrongestPostconditionCache.computeIfAbsent(prepared, k -> new IdentityHashMap<>())
				.computeIfAbsent(frontier.getFormula(), k -> mPostcondition.strongestPostcondition(frontier, prepared));
		// If a step yields no successor after widening, we use its unconditional post-state.
		// This post-state is the same in every iteration, so we only add it once per step.
		if (mIsWidened && SmtUtils.isFalseLiteral(sp.getFormula()) && fallbackApplied.add(interference)) {
			return interference.unconditionalPostState();
		}
		return sp;
	}

	@Override
	protected RelationalInterference widenInterference(final RelationalInterference left,
			final RelationalInterference right, final IDomain domain) {
		final IPredicate widenedRelation = domain.widen(left.relation(), right.relation());
		final IPredicate widenedPostState = domain.widen(left.unconditionalPostState(), right.unconditionalPostState());
		return new RelationalInterference(widenedRelation, mPostcondition.prepareRelation(widenedRelation),
				widenedPostState);
	}

	@Override
	protected boolean isBottomInterference(final RelationalInterference interference) {
		return SmtUtils.isFalseLiteral(interference.relation().getFormula());
	}

	@Override
	protected boolean isInterferenceSubsumedBy(final RelationalInterference left, final RelationalInterference right,
			final IDomain domain) {
		return domain.isSubsetEq(left.relation(), right.relation()).isTrueForAbstraction();
	}

	@Override
	protected GroupedInterferenceSet<RelationalInterference> withGroupedInterferences(
			final Collection<GroupedInterference<RelationalInterference>> groupedInterferences) {
		return new StrongestPostconditionInterference(groupedInterferences, mSourcesBeforeForkByThread, mPostcondition,
				true);
	}
}
