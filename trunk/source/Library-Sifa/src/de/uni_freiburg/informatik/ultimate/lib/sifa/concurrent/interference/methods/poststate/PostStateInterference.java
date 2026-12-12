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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.methods.poststate;

import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterference;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.statistics.SifaStats;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;

/**
 * Represents an interference step by the possible values of the global variables after the step. We join these
 * post-states with the current state. Since the post-states do not depend on the current state, we only need to join
 * each of them once.
 */
public final class PostStateInterference extends GroupedInterferenceSet<IPredicate> {

	public PostStateInterference(final Collection<GroupedInterference<IPredicate>> groupedInterferences,
			final Map<String, Set<IcfgLocation>> sourcesBeforeForkByThread) {
		super(groupedInterferences, sourcesBeforeForkByThread);
	}

	@Override
	public IPredicate closeUnderInterference(final IPredicate state, final String analyzedProcedureName,
			final Set<String> activeProcedureNames, final Set<IProgramVar> analyzedThreadLockset, final IDomain domain,
			final int wideningThreshold, final SifaStats stats) {
		final List<GroupedInterference<IPredicate>> applicable =
				selectApplicableGroups(analyzedProcedureName, activeProcedureNames, analyzedThreadLockset, stats);
		if (applicable.isEmpty()) {
			return state;
		}
		IPredicate result = state;
		for (final GroupedInterference<IPredicate> group : applicable) {
			result = domain.join(result, group.mergedInterference());
		}
		return result;
	}

	@Override
	protected IPredicate widenInterference(final IPredicate left, final IPredicate right, final IDomain domain) {
		return domain.widen(left, right);
	}

	@Override
	protected boolean isBottomInterference(final IPredicate interference) {
		return SmtUtils.isFalseLiteral(interference.getFormula());
	}

	@Override
	protected boolean isInterferenceSubsumedBy(final IPredicate left, final IPredicate right, final IDomain domain) {
		return domain.isSubsetEq(left, right).isTrueForAbstraction();
	}

	@Override
	protected GroupedInterferenceSet<IPredicate>
			withGroupedInterferences(final Collection<GroupedInterference<IPredicate>> groupedInterferences) {
		return new PostStateInterference(groupedInterferences, mSourcesBeforeForkByThread);
	}
}
