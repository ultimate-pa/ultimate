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

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.BasicPredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterference;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.TranslatedEdgeInterference;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.statistics.SifaStats;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Represents an interference step by a guard, the set of modified global variables and a precomputed effect. We conjoin
 * the guard with the current state and discard the step if the conjunction is unsatisfiable. Otherwise, we forget the
 * old values of the modified variables and conjoin the remaining formula with the effect.
 */
public final class GuardedUpdateInterference
		extends GroupedInterferenceSet<GuardedUpdateInterference.GuardedUpdateGroup> {

	public record GuardedUpdateGroup(Map<TranslatedEdgeInterference, GuardedUpdate> updatesByEdge) {
		public GuardedUpdateGroup {
			updatesByEdge = Collections.unmodifiableMap(new LinkedHashMap<>(updatesByEdge));
		}

		public Collection<GuardedUpdate> updates() {
			return updatesByEdge.values();
		}
	}

	private final ManagedScript mManagedScript;
	private final BasicPredicateFactory mPredicateFactory;
	private final IPredicate mFalsePredicate;

	public GuardedUpdateInterference(final Collection<GroupedInterference<GuardedUpdateGroup>> groupedInterferences,
			final Map<String, Set<IcfgLocation>> sourcesBeforeForkByThread, final ManagedScript managedScript,
			final BasicPredicateFactory predicateFactory) {
		super(groupedInterferences, sourcesBeforeForkByThread);
		mManagedScript = managedScript;
		mPredicateFactory = predicateFactory;
		mFalsePredicate = predicateFactory.newPredicate(managedScript.getScript().term("false"));
	}

	@Override
	public IPredicate closeUnderInterference(final IPredicate state, final String analyzedProcedureName,
			final Set<String> activeProcedureNames, final Set<IProgramVar> analyzedThreadLockset, final IDomain domain,
			final int wideningThreshold, final SifaStats stats) {
		if (isEmpty() || SmtUtils.isTrueLiteral(state.getFormula()) || SmtUtils.isFalseLiteral(state.getFormula())) {
			return state;
		}
		final List<GroupedInterference<GuardedUpdateGroup>> applicable =
				selectApplicableGroups(analyzedProcedureName, activeProcedureNames, analyzedThreadLockset, stats);
		if (applicable.isEmpty()) {
			return state;
		}
		return computeClosure(state, applicable,
				(frontier, group) -> applyGroupToFrontier(frontier, group.mergedInterference(), domain), domain,
				wideningThreshold, stats);
	}

	private IPredicate applyGroupToFrontier(final IPredicate frontier, final GuardedUpdateGroup groupedInterference,
			final IDomain domain) {
		IPredicate result = null;
		for (final GuardedUpdate update : groupedInterference.updates()) {
			final IPredicate post = applyUpdate(frontier, update);
			if (!SmtUtils.isFalseLiteral(post.getFormula())) {
				result = result == null ? post : domain.join(result, post);
			}
		}
		return result == null ? mFalsePredicate : result;
	}

	@Override
	protected GuardedUpdateGroup widenInterference(final GuardedUpdateGroup left, final GuardedUpdateGroup right,
			final IDomain domain) {
		final LinkedHashMap<TranslatedEdgeInterference, GuardedUpdate> widened =
				new LinkedHashMap<>(left.updatesByEdge());
		right.updatesByEdge().forEach((edge, rightUpdate) -> widened.merge(edge, rightUpdate,
				(leftUpdate, ignored) -> widen(leftUpdate, rightUpdate, domain)));
		return new GuardedUpdateGroup(widened);
	}

	@Override
	protected boolean isBottomInterference(final GuardedUpdateGroup group) {
		return group.updates().stream().allMatch(GuardedUpdate::hasFalseEffect);
	}

	@Override
	protected boolean isInterferenceSubsumedBy(final GuardedUpdateGroup left, final GuardedUpdateGroup right,
			final IDomain domain) {
		for (final Entry<TranslatedEdgeInterference, GuardedUpdate> entry : left.updatesByEdge().entrySet()) {
			final GuardedUpdate rightUpdate = right.updatesByEdge().get(entry.getKey());
			if (rightUpdate == null || !isUpdateSubsumedBy(entry.getValue(), rightUpdate, domain)) {
				return false;
			}
		}
		return true;
	}

	@Override
	protected GroupedInterferenceSet<GuardedUpdateGroup>
			withGroupedInterferences(final Collection<GroupedInterference<GuardedUpdateGroup>> groupedInterferences) {
		return new GuardedUpdateInterference(groupedInterferences, mSourcesBeforeForkByThread, mManagedScript,
				mPredicateFactory);
	}

	private static boolean isUpdateSubsumedBy(final GuardedUpdate left, final GuardedUpdate right,
			final IDomain domain) {
		if (!domain.isSubsetEq(left.effect(), right.effect()).isTrueForAbstraction()
				|| left.hasGuard() != right.hasGuard()) {
			return false;
		}
		return !left.hasGuard() || domain.isSubsetEq(left.guard(), right.guard()).isTrueForAbstraction();
	}

	private static GuardedUpdate widen(final GuardedUpdate left, final GuardedUpdate right, final IDomain domain) {
		return new GuardedUpdate(widenGuards(left, right, domain), widenEffects(left, right, domain),
				mergeModifiedGlobals(left, right));
	}

	private static IPredicate widenGuards(final GuardedUpdate left, final GuardedUpdate right, final IDomain domain) {
		if (!left.hasGuard() || !right.hasGuard()) {
			return null;
		}
		if (SmtUtils.isFalseLiteral(left.guard().getFormula())) {
			return right.guard();
		}
		if (SmtUtils.isFalseLiteral(right.guard().getFormula())) {
			return left.guard();
		}
		return domain.widen(left.guard(), right.guard());
	}

	private static IPredicate widenEffects(final GuardedUpdate left, final GuardedUpdate right, final IDomain domain) {
		if (left.hasFalseEffect()) {
			return right.effect();
		}
		if (right.hasFalseEffect()) {
			return left.effect();
		}
		return domain.widen(left.effect(), right.effect());
	}

	private IPredicate applyUpdate(final IPredicate state, final GuardedUpdate update) {
		if (update.hasFalseEffect()) {
			return mFalsePredicate;
		}

		final Script script = mManagedScript.getScript();
		final ArrayList<Term> results = new ArrayList<>();
		for (final Term stateDisjunct : SmtUtils.getDisjuncts(state.getFormula())) {
			if (!update.hasGuard()) {
				addOverwriteResult(results, stateDisjunct, null, update, script);
				continue;
			}
			for (final Term guardDisjunct : update.guardDisjuncts()) {
				addOverwriteResult(results, stateDisjunct, guardDisjunct, update, script);
			}
		}
		if (results.isEmpty()) {
			return mFalsePredicate;
		}
		return mPredicateFactory.newPredicate(results.size() == 1 ? results.get(0) : SmtUtils.or(script, results));
	}

	private static void addOverwriteResult(final ArrayList<Term> results, final Term state, final Term guard,
			final GuardedUpdate update, final Script script) {
		// If the guard requires "x == 0" and the update sets x to 1, we have to check the guard before
		// forgetting the old value of x. Otherwise the update could also be applied when "x == 2".
		final Term guardedState =
				guard == null ? state : SmtUtils.andWithExtendedLocalSimplification(script, state, guard);
		if (SmtUtils.isFalseLiteral(guardedState) || SmtUtils.checkSatTerm(script, guardedState) == LBool.UNSAT) {
			return;
		}
		final Term projected = update.modifiedGlobals().isEmpty() ? guardedState
				: removeConjunctsWithModifiedVariables(guardedState, update.modifiedGlobals(), script);
		results.add(SmtUtils.and(script, projected, update.effect().getFormula()));
	}

	private static Term removeConjunctsWithModifiedVariables(final Term formula,
			final Set<TermVariable> modifiedVariables, final Script script) {
		final Term[] conjuncts = SmtUtils.getConjuncts(formula);
		final Term[] kept = Stream.of(conjuncts)
				.filter(conjunct -> Stream.of(conjunct.getFreeVars()).noneMatch(modifiedVariables::contains))
				.toArray(Term[]::new);
		return kept.length == conjuncts.length ? formula
				: kept.length == 0 ? script.term("true") : kept.length == 1 ? kept[0] : SmtUtils.and(script, kept);
	}

	private static Set<TermVariable> mergeModifiedGlobals(final GuardedUpdate left, final GuardedUpdate right) {
		return Stream.concat(left.modifiedGlobals().stream(), right.modifiedGlobals().stream())
				.collect(Collectors.toUnmodifiableSet());
	}
}
