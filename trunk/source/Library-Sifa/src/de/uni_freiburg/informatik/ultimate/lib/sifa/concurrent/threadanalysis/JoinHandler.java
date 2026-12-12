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

import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgJoinTransitionThreadCurrent;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.SymbolicTools;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostLocationStateUpdater;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables.GhostVariableManager;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.InterferenceUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.RelationalPredicateUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.threadactivity.ThreadActivityPreanalysis;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * A join can only succeed once the joined thread has reached its exit location. If we can uniquely identify the joined
 * thread, we use its exit invariant to refine the post-state of the join.
 */
final class JoinHandler {

	private final SymbolicTools mTools;
	private final IUltimateServiceProvider mServices;
	private final IIcfg<IcfgLocation> mIcfg;
	private final GhostVariableManager mGhostVariables;
	private final GhostLocationStateUpdater mLocationStateUpdater;
	private final ThreadActivityPreanalysis mActivityPreanalysis;
	private final Map<String, Set<TermVariable>> mGhostVarsToProjectCache = new HashMap<>();
	private final IdentityHashMap<IIcfgJoinTransitionThreadCurrent<?>, Set<TermVariable>> mAssignedVarsCache =
			new IdentityHashMap<>();
	private final IdentityHashMap<IIcfgJoinTransitionThreadCurrent<?>, Set<TermVariable>> mAssignedGlobalVarsCache =
			new IdentityHashMap<>();

	JoinHandler(final SymbolicTools tools, final IUltimateServiceProvider services, final IIcfg<IcfgLocation> icfg,
			final GhostVariableManager ghostVariables, final GhostLocationStateUpdater locationStateUpdater,
			final ThreadActivityPreanalysis activityPreanalysis) {
		mTools = tools;
		mServices = services;
		mIcfg = icfg;
		mGhostVariables = ghostVariables;
		mLocationStateUpdater = locationStateUpdater;
		mActivityPreanalysis = activityPreanalysis;
	}

	IPredicate refineWithJoinedThreadExitState(final IPredicate state, final IIcfgTransition<IcfgLocation> transition,
			final Map<IcfgLocation, IPredicate> locationInvariants) {
		if (!(transition instanceof final IIcfgJoinTransitionThreadCurrent<?> join)) {
			return state;
		}
		final String joinedProcedureName =
				mActivityPreanalysis.getJoinedProcedureName((IIcfgJoinTransitionThreadCurrent<IcfgLocation>) join);
		if (joinedProcedureName == null) {
			return state;
		}
		final IcfgLocation exitLoc = mIcfg.getProcedureExitNodes().get(joinedProcedureName);
		if (exitLoc == null) {
			return state;
		}
		final IPredicate sharedExit = sharedExitInvariant(locationInvariants, exitLoc, joinedProcedureName, join);
		if (sharedExit == null) {
			return state;
		}
		return intersectWithExitInvariant(state, joinedProcedureName, exitLoc, sharedExit);
	}

	private IPredicate sharedExitInvariant(final Map<IcfgLocation, IPredicate> locationInvariants,
			final IcfgLocation exitLoc, final String joinedProcedureName,
			final IIcfgJoinTransitionThreadCurrent<?> join) {
		final IPredicate exitInvariant = locationInvariants.get(exitLoc);
		if (exitInvariant == null || isBooleanLiteral(exitInvariant)) {
			return null;
		}
		final IPredicate projected = projectToGlobalVars(exitInvariant, joinedProcedureName, join);
		return SmtUtils.isFalseLiteral(projected.getFormula()) ? null : projected;
	}

	private static boolean isBooleanLiteral(final IPredicate pred) {
		return SmtUtils.isTrueLiteral(pred.getFormula()) || SmtUtils.isFalseLiteral(pred.getFormula());
	}

	private IPredicate projectToGlobalVars(final IPredicate state, final String joinedProcedureName,
			final IIcfgJoinTransitionThreadCurrent<?> join) {
		final Set<TermVariable> varsToProject = new HashSet<>(ghostLocVarsToProject(joinedProcedureName));
		// Consider "join 1 assign result;", where result is a global variable. The assignment happens when the join
		// is executed. The exit invariant of the joined thread therefore describes the value of result before the
		// assignment. We must project result out of the exit invariant before using it to refine the post-state.
		varsToProject.addAll(collectAssignedGlobalTermVars(join));
		return InterferenceUtils.projectToGlobalState(state, varsToProject, mServices, mTools.getManagedScript(),
				mTools::predicate);
	}

	private Set<TermVariable> ghostLocVarsToProject(final String joinedProcedureName) {
		if (mGhostVariables == null) {
			return Set.of();
		}
		return mGhostVarsToProjectCache.computeIfAbsent(joinedProcedureName, k -> {
			final Set<TermVariable> extra = new HashSet<>(mGhostVariables.getLocationTermVariables());
			extra.remove(mGhostVariables.getLocationTermVariable(k));
			return Set.copyOf(extra);
		});
	}

	private IPredicate intersectWithExitInvariant(final IPredicate state, final String joinedProcedureName,
			final IcfgLocation exitLoc, final IPredicate sharedExit) {
		final IPredicate atExit = mLocationStateUpdater.updateLocation(state, joinedProcedureName, exitLoc);
		final Term exitFormula = sharedExit.getFormula();
		return mTools.predicate(SmtUtils.and(mTools.getScript(), atExit.getFormula(), exitFormula));
	}

	/**
	 * The transformula of a join does not encode the assignment of return values. For example, if {@code result == 0}
	 * holds before {@code join 1 assign result;}, the strongest postcondition would still imply {@code result == 0},
	 * regardless of the actual return value. We therefore forget the values of all variables assigned by the join.
	 */
	IPredicate projectJoinAssignedVars(final IPredicate state, final IIcfgTransition<IcfgLocation> transition) {
		if (!(transition instanceof final IIcfgJoinTransitionThreadCurrent<?> join) || isBooleanLiteral(state)) {
			return state;
		}
		final Set<TermVariable> assigned = collectAssignedTermVars(join);
		return assigned.isEmpty() ? state
				: mTools.predicate(RelationalPredicateUtils.existentiallyProject(state.getFormula(), assigned,
						mServices, mTools.getManagedScript()));
	}

	private Set<TermVariable> collectAssignedTermVars(final IIcfgJoinTransitionThreadCurrent<?> join) {
		return mAssignedVarsCache.computeIfAbsent(join, k -> k.getJoinSmtArguments().getAssignmentLhs().stream()
				.filter(Objects::nonNull).map(IProgramVar::getTermVariable).collect(Collectors.toUnmodifiableSet()));
	}

	private Set<TermVariable> collectAssignedGlobalTermVars(final IIcfgJoinTransitionThreadCurrent<?> join) {
		return mAssignedGlobalVarsCache.computeIfAbsent(join,
				k -> k.getJoinSmtArguments().getAssignmentLhs().stream().filter(Objects::nonNull)
						.filter(IProgramVar::isGlobal).map(IProgramVar::getTermVariable)
						.collect(Collectors.toUnmodifiableSet()));
	}

}
