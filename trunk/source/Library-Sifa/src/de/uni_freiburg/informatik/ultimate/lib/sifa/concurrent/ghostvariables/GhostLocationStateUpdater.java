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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.ghostvariables;

import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.BasicPredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.RelationalPredicateUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

public final class GhostLocationStateUpdater {

	private final IUltimateServiceProvider mServices;
	private final ManagedScript mManagedScript;
	private final BasicPredicateFactory mPredicateFactory;
	private final GhostVariableManager mGhostVariables;
	private final Map<String, IdentityHashMap<Term, Term>> mProjectionCache = new HashMap<>();

	public GhostLocationStateUpdater(final IUltimateServiceProvider services, final ManagedScript managedScript,
			final BasicPredicateFactory predicateFactory, final GhostVariableManager ghostVariables) {
		mServices = services;
		mManagedScript = managedScript;
		mPredicateFactory = predicateFactory;
		mGhostVariables = ghostVariables;
	}

	public boolean isEnabled() {
		return mGhostVariables != null;
	}

	public IPredicate updateLocation(final IPredicate postState, final String threadProcedureName,
			final IcfgLocation targetLocation) {
		if (!isEnabled() || !mGhostVariables.tracksLocation(threadProcedureName)
				|| SmtUtils.isFalseLiteral(postState.getFormula())) {
			return postState;
		}

		final Term locationConstraint = mGhostVariables.createLocationConstraint(threadProcedureName, targetLocation);
		if (SmtUtils.isTrueLiteral(postState.getFormula())) {
			return mPredicateFactory.newPredicate(locationConstraint);
		}

		// Suppose worker moves from abstract location 1 to 2. Simply adding "loc_worker == 2" to a state
		// containing "loc_worker == 1" would result in a contradiction. We therefore project out the old
		// value of loc_worker first.
		final TermVariable locationVariable = mGhostVariables.getLocationTermVariable(threadProcedureName);
		final Term stateTerm = postState.getFormula();
		final Term projected = mProjectionCache.computeIfAbsent(threadProcedureName, k -> new IdentityHashMap<>())
				.computeIfAbsent(stateTerm, k -> RelationalPredicateUtils.existentiallyProject(k,
						Set.of(locationVariable), mServices, mManagedScript));
		final Term combined = SmtUtils.and(mManagedScript.getScript(), projected, locationConstraint);
		return mPredicateFactory.newPredicate(combined);
	}
}
