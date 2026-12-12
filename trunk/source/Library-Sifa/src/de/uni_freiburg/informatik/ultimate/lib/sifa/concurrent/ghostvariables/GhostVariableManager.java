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

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Set;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ProgramVarUtils;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.PrimedDefaultIcfgSymbolTable;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Introduces a ghost variable for each thread procedure to track its abstract location. The value {@code -1} indicates
 * that no instance of the thread procedure has been forked yet.
 * <p>
 * If two or more instances of a thread procedure may be active at the same time, they may be at different locations. We
 * could introduce a separate ghost variable for each instance, but the number of instances may be unbounded. We
 * therefore omit the location constraints for such thread procedures.
 */
public class GhostVariableManager {

	private static final String LOCATION_VAR_PREFIX = "loc_";
	private static final int NOT_FORKED_LOCATION_ID = -1;

	private final ManagedScript mManagedScript;
	private final Map<IcfgLocation, Integer> mLocationIds;
	private final Map<String, IcfgLocation> mInitialLocations;
	private final Set<String> mProceduresWithMultipleInstances;
	private final Map<String, IProgramVar> mLocationVars = new HashMap<>();
	private Set<TermVariable> mCachedLocationTermVariables;

	private GhostVariableManager(final ManagedScript managedScript, final Map<IcfgLocation, Integer> locationIds,
			final Map<String, IcfgLocation> initialLocations, final Set<String> proceduresWithMultipleInstances) {
		mManagedScript = managedScript;
		mLocationIds = locationIds;
		mInitialLocations = initialLocations;
		mProceduresWithMultipleInstances = Set.copyOf(proceduresWithMultipleInstances);
	}

	public static GhostVariableManager create(final ManagedScript managedScript,
			final Map<IcfgLocation, Integer> locationIds, final Set<String> threadProcedureNames,
			final Map<String, IcfgLocation> initialLocations, final PrimedDefaultIcfgSymbolTable symbolTable,
			final Set<String> proceduresWithMultipleInstances) {
		final GhostVariableManager manager =
				new GhostVariableManager(managedScript, locationIds, initialLocations, proceduresWithMultipleInstances);
		managedScript.lock(manager);
		try {
			manager.initializeLocationVariables(threadProcedureNames, symbolTable);
		} finally {
			managedScript.unlock(manager);
		}
		return manager;
	}

	private void initializeLocationVariables(final Set<String> threadProcedureNames,
			final PrimedDefaultIcfgSymbolTable symbolTable) {
		final Sort intSort = SmtSortUtils.getIntSort(mManagedScript.getScript());
		for (final String threadProcedureName : threadProcedureNames) {
			final String name = LOCATION_VAR_PREFIX + threadProcedureName;
			final IProgramVar locVar =
					ProgramVarUtils.constructGlobalProgramVarPair(name, intSort, mManagedScript, this);
			mLocationVars.put(threadProcedureName, locVar);
			symbolTable.registerGhostVariable(locVar);
		}
	}

	public TermVariable getLocationTermVariable(final String threadProcedureName) {
		final IProgramVar var = mLocationVars.get(threadProcedureName);
		return var != null ? var.getTermVariable() : null;
	}

	public Set<TermVariable> getLocationTermVariables() {
		if (mCachedLocationTermVariables == null) {
			final Set<TermVariable> all = new HashSet<>();
			mLocationVars.values().forEach(v -> all.add(v.getTermVariable()));
			mCachedLocationTermVariables = Collections.unmodifiableSet(all);
		}
		return mCachedLocationTermVariables;
	}

	public Map<String, TermVariable> getLocationTermVariablesByThread() {
		return mLocationVars.entrySet().stream()
				.collect(Collectors.toUnmodifiableMap(Entry::getKey, entry -> entry.getValue().getTermVariable()));
	}

	public Term createLocationConstraint(final String threadProcedureName, final IcfgLocation location) {
		if (!tracksLocation(threadProcedureName)) {
			return mManagedScript.getScript().term("true");
		}
		return createLocationEquality(mLocationVars.get(threadProcedureName).getTermVariable(), location);
	}

	public Term createPrimedLocationConstraint(final String threadProcedureName, final IcfgLocation targetLocation,
			final PrimedDefaultIcfgSymbolTable symbolTable) {
		if (!tracksLocation(threadProcedureName)) {
			return mManagedScript.getScript().term("true");
		}
		final TermVariable primedTv = symbolTable.getPrimedVar(mLocationVars.get(threadProcedureName));
		return createLocationEquality(primedTv, targetLocation);
	}

	public Term createNotForkedConstraint(final String threadProcedureName) {
		if (!tracksLocation(threadProcedureName)) {
			return mManagedScript.getScript().term("true");
		}
		final Script script = mManagedScript.getScript();
		return SmtUtils.binaryEquality(script, mLocationVars.get(threadProcedureName).getTermVariable(),
				script.numeral(BigInteger.valueOf(NOT_FORKED_LOCATION_ID)));
	}

	public Term createInitialLocationState(final String mainProcedureName) {
		final Script script = mManagedScript.getScript();
		final List<Term> conjuncts = new ArrayList<>();
		for (final Entry<String, IProgramVar> entry : mLocationVars.entrySet()) {
			if (!tracksLocation(entry.getKey())) {
				continue;
			}
			final int locId;
			if (entry.getKey().equals(mainProcedureName)) {
				locId = getAbstractLocation(mInitialLocations.get(entry.getKey()));
			} else {
				locId = NOT_FORKED_LOCATION_ID;
			}
			final Term locTerm = script.numeral(BigInteger.valueOf(locId));
			conjuncts.add(SmtUtils.binaryEquality(script, entry.getValue().getTermVariable(), locTerm));
		}
		return SmtUtils.and(script, conjuncts);
	}

	public IcfgLocation getInitialLocation(final String threadProcedureName) {
		return mInitialLocations.get(threadProcedureName);
	}

	private Term createLocationEquality(final TermVariable locVar, final IcfgLocation location) {
		final int abstractLoc = getAbstractLocation(location);
		final Script script = mManagedScript.getScript();
		return SmtUtils.binaryEquality(script, locVar, script.numeral(BigInteger.valueOf(abstractLoc)));
	}

	public boolean hasSameAbstractLocation(final IcfgLocation first, final IcfgLocation second) {
		return getAbstractLocation(first) == getAbstractLocation(second);
	}

	private int getAbstractLocation(final IcfgLocation location) {
		final Integer id = mLocationIds.get(location);
		if (id == null) {
			throw new IllegalStateException("Unknown ICFG location: " + location);
		}
		return id;
	}

	public Integer getAbstractLocationIdOrNull(final IcfgLocation location) {
		return mLocationIds.get(location);
	}

	public boolean tracksLocation(final String threadProcedureName) {
		return mLocationVars.containsKey(threadProcedureName)
				&& !mProceduresWithMultipleInstances.contains(threadProcedureName);
	}
}
