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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.fixpoint;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;

/** Stores the exit invariants of threads that may be joined so we can compare them before and after an iteration. */
final class ThreadExitInvariantSnapshot {
	private final IDomain mDomain;
	private final Set<IcfgLocation> mExitLocations;
	private Map<IcfgLocation, IPredicate> mPreviousExitInvariants = Map.of();

	ThreadExitInvariantSnapshot(final IDomain domain, final Set<IcfgLocation> exitLocations) {
		mDomain = domain;
		mExitLocations = exitLocations;
	}

	void capture(final Map<IcfgLocation, IPredicate> locationInvariants) {
		if (mExitLocations.isEmpty()) {
			return;
		}
		mPreviousExitInvariants = new LinkedHashMap<>(mExitLocations.size() * 2);
		for (final IcfgLocation location : mExitLocations) {
			mPreviousExitInvariants.put(location, locationInvariants.get(location));
		}
	}

	boolean matches(final Map<IcfgLocation, IPredicate> locationInvariants) {
		for (final var entry : mPreviousExitInvariants.entrySet()) {
			final IPredicate before = entry.getValue();
			final IPredicate after = locationInvariants.get(entry.getKey());
			if (before == after) {
				continue;
			}
			if (before == null || after == null) {
				return false;
			}
			if (!mDomain.isSubsetEq(before, after).isTrueForAbstraction()
					|| !mDomain.isSubsetEq(after, before).isTrueForAbstraction()) {
				return false;
			}
		}
		return true;
	}
}
