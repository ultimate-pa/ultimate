/*
 * Copyright (C) 2026 Marcel Ebbinghaus
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Automata Library.
 *
 * The ULTIMATE Automata Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Automata Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Automata Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Automata Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Automata Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.automata.partialorder;

import java.util.Comparator;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.automata.partialorder.LockstepPreferenceOrderAutomaton.LockstepState;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;

public class LockstepPreferenceOrder<L extends IAction> implements IDfsOrder<L, LockstepState> {

	private final Map<String, Integer> mThreadIndices;
	private final Comparator<L> mFallback;

	public LockstepPreferenceOrder(final Map<String, Integer> threadIndices) {
		mThreadIndices = threadIndices;
		// Fallback is the same as mDefaultComparator in BetterLockstepOrder
		mFallback = Comparator.comparing(L::getPrecedingProcedure).thenComparingInt(Object::hashCode);
	}

	@Override
	public Comparator<L> getOrder(final LockstepState state) {
		final int preferredIndex = state.preferredThread();
		if (preferredIndex < 0 || preferredIndex >= mThreadIndices.size()) {
			throw new IllegalArgumentException("Invalid lockstep state: " + state);
		}

		return (x, y) -> {
			final int xRank = getRank(x, preferredIndex);
			final int yRank = getRank(y, preferredIndex);

			if (xRank != yRank) {
				return Integer.compare(xRank, yRank);
			}

			return mFallback.compare(x, y);
		};
	}

	private int getRank(final L letter, final int preferredIndex) {
		final Integer threadIndex = mThreadIndices.get(letter.getPrecedingProcedure());

		// unknown threads always have the lowest priority
		if (threadIndex == null) {
			return mThreadIndices.size();
		}

		return (threadIndex - preferredIndex + mThreadIndices.size()) % mThreadIndices.size();
	}

	@Override
	public boolean isPositional() {
		return true;
	}
}