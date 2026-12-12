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

import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.IInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;

/**
 * Stores the set of interferences used in the current iteration of {@link ThreadModularFixpoint}. If the current set
 * does not subsume the newly extracted set, we replace it with the newly extracted set. Once we reach the widening
 * threshold, we widen the two sets instead.
 */
final class InterferenceIterationState {
	private final IDomain mDomain;
	private final int mWideningThreshold;
	private IInterferenceSet mCurrent;

	InterferenceIterationState(final IDomain domain, final int wideningThreshold) {
		mDomain = domain;
		mWideningThreshold = wideningThreshold;
	}

	IInterferenceSet current() {
		return mCurrent;
	}

	boolean subsumes(final IInterferenceSet extracted) {
		if (extracted == null) {
			return true;
		}
		return mCurrent != null && extracted.isSubsumedBy(mCurrent, mDomain);
	}

	void update(final IInterferenceSet extracted, final int iteration) {
		if (mCurrent == null || iteration < mWideningThreshold) {
			mCurrent = extracted;
		} else {
			mCurrent = mCurrent.widen(extracted, mDomain);
		}
	}
}
