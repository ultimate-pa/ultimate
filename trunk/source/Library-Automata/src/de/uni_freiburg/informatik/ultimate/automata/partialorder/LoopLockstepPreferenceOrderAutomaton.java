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

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.LockstepPreferenceOrderAutomaton.LockstepState;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;

public class LoopLockstepPreferenceOrderAutomaton<L extends IIcfgTransition<?>>
		implements IPreferenceOrderAutomaton<L, LockstepState> {

	private final Set<? extends IcfgLocation> mLoopHeads;
	private final VpAlphabet<L> mAlphabet;
	private final Map<String, Integer> mThreadIndices;
	private final int mNumberOfThreads;
	private final LockstepState mInitialState;
	private final IDfsOrder<L, LockstepState> mOrder;

	// This class requires loopHeads as an input but is in return independent from the icfg and doesn't have to
	// construct a wrapper automaton
	public LoopLockstepPreferenceOrderAutomaton(final Set<IcfgLocation> loopHeads, final List<String> threads,
			final VpAlphabet<L> alphabet) {

		mLoopHeads = loopHeads;
		if (threads.isEmpty()) {
			throw new IllegalArgumentException("Thread list must not be empty");
		}
		final Map<String, Integer> indices = new HashMap<>();
		for (int i = 0; i < threads.size(); ++i) {
			if (indices.put(threads.get(i), i) != null) {
				throw new IllegalArgumentException("Thread list contains duplicates");
			}
		}
		mThreadIndices = indices;
		mAlphabet = alphabet;
		mNumberOfThreads = mThreadIndices.size();
		// I choose the first thread as the most preferred instead of computing the lexicographically smallest
		mInitialState = new LockstepState(0);
		mOrder = new LockstepPreferenceOrder<>(mThreadIndices);
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, LockstepState>> internalSuccessors(final LockstepState state,
			final L letter) {

		// preferences remain the same if no loop head is reached
		if (!mLoopHeads.contains(letter.getTarget())) {
			return Set.of(new OutgoingInternalTransition<>(letter, state));
		}

		// otherwise the preference goes over to the next thread
		final String thread = letter.getTarget().getProcedure();
		final Integer threadIndex = mThreadIndices.get(thread);

		if (threadIndex == null) {
			throw new IllegalStateException("Unknown thread: " + thread);
		}

		final LockstepState succ = new LockstepState((threadIndex + 1) % mNumberOfThreads);

		return Set.of(new OutgoingInternalTransition<>(letter, succ));
	}

	@Override
	public Iterable<OutgoingCallTransition<L, LockstepState>> callSuccessors(final LockstepState state,
			final L letter) {
		// not supported
		return null;
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, LockstepState>> returnSuccessors(final LockstepState state,
			final LockstepState hier, final L letter) {
		// not supported
		return null;
	}

	@Override
	public VpAlphabet<L> getVpAlphabet() {
		return mAlphabet;
	}

	@Override
	public LockstepState getEmptyStackState() {
		throw new UnsupportedOperationException("Call and return transitions are not supported");
	}

	@Override
	public Iterable<LockstepState> getInitialStates() {
		return Set.of(mInitialState);
	}

	@Override
	public boolean isInitial(final LockstepState state) {
		return state.equals(mInitialState);
	}

	@Override
	public boolean isFinal(final LockstepState state) {
		return state.preferredThread() >= 0 && state.preferredThread() < mNumberOfThreads;
	}

	@Override
	public int size() {
		return mNumberOfThreads;
	}

	@Override
	public String sizeInformation() {
		return "has " + size() + " states";
	}

	@Override
	public IDfsOrder<L, LockstepState> getOrder() {
		return mOrder;
	}
}
