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

import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;

public class DefaultPreferenceOrderAutomaton<L> implements IPreferenceOrderAutomaton<L, Boolean> {

	private final IDfsOrder<L, Boolean> mOrder;
	private final VpAlphabet<L> mAlphabet;
	private static final Boolean mState = Boolean.TRUE;

	public DefaultPreferenceOrderAutomaton(final IDfsOrder<L, Boolean> order, final VpAlphabet<L> alphabet) {
		mOrder = order;
		mAlphabet = alphabet;
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, Boolean>> internalSuccessors(final Boolean state, final L letter) {
		if (!state.equals(mState)) {
			return Set.of();
		}
		return Set.of(new OutgoingInternalTransition<>(letter, mState));
	}

	@Override
	public Iterable<OutgoingCallTransition<L, Boolean>> callSuccessors(final Boolean state, final L letter) {
		// not supported
		return null;
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, Boolean>> returnSuccessors(final Boolean state, final Boolean hier,
			final L letter) {
		// not supported
		return null;
	}

	@Override
	public VpAlphabet<L> getVpAlphabet() {
		return mAlphabet;
	}

	@Override
	public Boolean getEmptyStackState() {
		// not supported
		return null;
	}

	@Override
	public Iterable<Boolean> getInitialStates() {
		return Set.of(mState);
	}

	@Override
	public boolean isInitial(final Boolean state) {
		return state.equals(mState);
	}

	@Override
	public boolean isFinal(final Boolean state) {
		return state.equals(mState);
	}

	@Override
	public int size() {
		return 1;
	}

	@Override
	public String sizeInformation() {
		return "has exactly 1 state";
	}

	@Override
	public IDfsOrder<L, Boolean> getOrder() {
		return mOrder;
	}

}
