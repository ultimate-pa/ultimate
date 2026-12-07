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
package de.uni_freiburg.informatik.ultimate.automata.afa;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.function.BiFunction;

import de.uni_freiburg.informatik.ultimate.automata.afa.NaiveUnionNwa.UnionState;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.IOutgoingTransitionlet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;

// TODO: I've implemented this class in the afa package for now, but we should move it later
// TODO rename the class -- what is "naive" about it? (maybe "nondeterministic union"?)
// TODO we may need to (or want to) support a state factory rather than fixing the state type of the union
public class NaiveUnionNwa<L, S> implements INwaOutgoingLetterAndTransitionProvider<L, UnionState<S>> {
	private final List<INwaOutgoingLetterAndTransitionProvider<L, S>> mAutomata;
	private final VpAlphabet<L> mVpAlphabet;
	private final List<UnionState<S>> mInitialStates;

	public NaiveUnionNwa(final List<? extends INwaOutgoingLetterAndTransitionProvider<L, S>> automata) {
		if (automata.isEmpty()) {
			throw new IllegalArgumentException("At least one automaton is required.");
		}

		mAutomata = List.copyOf(automata);
		mVpAlphabet = mAutomata.getFirst().getVpAlphabet();

		final List<UnionState<S>> initialStates = new ArrayList<>();

		for (int i = 0; i < mAutomata.size(); i++) {
			final var automaton = mAutomata.get(i);

			if (!mVpAlphabet.equals(automaton.getVpAlphabet())) {
				throw new IllegalArgumentException("All automata must have the same VpAlphabet.");
			}

			for (final S initialState : automaton.getInitialStates()) {
				initialStates.add(new UnionState<>(i, initialState));
			}
		}
		mInitialStates = List.copyOf(initialStates);
	}

	@Override
	public Set<L> lettersInternal(final UnionState<S> state) {
		return getAutomaton(state).lettersInternal(state.state());
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, UnionState<S>>> internalSuccessors(final UnionState<S> state,
			final L letter) {
		final var automaton = getAutomaton(state);
		return liftInternalTransitions(state.automatonId(), automaton.internalSuccessors(state.state(), letter));
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, UnionState<S>>> internalSuccessors(final UnionState<S> state) {
		final var automaton = getAutomaton(state);
		return liftInternalTransitions(state.automatonId(), automaton.internalSuccessors(state.state()));
	}

	@Override
	public Set<L> lettersCall(final UnionState<S> state) {
		return getAutomaton(state).lettersCall(state.state());
	}

	@Override
	public Iterable<OutgoingCallTransition<L, UnionState<S>>> callSuccessors(final UnionState<S> state,
			final L letter) {
		final var automaton = getAutomaton(state);
		return liftCallTransitions(state.automatonId(), automaton.callSuccessors(state.state(), letter));
	}

	@Override
	public Iterable<OutgoingCallTransition<L, UnionState<S>>> callSuccessors(final UnionState<S> state) {
		final var automaton = getAutomaton(state);
		return liftCallTransitions(state.automatonId(), automaton.callSuccessors(state.state()));
	}

	@Override
	public Set<L> lettersReturn(final UnionState<S> state, final UnionState<S> hier) {
		return getAutomaton(state).lettersReturn(state.state(), hier.state());
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, UnionState<S>>> returnSuccessors(final UnionState<S> state,
			final UnionState<S> hier, final L letter) {
		final var automaton = getAutomaton(state);
		return liftReturnTransitions(state.automatonId(),
				automaton.returnSuccessors(state.state(), hier.state(), letter), hier);
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, UnionState<S>>> returnSuccessorsGivenHier(final UnionState<S> state,
			final UnionState<S> hier) {
		final var automaton = getAutomaton(state);
		return liftReturnTransitions(state.automatonId(),
				automaton.returnSuccessorsGivenHier(state.state(), hier.state()), hier);
	}

	@Override
	public VpAlphabet<L> getVpAlphabet() {
		return mVpAlphabet;
	}

	@Override
	public UnionState<S> getEmptyStackState() {
		return new UnionState<>(0, mAutomata.get(0).getEmptyStackState());
	}

	@Override
	public Iterable<UnionState<S>> getInitialStates() {
		return mInitialStates;
	}

	@Override
	public boolean isInitial(final UnionState<S> state) {
		return getAutomaton(state).isInitial(state.state());
	}

	@Override
	public boolean isFinal(final UnionState<S> state) {
		return getAutomaton(state).isFinal(state.state());
	}

	@Override
	public int size() {
		int result = 0;
		for (final var automaton : mAutomata) {
			if (automaton.size() < 0) {
				return -1;
			}
			result += automaton.size();
		}
		return result;
	}

	@Override
	public String sizeInformation() {
		return "currently " + size() + " states, but on-demand construction may add more states";
	}

	private INwaOutgoingLetterAndTransitionProvider<L, S> getAutomaton(final UnionState<S> state) {
		final int id = state.automatonId();
		if (id < 0 || id >= mAutomata.size()) {
			throw new IllegalArgumentException("Invalid automaton ID: " + id);
		}
		return mAutomata.get(id);
	}

	private Iterable<OutgoingInternalTransition<L, UnionState<S>>> liftInternalTransitions(final int automatonId,
			final Iterable<OutgoingInternalTransition<L, S>> transitions) {
		return liftTransitions(automatonId, transitions, OutgoingInternalTransition::new);
	}

	private Iterable<OutgoingCallTransition<L, UnionState<S>>> liftCallTransitions(final int automatonId,
			final Iterable<OutgoingCallTransition<L, S>> transitions) {
		return liftTransitions(automatonId, transitions, OutgoingCallTransition::new);
	}

	private Iterable<OutgoingReturnTransition<L, UnionState<S>>> liftReturnTransitions(final int automatonId,
			final Iterable<OutgoingReturnTransition<L, S>> transitions, final UnionState<S> hier) {
		return liftTransitions(automatonId, transitions, (l, s) -> new OutgoingReturnTransition<>(hier, l, s));
	}

	private <T extends IOutgoingTransitionlet<L, UnionState<S>>> Iterable<T> liftTransitions(final int automatonId,
			final Iterable<? extends IOutgoingTransitionlet<L, S>> transitions,
			final BiFunction<L, UnionState<S>, T> constructor) {
		final List<T> result = new ArrayList<>();

		for (final var transition : transitions) {
			result.add(constructor.apply(transition.getLetter(), new UnionState<>(automatonId, transition.getSucc())));
		}
		return result;
	}

	public record UnionState<S>(int automatonId, S state) {
		// simple record
	}
}