/*
 * Copyright (C) 2026 Dominik Klumpp (klumpp@lix.polytechnique.fr)
 * Copyright (C) 2026 Ecole Polytechnique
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

import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.StreamSupport;

import com.github.javabdd.BDD;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWordAutomataUtils;

/**
 * Provides a view of a given nondeterministic finite automaton as an alternating automaton.
 *
 * @param <L>
 *            the type of letters in the automaton
 * @param <S>
 *            the type of states in the automaton
 */
public class Nfa2Afa<L, S> implements IAlternatingFiniteAutomaton<L, S> {
	private final INwaOutgoingLetterAndTransitionProvider<L, S> mNFA;
	private final Predicate<S> mIsAcceptingSink;

	public Nfa2Afa(final INwaOutgoingLetterAndTransitionProvider<L, S> nfa) {
		this(nfa, s -> false);
	}

	public Nfa2Afa(final INwaOutgoingLetterAndTransitionProvider<L, S> nfa, final Predicate<S> isAcceptingSink) {
		mNFA = nfa;
		mIsAcceptingSink = isAcceptingSink;

		assert NestedWordAutomataUtils.isFiniteAutomaton(nfa);
	}

	@Override
	public Set<L> getAlphabet() {
		return mNFA.getAlphabet();
	}

	@Override
	public int size() {
		return mNFA.size();
	}

	@Override
	public Iterable<S> getInitialStates() {
		return mNFA.getInitialStates();
	}

	@Override
	public boolean isInitial(final S state) {
		return mNFA.isInitial(state);
	}

	@Override
	public boolean isFinal(final S state) {
		return mNFA.isFinal(state);
	}

	@Override
	public Set<L> letters(final S state) {
		return mNFA.lettersInternal(state);
	}

	@Override
	public BDD getSuccessors(final S state, final L letter, final BddFactory<S> bddFactory) {
		return StreamSupport.stream(mNFA.internalSuccessors(state, letter).spliterator(), false)
				.map(transition -> toBDD(bddFactory, transition.getSucc())).collect(bddFactory.toDisjunction());
	}

	private BDD toBDD(final BddFactory<S> bddFactory, final S state) {
		if (mIsAcceptingSink.test(state)) {
			return bddFactory.getTrue();
		}
		return bddFactory.variable(state);
	}
}
