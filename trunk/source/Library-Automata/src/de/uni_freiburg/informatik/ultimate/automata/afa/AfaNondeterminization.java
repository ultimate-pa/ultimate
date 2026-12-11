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

import java.util.Collections;
import java.util.HashSet;
import java.util.Set;
import java.util.stream.StreamSupport;

import com.github.javabdd.BDD;
import com.github.javabdd.JFactory;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;

/**
 * Represents the nondeterminization of an alternating automaton, i.e., an equivalent nondeterministic automaton. The
 * nondeterminization is constructed (on-demand) via a powerset construction, where each set of states represents a
 * conjunction.
 *
 * @param <L>
 *            the type of letters
 * @param <S>
 *            the type of states in the alternating automaton
 * @param <Q>
 *            the type of states in the nondeterministic automaton
 */
public class AfaNondeterminization<L, S, Q> implements INwaOutgoingLetterAndTransitionProvider<L, Q> {
	private final IAlternatingFiniteAutomaton<L, S> mAfa;
	private final INondeterminizationStateFactory<S, Q> mStateFactory;
	private final BddFactory<S> mBddFactory;

	private final VpAlphabet<L> mAlphabet;

	public AfaNondeterminization(final IAlternatingFiniteAutomaton<L, S> afa,
			final INondeterminizationStateFactory<S, Q> stateFactory) {
		this(afa, stateFactory, createBddFactory());
	}

	private static <S> BddFactory<S> createBddFactory() {
		final var manager = JFactory.init(1000, 50); // TODO choose good values
		return new BddFactory<>(manager, new SimpleBddSignature<>(manager));
	}

	// Note: clients of this class do not interact with the produced BDDs.
	// Therefore, in most cases they should not need to influence the manager or the signature.
	// It may however in some cases be convenient to allow it -- e.g. to choose a performant variable ordering.
	public AfaNondeterminization(final IAlternatingFiniteAutomaton<L, S> afa,
			final INondeterminizationStateFactory<S, Q> stateFactory, final BddFactory<S> bddFactory) {
		mAfa = afa;
		mStateFactory = stateFactory;
		mBddFactory = bddFactory;
		mAlphabet = new VpAlphabet<>(mAfa.getAlphabet());
	}

	@Override
	public VpAlphabet<L> getVpAlphabet() {
		return mAlphabet;
	}

	@Override
	public Q getEmptyStackState() {
		throw new UnsupportedOperationException();
	}

	@Override
	public Iterable<Q> getInitialStates() {
		return StreamSupport.stream(mAfa.getInitialStates().spliterator(), false)
				.map(s -> mStateFactory.createConjunction(Set.of(s))).toList();
	}

	@Override
	public boolean isInitial(final Q state) {
		final var conjuncts = mStateFactory.getConjuncts(state);
		return conjuncts.size() == 1 && mAfa.isInitial(conjuncts.iterator().next());
	}

	@Override
	public boolean isFinal(final Q state) {
		return mStateFactory.getConjuncts(state).stream().allMatch(mAfa::isFinal);
	}

	@Override
	public int size() {
		return -1;
	}

	@Override
	public String sizeInformation() {
		return "on-demand";
	}

	@Override
	public Set<L> lettersInternal(final Q state) {
		final var conjunctIterator = mStateFactory.getConjuncts(state).iterator();
		if (!conjunctIterator.hasNext()) {
			// The empty conjunction ("true") is a sink state -- all letters are enabled.
			return getAlphabet();
		}

		// Note: The idea here is to optimize for the case where the first conjunct state yields a small set of letters.
		final var letters = new HashSet<>(mAfa.letters(conjunctIterator.next()));
		while (conjunctIterator.hasNext()) {
			letters.retainAll(mAfa.letters(conjunctIterator.next()));
		}
		return letters;
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, Q>> internalSuccessors(final Q state, final L letter) {
		final BDD successorConjunction = mStateFactory.getConjuncts(state).stream()
				.map(conjunct -> mAfa.getSuccessors(conjunct, letter, mBddFactory))
				.collect(mBddFactory.toConjunction());

		return mBddFactory.primeImplicants(successorConjunction)
				// TODO this code must be adapted when primeImplicants returns a stream of cubes (the general case)
				// TODO here, we can assume (or, to be more defensive, assert) that all literals are positive
				.map(conj -> new OutgoingInternalTransition<>(letter, mStateFactory.createConjunction(conj))).toList();
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, Q>> internalSuccessors(final Q state) {
		// TODO Can we give a more efficient implementation? The default implementation was problematic in the past.
		// TODO This may require a corresponding method on IAlternatingFiniteAutomaton -- perhaps difficult with BDDs.
		return INwaOutgoingLetterAndTransitionProvider.super.internalSuccessors(state);
	}

	@Override
	public Set<L> lettersCall(final Q state) {
		return Collections.emptySet();
	}

	@Override
	public Iterable<OutgoingCallTransition<L, Q>> callSuccessors(final Q state, final L letter) {
		return Collections.emptyList();
	}

	@Override
	public Iterable<OutgoingCallTransition<L, Q>> callSuccessors(final Q state) {
		return Collections.emptyList();
	}

	@Override
	public Set<L> lettersReturn(final Q state, final Q hier) {
		return Collections.emptySet();
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, Q>> returnSuccessors(final Q state, final Q hier, final L letter) {
		return Collections.emptyList();
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, Q>> returnSuccessorsGivenHier(final Q state, final Q hier) {
		return Collections.emptyList();
	}

	public interface INondeterminizationStateFactory<S, Q> {
		Q createConjunction(Set<S> conjuncts);

		Set<S> getConjuncts(Q conjunction);

		class Default<S> implements INondeterminizationStateFactory<S, Set<S>> {
			@Override
			public Set<S> createConjunction(final Set<S> conjuncts) {
				return conjuncts;
			}

			@Override
			public Set<S> getConjuncts(final Set<S> conjunction) {
				return conjunction;
			}
		}
	}
}
