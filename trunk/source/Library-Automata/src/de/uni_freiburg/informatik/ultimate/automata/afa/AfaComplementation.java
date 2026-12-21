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

import java.util.List;
import java.util.Set;
import java.util.stream.StreamSupport;

import com.github.javabdd.BDD;
import com.github.javabdd.BDDFactory;
import com.github.javabdd.BDDPairing;

/**
 * Represents an AFA that recognizes the complement of a given AFA's language.
 *
 * The complement automaton is constructed by switching accepting and non-accepting states, and dualizing each
 * transition formula (swapping true/false and conjunction/disjunction). In the case that the given AFA does not have
 * exactly one initial state, we must also introduce an additional initial state representing the conjunction of these
 * initial states.
 *
 * @param <L>
 *            the type of letters
 * @param <S>
 *            the type of the states in the given AFA
 * @param <C>
 *            the type of states in the complement AFA
 */
public class AfaComplementation<L, S, C> implements IAlternatingFiniteAutomaton<L, C> {
	private final IAlternatingFiniteAutomaton<L, S> mOperand;
	private final IAfaComplementationStateFactory<S, C> mStateFactory;

	private final C mInitialState;
	private final boolean mAdditionalInitialState;
	private final boolean mAdditionalInitialStateIsAccepting;

	private BDDFactory mCachedFactory;
	private BDDPairing mComplementLiterals;

	public AfaComplementation(final IAlternatingFiniteAutomaton<L, S> operand,
			final IAfaComplementationStateFactory<S, C> stateFactory) {
		mOperand = operand;
		mStateFactory = stateFactory;

		final var operandInitials = operand.getInitialStates();
		final var initialIterator = operandInitials.iterator();
		if (initialIterator.hasNext()) {
			final S operandInitial = initialIterator.next();
			if (initialIterator.hasNext()) {
				// The operand has a disjunction of multiple initial states. We introduce a single new initial state.
				// It is accepting (the complement contains the empty word) iff no operand initial state is accepting.
				mInitialState = mStateFactory.makeInitial();
				mAdditionalInitialState = true;
				mAdditionalInitialStateIsAccepting =
						StreamSupport.stream(operandInitials.spliterator(), false).noneMatch(mOperand::isFinal);
			} else {
				// The operand has a single initial state. We re-use this state as the initial state of the complement.
				mInitialState = mStateFactory.makeComplementationState(operandInitial);
				mAdditionalInitialState = false;
				mAdditionalInitialStateIsAccepting = false;
			}
		} else {
			// The operand has no initial states at all (it recognizes the empty language).
			// The complement must accept all words, so we introduce a new, accepting initial state.
			mInitialState = mStateFactory.makeInitial();
			mAdditionalInitialState = true;
			mAdditionalInitialStateIsAccepting = true;
		}
	}

	@Override
	public Set<L> getAlphabet() {
		return mOperand.getAlphabet();
	}

	@Override
	public int size() {
		final int size = mOperand.size();
		if (size >= 0) {
			return size + (mAdditionalInitialState ? 1 : 0);
		}
		return size;
	}

	@Override
	public Iterable<C> getInitialStates() {
		return List.of(mInitialState);
	}

	@Override
	public boolean isInitial(final C state) {
		return mInitialState.equals(state);
	}

	@Override
	public boolean isFinal(final C state) {
		if (mAdditionalInitialState && mInitialState.equals(state)) {
			return mAdditionalInitialStateIsAccepting;
		}
		return !mOperand.isFinal(mStateFactory.getOriginal(state));
	}

	@Override
	public Set<L> letters(final C state) {
		// Letters that are disabled in the underlying automaton (yield the successor formula "false") are enabled in
		// the complement automaton (they yield the successor formula "true").
		// But letters that are enabled in the underlying automaton may still be enabled in the complement automaton.
		return getAlphabet();
	}

	@Override
	public BDD getSuccessors(final C state, final L letter, final BddFactory<C> bddFactory) {
		final var renamedFactory = bddFactory.withRenaming(mStateFactory::makeComplementationState);
		if (mAdditionalInitialState && mInitialState.equals(state)) {
			// The operand has a disjunction of multiple (or 0) initial states.
			// By dualization, this becomes a conjunction of the dualizations of each initial state's successor formula.
			// (In the case of 0 initial states, the empty conjunction is true, so all words are accepted.)
			return StreamSupport.stream(mOperand.getInitialStates().spliterator(), false)
					.map(initial -> dual(mOperand.getSuccessors(initial, letter, renamedFactory)))
					.collect(bddFactory.toConjunction());
		}
		return dual(mOperand.getSuccessors(mStateFactory.getOriginal(state), letter, renamedFactory));
	}

	private BDD dual(final BDD operand) {
		final var factory = operand.getFactory();

		// Dominik 2026-12-21: We reuse a previously created BDDPairing if possible, because for some reason they are
		// super expensive. Specifically, the BDD library keeps a reference to every BDDPairing ever created, which end
		// up consuming enormous amounts of memory, and impacts the performance of future BDD operations (specifically,
		// introducing new variables, which we do quite often).
		if (mComplementLiterals == null || mCachedFactory != factory) {
			if (mComplementLiterals != null) {
				mComplementLiterals.reset();
			}
			mComplementLiterals = factory.makePair();
			mCachedFactory = factory;
		}

		// build a substitution that replaces every variable in the operand's support by its negation
		for (final int variable : operand.support().toArray()) {
			final var negatedVar = factory.nithVar(variable);
			mComplementLiterals.set(variable, negatedVar);
			negatedVar.free();
		}

		final var substituted = operand.veccompose(mComplementLiterals);
		operand.free();

		final var result = substituted.not();
		substituted.free();

		return result;
	}

	public interface IAfaComplementationStateFactory<S, C> {
		C makeInitial();

		C makeComplementationState(S state);

		S getOriginal(C state);

		class Default<S> implements IAfaComplementationStateFactory<S, ComplementState<S>> {
			@Override
			public ComplementState<S> makeInitial() {
				return new ComplementState.Initial<>();
			}

			@Override
			public ComplementState<S> makeComplementationState(final S state) {
				return new ComplementState.Wrapped<>(state);
			}

			@Override
			public S getOriginal(final ComplementState<S> state) {
				return switch (state) {
				case ComplementState.Initial() -> throw new IllegalArgumentException("no original state for initial");
				case ComplementState.Wrapped(final S underlying) -> underlying;
				};
			}

		}
	}

	public sealed interface ComplementState<S> {
		public record Initial<S>() implements ComplementState<S> {
			// simple record
		}

		public record Wrapped<S>(S state) implements ComplementState<S> {
			// simple record
		}
	}
}
