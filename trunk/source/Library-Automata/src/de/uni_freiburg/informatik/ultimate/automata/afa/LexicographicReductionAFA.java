/*
 * Copyright (C) 2026 Marcel Ebbinghaus
 * Copyright (C) 2026 Dominik Klumpp (klumpp@lix.polytechnique.fr)
 * Copyright (C) 2026 University of Freiburg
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
import java.util.Iterator;
import java.util.LinkedHashSet;
import java.util.Objects;
import java.util.SequencedSet;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Stream;
import java.util.stream.StreamSupport;

import com.github.javabdd.BDD;

import de.uni_freiburg.informatik.ultimate.automata.afa.IndependenceLetter.IndependentPair;
import de.uni_freiburg.informatik.ultimate.automata.afa.IndependenceLetter.WrappedLetter;
import de.uni_freiburg.informatik.ultimate.automata.afa.LexicographicReductionAFA.ReductionState;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.IPreferenceOrderAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.util.datastructures.DataStructureUtils;
import de.uni_freiburg.informatik.ultimate.util.datastructures.UnifyHash;

// This implementation follows the definition of the (original) prefix-suffix AFA's transition function in our paper.
//
// We extend it by allowing clients to pass an order automaton (for a monitor-based preference order).
// This requires ReductionState.Track(...) states to also track the current state of this order automaton.
//
// Furthermore, we allow clients to pass a predicate identifying accepting sink states in the independence automaton;
// and we avoid creating Wait() or Check() states for such accepting sink states.
public class LexicographicReductionAFA<L, S1, S2> implements IAlternatingFiniteAutomaton<L, ReductionState<L, S1, S2>> {

	// The order automaton must be total and deterministic.
	private final IPreferenceOrderAutomaton<L, S2> mOrderAutomaton;

	private final Set<L> mAlphabet;

	// The independence automaton accepts words of the form "rho <ab> sigma" s.t. (rho,a,b,sigma) in I
	private final INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, S1> mIndependenceAutomaton;
	private final IIndependenceRelation<S1, L> mIndependenceRelation;
	private final Predicate<S1> mIsAcceptingSink;

	private final SequencedSet<ReductionState<L, S1, S2>> mInitialStates;
	private final UnifyHash<ReductionState<L, S1, S2>> mStateUnifier = new UnifyHash<>();

	private final S2 mOrderInitialState;

	public LexicographicReductionAFA(final Set<L> alphabet,
			final INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, S1> independenceAutomaton,
			final IIndependenceRelation<S1, L> independenceRelation,
			final IPreferenceOrderAutomaton<L, S2> orderAutomaton) {
		this(alphabet, independenceAutomaton, independenceRelation, s -> false, orderAutomaton);
	}

	public LexicographicReductionAFA(final Set<L> alphabet,
			final INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, S1> independenceAutomaton,
			final IIndependenceRelation<S1, L> independenceRelation, final Predicate<S1> isAcceptingSink,
			final IPreferenceOrderAutomaton<L, S2> orderAutomaton) {
		mAlphabet = alphabet;
		mIndependenceAutomaton = independenceAutomaton;
		mOrderAutomaton = orderAutomaton;
		mOrderInitialState = DataStructureUtils.getOneAndOnly(orderAutomaton.getInitialStates(), "initial state");
		// TODO: also has to be a symmetric relation, right?
		mIndependenceRelation = independenceRelation;
		mIsAcceptingSink = isAcceptingSink;
		mInitialStates = constructInitialState();
		// TODO also allow prefix-state conditional independence! --> avoid "wait" disjunct
	}

	private SequencedSet<ReductionState<L, S1, S2>> constructInitialState() {
		// we construct a single initial state
		final LinkedHashSet<ReductionState<L, S1, S2>> initialStates = new LinkedHashSet<>();
		initialStates.add(unify(new ReductionState.Initial<>()));
		return Collections.unmodifiableSequencedSet(initialStates);
	}

	@Override
	public Set<L> getAlphabet() {
		return mAlphabet;
	}

	@Override
	public int size() {
		// automaton is constructed on-demand
		return -1;
	}

	@Override
	public Iterable<ReductionState<L, S1, S2>> getInitialStates() {
		return mInitialStates;
	}

	@Override
	public boolean isInitial(final ReductionState<L, S1, S2> state) {
		return mInitialStates.contains(state);
	}

	@Override
	public boolean isFinal(final ReductionState<L, S1, S2> state) {
		return switch (state) {
		case final ReductionState.Initial<L, S1, S2> initial -> true;
		case ReductionState.Track(final S1 independenceState, final S2 orderState) -> true;
		case ReductionState.Sleep(final S1 independenceState, final L sleepLetter) -> true;
		case ReductionState.Wait(final S1 independenceState, final L waitLetter) -> false;
		case ReductionState.Check(final S1 independenceState) ->
				independenceState == null || !mIndependenceAutomaton.isFinal(independenceState);
		};
	}

	@Override
	public Set<L> letters(final ReductionState<L, S1, S2> state) {
		// NOTE Dominik 2026-12-03: We could be more precise than this for sleep states, but I suspect that in most
		// cases the overhead of copying the set of all letters and removing a single one is greater than the downstream
		// benefits gained from this added precision.
		// This may have to be revisited though -- perhaps in AfaNondeterminization, for large conjunctions of sleep
		// states, there could be some benefit? If so, a cheaper "isEnabled(S, L)" method could perhaps be the solution?
		return getAlphabet();
	}

	@Override
	public BDD getSuccessors(final ReductionState<L, S1, S2> state, final L letter,
			final BddFactory<ReductionState<L, S1, S2>> bddFactory) {
		switch (state) {
		case final ReductionState.Initial<L, S1, S2> initial: {
			// the initial state is interpreted as the conjunction over the independence automaton's initial states
			if (mIndependenceAutomaton == null) {
				return toBDD(bddFactory, new ReductionState.Track<>(null, mOrderInitialState));
			}

			// TODO: what if the independence automaton doesn't have any initial states (shouldn't happen!)
			return stream(mIndependenceAutomaton.getInitialStates()).map(independenceState -> getSuccessors(
					unify(new ReductionState.Track<>(independenceState, mOrderInitialState)), letter, bddFactory))
					.collect(bddFactory.toConjunction());
		}

		case ReductionState.Track(final S1 independenceState, final S2 orderState):
			// /\ { track(q', q'') | independenceState --(letter)--> q' /\ orderState --(letter)--> q'' }
			final S2 orderSucc = getUniqueOrderSuccessor(orderState, letter);
			final BDD trackConjunction = conjunction(bddFactory, getWrappedSuccessors(independenceState, letter, true)
					.map(q -> new ReductionState.Track<>(q, orderSucc)));

			BDD smallerLetterConjunction = bddFactory.getTrue();

			for (final L letter2 : mAlphabet) {
				if (mOrderAutomaton.getOrder().getOrder(orderState).compare(letter2, letter) < 0) {
					// /\ { sleep(q', letter2) | independenceState --(letter)--> q' }
					final BDD putTosleepDisjunct =
							conjunction(bddFactory, getWrappedSuccessors(independenceState, letter, true)
									.map(q -> new ReductionState.Sleep<>(q, letter2)));

					// /\ { wait(q', letter2) | independenceState --(letter/letter2)--> q' }
					// unless letter and letter2 are independent under mIndependenceRelation
					final BDD dependenceDisjunct;
					if (isIndependent(independenceState, letter, letter2)) {
						dependenceDisjunct = bddFactory.getFalse();
					} else {
						dependenceDisjunct =
								conjunction(bddFactory, getIndependentPairSuccessors(independenceState, letter, letter2)
										.map(q -> new ReductionState.Wait<>(q, letter2)));
					}

					smallerLetterConjunction = smallerLetterConjunction.and(putTosleepDisjunct.or(dependenceDisjunct));
				}
			}

			return trackConjunction.and(smallerLetterConjunction);

		case ReductionState.Sleep(final S1 independenceState, final L sleepLetter):
			if (Objects.equals(sleepLetter, letter)) {
				return bddFactory.getFalse();
			}

			// /\ { sleep(q', sleepLetter) | independenceState --(letter)--> q' }
			final BDD stayAsleepDisjunct = conjunction(bddFactory, getWrappedSuccessors(independenceState, letter, true)
					.map(q -> new ReductionState.Sleep<>(q, sleepLetter)));

			// /\ { wait(q', sleepLetter) | independenceState --(letter/sleepLetter)--> q' }
			// unless letter and sleepLetter are independent under mIndependenceRelation
			final BDD dependenceDisjunct;
			if (isIndependent(independenceState, letter, sleepLetter)) {
				dependenceDisjunct = bddFactory.getFalse();
			} else {
				dependenceDisjunct =
						conjunction(bddFactory, getIndependentPairSuccessors(independenceState, letter, sleepLetter)
								.map(q -> new ReductionState.Wait<>(q, sleepLetter)));
			}

			return stayAsleepDisjunct.or(dependenceDisjunct);

		case ReductionState.Wait(final S1 independenceState, final L waitLetter):
			assert !mIsAcceptingSink.test(independenceState) : "Wait state for accepting sink should never be created";

			if (Objects.equals(waitLetter, letter)) {
				return toBDD(bddFactory, new ReductionState.Check<>(independenceState));
			}

			// /\ { wait(q', waitLetter) | independenceState --(letter)--> q' }
			return conjunction(bddFactory, getWrappedSuccessors(independenceState, letter, false)
					.map(q -> new ReductionState.Wait<>(q, waitLetter)));

		case ReductionState.Check(final S1 independenceState):
			assert !mIsAcceptingSink.test(independenceState) : "Check state for accepting sink should never be created";

			// /\ { check(q') | independenceState --(letter)--> q' }
			return conjunction(bddFactory,
					getWrappedSuccessors(independenceState, letter, false).map(q -> new ReductionState.Check<>(q)));
		}
	}

	private boolean isIndependent(final S1 state, final L a, final L b) {
		return mIndependenceRelation.isIndependent(state, a, b) == IIndependenceRelation.Dependence.INDEPENDENT;
	}

	private Stream<S1> getWrappedSuccessors(final S1 independenceState, final L letter, final boolean totalize) {
		if (independenceState == null) {
			// "null" represents a sink state (used to totalize the independence automaton, or when none is given)
			return Stream.of(independenceState);
		}

		final var transitions =
				mIndependenceAutomaton.internalSuccessors(independenceState, new WrappedLetter<>(letter));
		if (totalize && !transitions.iterator().hasNext()) {
			// go to sink state to totalize the independence automaton
			return Stream.of((S1) null);
		}

		return stream(transitions).map(OutgoingInternalTransition::getSucc);
	}

	private Stream<S1> getIndependentPairSuccessors(final S1 independenceState, final L a, final L b) {
		if (independenceState == null) {
			// "null" represents a non-accepting sink state. We omit the corresponding "wait" states: they are useless.
			return Stream.empty();
		}

		return stream(mIndependenceAutomaton.internalSuccessors(independenceState, new IndependentPair<>(a, b)))
				.map(OutgoingInternalTransition::getSucc);
	}

	private ReductionState<L, S1, S2> unify(final ReductionState<L, S1, S2> state) {
		return mStateUnifier.unify(state);
	}

	private static <X> Stream<X> stream(final Iterable<X> items) {
		return StreamSupport.stream(items.spliterator(), false);
	}

	private BDD toBDD(final BddFactory<ReductionState<L, S1, S2>> bddFactory, final ReductionState<L, S1, S2> state) {
		return switch (state) {
		// Wait and Check states wrapping an accepting sink recognize the empty language.
		// By replacing them with an explicit "False", AFA explorations can be pruned early.
		case ReductionState.Wait(final S1 independenceState, final L letter) when mIsAcceptingSink
				.test(independenceState) -> bddFactory.getFalse();
		case ReductionState.Check(final S1 independenceState) when mIsAcceptingSink.test(independenceState) ->
				bddFactory.getFalse();

		default -> bddFactory.variable(unify(state));
		};
	}

	private BDD conjunction(final BddFactory<ReductionState<L, S1, S2>> bddFactory,
			final Stream<? extends ReductionState<L, S1, S2>> conjuncts) {
		return conjuncts.map(state -> toBDD(bddFactory, state)).collect(bddFactory.toConjunction());
	}

	// method to ensure that the order automaton is total and deterministic
	// should later be ensured by the order automaton instead
	private S2 getUniqueOrderSuccessor(final S2 state, final L letter) {
		final Iterator<OutgoingInternalTransition<L, S2>> iterator =
				mOrderAutomaton.internalSuccessors(state, letter).iterator();

		if (!iterator.hasNext()) {
			throw new IllegalArgumentException(
					"Order automaton is not total for state " + state + " and letter " + letter);
		}

		final S2 successor = iterator.next().getSucc();

		if (iterator.hasNext()) {
			throw new IllegalArgumentException(
					"Order automaton is not deterministic for state " + state + " and letter " + letter);
		}

		return successor;
	}

	// Note: The records below override hashCode such that different types of states with similar contents -- e.g. the
	// states Sleep(q, a) and Wait(q, a) -- have (likely) different hash codes.
	public sealed interface ReductionState<L, S1, S2> {
		record Initial<L, S1, S2>() implements ReductionState<L, S1, S2> {
			@Override
			public final int hashCode() {
				return Objects.hash(101);
			}
		}

		record Track<L, S1, S2>(S1 independenceState, S2 orderState) implements ReductionState<L, S1, S2> {
			public Track {
				Objects.requireNonNull(orderState);
			}

			@Override
			public final int hashCode() {
				return Objects.hash(457, independenceState, orderState);
			}
		}

		record Sleep<L, S1, S2>(S1 independenceState, L sleepLetter) implements ReductionState<L, S1, S2> {
			public Sleep {
				Objects.requireNonNull(sleepLetter);
			}

			@Override
			public final int hashCode() {
				return Objects.hash(659, independenceState, sleepLetter);
			}
		}

		record Wait<L, S1, S2>(S1 independenceState, L waitLetter) implements ReductionState<L, S1, S2> {
			public Wait {
				Objects.requireNonNull(independenceState);
				Objects.requireNonNull(waitLetter);
			}

			@Override
			public final int hashCode() {
				return Objects.hash(839, independenceState, waitLetter);
			}
		}

		record Check<L, S1, S2>(S1 independenceState) implements ReductionState<L, S1, S2> {
			public Check {
				Objects.requireNonNull(independenceState);
			}

			@Override
			public final int hashCode() {
				return Objects.hash(211, independenceState);
			}
		}
	}
}
