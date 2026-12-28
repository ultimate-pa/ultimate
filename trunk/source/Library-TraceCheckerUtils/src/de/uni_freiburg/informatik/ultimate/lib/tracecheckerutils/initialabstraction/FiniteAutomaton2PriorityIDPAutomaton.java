/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;
import de.uni_freiburg.informatik.ultimate.automata.statefactory.IEmptyStackStateFactory;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation.ISRLocation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.SetPriorityAnnotation;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.AnnotatedMLPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IMLPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

public class FiniteAutomaton2PriorityIDPAutomaton<L extends IIcfgTransition<?>>
		implements INwaOutgoingLetterAndTransitionProvider<L, IPredicate> {
	private final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> mFiniteAutomaton;
	private final PriorityStateFactory mStateFactory;
	private final Map<IElement, InterruptAnnotation> mInterruptAnnotations = new HashMap<>();
	private final Map<IElement, SetPriorityAnnotation> mSetPriorityAnnotations = new HashMap<>();
	private final Map<IPredicate, Set<L>> mLettersInternal = new HashMap<>();

	/**
	 * One-the-fly construction of an IDP (interrupt-driven program) DFA which supports priorities for ISRs/Threads and
	 * dynamic priority changes by set_priority statements.
	 *
	 * @param operand
	 *            Underlying automaton representing the program
	 * @param state2Locations
	 *            Function that maps states of the operand to Icfg locations of the original program
	 */
	public FiniteAutomaton2PriorityIDPAutomaton(final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> operand) {
		mFiniteAutomaton = operand;
		mStateFactory = new PriorityStateFactory(operand.getEmptyStackState());
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, IPredicate>> internalSuccessors(final IPredicate state,
			final L letter) {
		if (!lettersInternal(state).contains(letter)) {
			return Collections.emptySet();
		}
		return constructPrioritySuccessorTransitions(toPriorityStatePredicate(state), letter);
	}

	@Override
	public Iterable<OutgoingInternalTransition<L, IPredicate>> internalSuccessors(final IPredicate state) {
		final var letters = lettersInternal(state);
		return constructPrioritySuccessorTransitions(toPriorityStatePredicate(state), letters);
	}

	private Set<OutgoingInternalTransition<L, IPredicate>>
			constructPrioritySuccessorTransitions(final PriorityStatePredicate predState, final Iterable<L> letters) {
		final Set<OutgoingInternalTransition<L, IPredicate>> outgoingTransitions = new HashSet<>();
		for (final L letter : letters) {
			outgoingTransitions.addAll(constructPrioritySuccessorTransitions(predState, letter));
		}
		return outgoingTransitions;
	}

	private Set<OutgoingInternalTransition<L, IPredicate>>
			constructPrioritySuccessorTransitions(final PriorityStatePredicate predState, final L letter) {
		final var letterPrioAnnotation = getSetPriorityAnnotation(letter);
		final var newPriorities = new HashMap<>(predState.getStatePriorities());
		if (letterPrioAnnotation != null) {
			// Modify the priority mapping in case of a set priority statement annotation
			newPriorities.put(letterPrioAnnotation.getIrqIndex(), letterPrioAnnotation.getPriority());
		}
		final var underlyingSucc = mFiniteAutomaton.internalSuccessors(predState.getUnderlying(), letter);
		final Set<OutgoingInternalTransition<L, IPredicate>> outgoingTransitions = new HashSet<>();
		for (final OutgoingInternalTransition<L, IPredicate> outgoingInternalTransition : underlyingSucc) {
			// Add the current priority mapping to the underlying state
			final var newState = mStateFactory
					.getOrCreatePriorityState((IMLPredicate) outgoingInternalTransition.getSucc(), newPriorities);
			assert newState != null;
			outgoingTransitions.add(new OutgoingInternalTransition<>(letter, newState));
		}
		return outgoingTransitions;
	}

	/**
	 * Check whether the transition of the underlying automaton is also a successor of the state for the IDP transition
	 * function with dynamic priorities. Transitions of higher priority threads than all currently active threads
	 * (including the main) and transitions belonging to the currently active thread with the highest priority are valid
	 * IDP transitions
	 *
	 * @param transition
	 *            Outgoing transition of the state
	 * @param state
	 *            The corresponding state
	 * @return True if the transition is also part of the IDP, false otherwise
	 */
	private boolean isIdpTransition(final L letter, final ArrayList<IcfgLocation> activeIsrLocations,
			final PriorityStatePredicate priorityState) {
		if (activeIsrLocations.isEmpty()) {
			// If no ISR is active, no transition gets filtered out
			return true;
		}
		final var letterPriority = getLetterPriority(letter, priorityState);
		final var maxPrioPair = getLocationMaxPriority(activeIsrLocations, priorityState);
		final var maxIsrLoc = maxPrioPair.getFirst();
		final var maxPriority = maxPrioPair.getSecond();

		final var hasHigherPrio = maxPriority.compareTo(letterPriority) < 0;

		// Returns true if the transition belongs to a higher priority ISR than all currently active ISRs or when the
		// transition belongs the the current max priority ISR
		return hasHigherPrio || letter.getSource() == maxIsrLoc;
	}

	private Pair<IcfgLocation, BigInteger> getLocationMaxPriority(final ArrayList<IcfgLocation> activeIsrLocations,
			final PriorityStatePredicate priorityState) {
		BigInteger maxPrio = BigInteger.ZERO;
		IcfgLocation maxLocation = null;
		for (final IcfgLocation icfgLocation : activeIsrLocations) {
			final var locAnnotation = getInterruptAnnotation(icfgLocation);
			assert locAnnotation != null;
			var locPrio = priorityState.getIRQStatePriority(locAnnotation.getIrq().getNum());
			if (locPrio == null) {
				locPrio = BigInteger.ONE;
			}
			assert maxPrio.compareTo(locPrio) != 0 : "There cannot be two active ISRs with the same priority!";
			if (maxPrio.compareTo(locPrio) < 0) {
				maxPrio = locPrio;
				maxLocation = icfgLocation;
			}
		}
		assert (!BigInteger.ONE.equals(maxPrio)) || activeIsrLocations.size() == 1;
		assert maxLocation != null;
		return new Pair<>(maxLocation, maxPrio);
	}

	private BigInteger getLetterPriority(final L letter, final PriorityStatePredicate priorityState) {
		final var letterAnnotation = getInterruptAnnotation(letter);
		if (letterAnnotation == null) {
			// If letter has no annotation, it is part of the main routine or control code with lowest priority
			return BigInteger.ZERO;
		}
		final var irq = letterAnnotation.getIrq().getNum();
		final var priority = priorityState.getIRQStatePriority(irq);
		if (priority == null) {
			// Default priority is 1
			return BigInteger.ONE;
		}
		assert priority.compareTo(BigInteger.ONE) >= 0 : "Interrupt priorities must be at least 1 or greater";
		return priority;
	}

	private ArrayList<IcfgLocation> getActiveIsrLocations(final PriorityStatePredicate priorityStatePredicate) {
		final var stateIcfgLocations = List.of(priorityStatePredicate.getProgramPoints());
		final var isrLocations = new ArrayList<IcfgLocation>(stateIcfgLocations.size());
		for (final IcfgLocation icfgLocation : stateIcfgLocations) {
			final var annotation = getInterruptAnnotation(icfgLocation);
			if (annotation == null) {
				continue;
			}
			if (annotation.getLocation() == ISRLocation.ENTRY) {
				// If the successor is an entry edge, the ISR is not active yet
				continue;
			}
			isrLocations.add(icfgLocation);
		}
		return isrLocations;
	}

	private InterruptAnnotation getInterruptAnnotation(final IElement element) {
		return mInterruptAnnotations.computeIfAbsent(element, e -> InterruptAnnotation.getAnnotation(e));
	}

	private SetPriorityAnnotation getSetPriorityAnnotation(final IElement element) {
		return mSetPriorityAnnotations.computeIfAbsent(element, e -> SetPriorityAnnotation.getAnnotation(e));
	}

	private PriorityStatePredicate toPriorityStatePredicate(final IPredicate predicate) {
		if (predicate instanceof final PriorityStatePredicate priorityStatePredicate) {
			return priorityStatePredicate;
		}
		throw new IllegalArgumentException("The function expects a priority state predicate");
	}

	@Override
	public Set<L> lettersInternal(final IPredicate state) {
		final var priorityState = toPriorityStatePredicate(state);
		final var underlyingState = priorityState.getUnderlying();
		final var activeIsrLocs = getActiveIsrLocations(priorityState);
		if (activeIsrLocs.isEmpty()) {
			return mFiniteAutomaton.lettersInternal(underlyingState);
		}
		return mLettersInternal.computeIfAbsent(state, s -> mFiniteAutomaton.lettersInternal(underlyingState).stream()
				.filter(l -> isIdpTransition(l, activeIsrLocs, priorityState)).collect(Collectors.toSet()));
	}

	@Override
	public VpAlphabet<L> getVpAlphabet() {
		return mFiniteAutomaton.getVpAlphabet();
	}

	@Override
	public IPredicate getEmptyStackState() {
		return mStateFactory.createEmptyStackState();
	}

	@Override
	public Iterable<IPredicate> getInitialStates() {
		final var priorityStates = new HashSet<IPredicate>();
		for (final IPredicate initS : mFiniteAutomaton.getInitialStates()) {
			priorityStates.add(mStateFactory.getOrCreatePriorityState((IMLPredicate) initS, new HashMap<>()));
		}
		return priorityStates;
	}

	@Override
	public boolean isInitial(final IPredicate state) {
		final var prioState = toPriorityStatePredicate(state);
		return mFiniteAutomaton.isInitial(prioState.getUnderlying()) && prioState.getStatePriorities().isEmpty();
	}

	@Override
	public boolean isFinal(final IPredicate state) {
		return mFiniteAutomaton.isFinal(toPriorityStatePredicate(state).getUnderlying());
	}

	@Override
	public int size() {
		// TODO: Size can be larger than the underlying automaton due to multiple State x Priorities combinations. What
		// should we return here? Number of (currently) constructed states by the factory?
		return mFiniteAutomaton.size();
	}

	@Override
	public String sizeInformation() {
		return mFiniteAutomaton.sizeInformation();
	}

	@Override
	public Iterable<OutgoingCallTransition<L, IPredicate>> callSuccessors(final IPredicate state, final L letter) {
		return Collections.emptySet();
	}

	@Override
	public Iterable<OutgoingReturnTransition<L, IPredicate>> returnSuccessors(final IPredicate state,
			final IPredicate hier, final L letter) {
		return Collections.emptySet();
	}

	/**
	 * Class for wrapped automata states comprised of a state from the underlying automaton and a priority mapping for
	 * the ISRs/Threads of the state.
	 */
	public static class PriorityStatePredicate extends AnnotatedMLPredicate<Map<Integer, BigInteger>> {

		protected PriorityStatePredicate(final IMLPredicate underlying, final Map<Integer, BigInteger> annotation) {
			super(underlying, Map.copyOf(annotation));
		}

		public Map<Integer, BigInteger> getStatePriorities() {
			return mAnnotation;
		}

		public BigInteger getIRQStatePriority(final Integer irq) {
			return mAnnotation.get(irq);
		}
	}

	/**
	 * State factory for PriorityStatePredicate which ensures unique/canonical state objects for each pair of control
	 * state and priority mapping.
	 */
	private class PriorityStateFactory implements IEmptyStackStateFactory<IPredicate> {
		private final IPredicate mEmptyStack;
		private final Map<Pair<IMLPredicate, Map<Integer, BigInteger>>, PriorityStatePredicate> mPriorityStates =
				new HashMap<>();

		private final HashRelation<List<Integer>, PriorityStatePredicate> mPriorityOrderToStatePredicate =
				new HashRelation<>();

		public PriorityStateFactory(final IPredicate emptyStack) {
			mEmptyStack = emptyStack;
		}

		public PriorityStatePredicate getOrCreatePriorityState(final IMLPredicate state,
				final Map<Integer, BigInteger> priorities) {
			return mPriorityStates.computeIfAbsent(new Pair<>(state, Map.copyOf(priorities)),
					p -> new PriorityStatePredicate(p.getFirst(), p.getSecond()));
		}

		@Override
		public IPredicate createEmptyStackState() {
			return mEmptyStack;
		}

		private List<Integer> getPriorityOrder(final Map<Integer, BigInteger> priorities) {
			return priorities.keySet().stream().sorted(Comparator.<Integer, BigInteger> comparing(priorities::get)
					.reversed().thenComparingInt(Integer::intValue)).toList();
		}

		private boolean areOrderEquivalent(final IMLPredicate state, final Map<Integer, BigInteger> priorities,
				final PriorityStatePredicate other) {
			if (!state.equals(other.getUnderlying())) {
				return false;
			}
			final var letters = mFiniteAutomaton.getAlphabet();
			for (final L letter : letters) {
				if (getSetPriorityAnnotation(letter) == null) {
					continue;
				}
				if (getSuccessorOrder(letter, priorities)
						.equals(getSuccessorOrder(letter, other.getStatePriorities()))) {
					return false;
				}
			}
			return true;
		}

		private List<Integer> getSuccessorOrder(final L letter, final Map<Integer, BigInteger> priorities) {
			final var priorityAnnotation = getSetPriorityAnnotation(letter);
			assert priorityAnnotation != null;
			final var newPriorities = Map.copyOf(priorities);
			newPriorities.put(priorityAnnotation.getIrqIndex(), priorityAnnotation.getPriority());
			return getPriorityOrder(newPriorities);
		}
	}
}
