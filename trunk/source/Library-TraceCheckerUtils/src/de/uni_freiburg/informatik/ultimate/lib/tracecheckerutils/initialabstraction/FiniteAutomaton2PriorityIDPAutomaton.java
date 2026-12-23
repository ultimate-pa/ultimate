package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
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
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

public class FiniteAutomaton2PriorityIDPAutomaton<L extends IIcfgTransition<?>>
		implements INwaOutgoingLetterAndTransitionProvider<L, IPredicate> {
	private final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> mFiniteAutomaton;
	private final Function<IPredicate, IcfgLocation[]> mState2LocationsFunction;
	private final PriorityStateFactory mStateFactory;
	private final Map<IElement, InterruptAnnotation> mInterruptAnnotations = new HashMap<>();
	private final Map<IPredicate, Set<L>> mLettersInternal = new HashMap<>();

	/**
	 * Construct an IDP-DFA which supports priorities between ISRs and dynamic priority changes
	 *
	 * @param operand
	 *            Underlying automaton representing the program
	 * @param state2Locations
	 *            Function that maps states of the operand to Icfg locations of the original program
	 */
	public FiniteAutomaton2PriorityIDPAutomaton(final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> operand,
			final Function<IPredicate, IcfgLocation[]> state2Locations) {
		mFiniteAutomaton = operand;
		mState2LocationsFunction = state2Locations;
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
		final var letterPrioAnnotation = SetPriorityAnnotation.getAnnotation(letter);
		final var newPriorities = new HashMap<>(predState.getStatePriorities());
		if (letterPrioAnnotation != null) {
			newPriorities.put(letterPrioAnnotation.getIrqIndex(), letterPrioAnnotation.getPriority());
		}
		final var underlyingSucc = mFiniteAutomaton.internalSuccessors(predState.getUnderlying(), letter);
		final Set<OutgoingInternalTransition<L, IPredicate>> outgoingTransitions = new HashSet<>();
		for (final OutgoingInternalTransition<L, IPredicate> outgoingInternalTransition : underlyingSucc) {
			final var newState = mStateFactory
					.getOrCreatePriorityState((IMLPredicate) outgoingInternalTransition.getSucc(), newPriorities);
			assert newState != null;
			outgoingTransitions.add(new OutgoingInternalTransition<>(letter, newState));
		}
		return outgoingTransitions;
	}

	/**
	 * Check whether the transition of the underlying automaton is also a successor of the state for the IDP transition
	 * function.
	 *
	 * @param transition
	 *            Outgoing transition of the state
	 * @param state
	 *            The corresponding state
	 * @return True if the transition is also part of the IDP, false otherwise
	 */
	private boolean isIdpTransition(final L letter, final ArrayList<IcfgLocation> activeIsrLocations,
			final PriorityStatePredicate priorityState) {
		// If no ISR is active, no transition gets filtered out
		if (activeIsrLocations.isEmpty()) {
			return true;
		}
		final var letterPriority = getLetterPriority(letter, priorityState);
		final var maxPrioPair = getLocationMaxPriority(activeIsrLocations, priorityState);
		final var maxIsrLoc = maxPrioPair.getFirst();
		final var maxPriority = maxPrioPair.getSecond();

		final var hasHigherPrio = maxPriority.compareTo(letterPriority) < 0;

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
		return priority;
	}

	private ArrayList<IcfgLocation> getActiveIsrLocations(final IPredicate state) {
		final var stateIcfgLocations = List.of(mState2LocationsFunction.apply(state));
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
		final var activeIsrLocs = getActiveIsrLocations(underlyingState);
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
	 * State factory for PriorityStatePredicate which ensures unique state objects for each pair of control state and
	 * priority mapping.
	 */
	public class PriorityStateFactory implements IEmptyStackStateFactory<IPredicate> {
		private final IPredicate mEmptyStack;
		private final Map<Pair<IMLPredicate, Map<Integer, BigInteger>>, PriorityStatePredicate> mPriorityStates =
				new HashMap<>();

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
	}
}
