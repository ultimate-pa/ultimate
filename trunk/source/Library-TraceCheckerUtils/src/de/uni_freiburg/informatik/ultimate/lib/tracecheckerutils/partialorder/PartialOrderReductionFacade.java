/*
 * Copyright (C) 2021 Dominik Klumpp (klumpp@informatik.uni-freiburg.de)
 * Copyright (C) 2021 University of Freiburg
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
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryServices;
import de.uni_freiburg.informatik.ultimate.automata.AutomataOperationCanceledException;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.FilteredStatesNwa;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.CachedPersistentSetChoice;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.ConstantDfsOrder;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.DepthFirstTraversal;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.IDfsOrder;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.IPersistentSetChoice;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.ISleepSetStateFactory;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.MinimalSleepSetReduction;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.MultiPersistentSetChoice;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.PersistentSetReduction;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.SleepSetCoveringRelation;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.multireduction.CachedBudget;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.multireduction.ISleepMapStateFactory;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.multireduction.SleepMapReduction;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.multireduction.SleepMapReduction.IBudgetFunction;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.AutomatonConstructingVisitor;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.CoveringOptimizationVisitor;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.CoveringOptimizationVisitor.CoveringMode;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.DeadEndCollectingSearchVisitor;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.IDeadEndStore;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.IDfsVisitor;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.WrapperVisitor;
import de.uni_freiburg.informatik.ultimate.automata.statefactory.IEmptyStackStateFactory;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IMLPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.LoopLockstepOrder.PredicateWithLastThread;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceBuilder;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;
import de.uni_freiburg.informatik.ultimate.util.statistics.AbstractStatisticsDataProvider;
import de.uni_freiburg.informatik.ultimate.util.statistics.IStatisticsDataProvider;
import de.uni_freiburg.informatik.ultimate.util.statistics.StatisticsData;

/**
 * A facade to simplify interaction with Partial Order Reduction, specifically in the context of verification.
 *
 * @author Dominik Klumpp (klumpp@informatik.uni-freiburg.de)
 *
 * @param <L>
 *            The type of letters occurring in the automata that will be reduced.
 * @param <H>
 *            The type of abstraction levels if abstract independence is used. Arbitrary type otherwise.
 */
public class PartialOrderReductionFacade<L extends IIcfgTransition<?>> {
	// Turn on to prune sleep set states where same program state with smaller sleep set already explored.
	public static final boolean ENABLE_COVERING_OPTIMIZATION = false;

	// Enables the combination of persistent sets up to multiple independence relations.
	public static final boolean ENABLE_MULTI_PERSISTENT_SETS = true;

	public enum OrderType {
		BY_SERIAL_NUMBER, PSEUDO_LOCKSTEP, RANDOM, POSITIONAL_RANDOM, LOOP_LOCKSTEP, IDP_MAIN, IDP_ISR,
		IDP_LOCKSTEP_ALTERNATING, SAME_THREAD
	}

	private final IUltimateServiceProvider mServices;
	private final AutomataLibraryServices mAutomataServices;

	private final PartialOrderMode mMode;
	private final IDfsOrder<L, IPredicate> mDfsOrder;
	private final ISleepSetStateFactory<L, IPredicate, IPredicate> mSleepFactory;
	private final ISleepMapStateFactory<L, IPredicate, IPredicate> mSleepMapFactory;

	private StateSplitter<IPredicate> mStateSplitter;
	private final IDeadEndStore<?, IPredicate> mDeadEndStore;

	private final IIcfg<?> mIcfg;
	private final Collection<? extends IcfgLocation> mErrorLocs;

	private final List<IIndependenceRelation<IPredicate, L>> mIndependenceRelations;
	private IPersistentSetChoice<L, IPredicate> mPersistent;
	private final Function<SleepMapReduction<L, IPredicate, IPredicate>, IBudgetFunction<L, IPredicate>> mGetBudget;

	private final Statistics mStatistics = new Statistics();

	public PartialOrderReductionFacade(final IUltimateServiceProvider services, final PredicateFactory predicateFactory,
			final IIcfg<?> icfg, final Collection<? extends IcfgLocation> errorLocs, final PartialOrderMode mode,
			final OrderType orderType, final long randomOrderSeed,
			final List<IIndependenceRelation<IPredicate, L>> independenceRelations,
			final Function<SleepMapReduction<L, IPredicate, IPredicate>, IBudgetFunction<L, IPredicate>> getBudget,
			final Function<StateSplitter<IPredicate>, IDeadEndStore<?, IPredicate>> getDeadEndStore) {
		mServices = services;
		mAutomataServices = new AutomataLibraryServices(services);

		mMode = mode;
		if (independenceRelations.isEmpty() && mMode != PartialOrderMode.NONE) {
			throw new IllegalArgumentException("Need at least one independence relation");
		}
		if (independenceRelations.size() > 1 && mMode != PartialOrderMode.SLEEP_NEW_STATES
				&& mMode != PartialOrderMode.PERSISTENT_SLEEP_NEW_STATES_FIXEDORDER) {
			throw new IllegalArgumentException("This mode does not support multiple independence relations");
		}
		mIndependenceRelations = new ArrayList<>(independenceRelations);
		mGetBudget = getBudget;

		mSleepFactory = createSleepFactory(predicateFactory);
		mSleepMapFactory = createSleepMapFactory(predicateFactory);
		mDfsOrder = getDfsOrder(orderType, randomOrderSeed, icfg, errorLocs);

		// TODO decouple dead end support from this class
		mDeadEndStore = getDeadEndStore.apply(mStateSplitter);

		mIcfg = icfg;
		mErrorLocs = errorLocs;

		mPersistent = createPersistentSets(mIcfg, mErrorLocs);
	}

	public void replaceIndependence(final int index, final IIndependenceRelation<IPredicate, L> independence) {
		assert 0 <= index && index < mIndependenceRelations.size() : "Unsupported index";
		final IIndependenceRelation<IPredicate, L> oldRelation = mIndependenceRelations.get(index);
		if (Objects.equals(independence, oldRelation)) {
			return;
		}

		mStatistics.reportIndependenceStatistics(oldRelation);
		if (mPersistent != null) {
			mStatistics.reportPersistentSetStatistics(mPersistent);
		}

		mIndependenceRelations.set(index, independence);
		// TODO reuse cached persistent sets of non-replaced relations between iterations!
		mPersistent = createPersistentSets(mIcfg, mErrorLocs);
	}

	public IIndependenceRelation<IPredicate, L> getIndependence(final int index) {
		return mIndependenceRelations.get(index);
	}

	private ISleepSetStateFactory<L, IPredicate, IPredicate>
			createSleepFactory(final PredicateFactory predicateFactory) {
		if (!mMode.hasSleepSets()) {
			return null;
		}
		if (mIndependenceRelations.size() > 1) {
			// We need a sleep map factory instead, see #createSleepMapFactory
			return null;
		}
		final var factory = new SleepSetStateFactoryForRefinement<L>(predicateFactory);
		mStateSplitter = StateSplitter.extend(mStateSplitter, factory::getOriginalState, factory::getSleepSet);
		return factory;
	}

	private ISleepMapStateFactory<L, IPredicate, IPredicate>
			createSleepMapFactory(final PredicateFactory predicateFactory) {
		if (mIndependenceRelations.size() <= 1) {
			return null;
		}
		final var factory = new SleepMapStateFactory<L>(predicateFactory);
		mStateSplitter = StateSplitter.extend(mStateSplitter, factory::getOriginalState,
				p -> new Pair<>(factory.getSleepMap(p), factory.getBudget(p)));
		return factory;
	}

	public ISleepSetStateFactory<L, IPredicate, IPredicate> getSleepFactory() {
		return mSleepFactory;
	}

	public ISleepMapStateFactory<L, IPredicate, IPredicate> getSleepMapFactory() {
		return mSleepMapFactory;
	}

	public IDeadEndStore<?, IPredicate> getDeadEndStore() {
		return mDeadEndStore;
	}

	private IDfsOrder<L, IPredicate> getDfsOrder(final OrderType orderType, final long randomOrderSeed,
			final IIcfg<?> icfg, final Collection<? extends IcfgLocation> errorLocs) {
		return switch (orderType) {
		case BY_SERIAL_NUMBER -> {
			final Set<String> errorThreads =
					errorLocs.stream().map(IcfgLocation::getProcedure).collect(Collectors.toSet());
			yield new ConstantDfsOrder<>(
					Comparator.<L, Boolean> comparing(x -> !errorThreads.contains(x.getPrecedingProcedure()))
							.thenComparing(Comparator.comparing(x -> x.getPrecedingProcedure()))
							.thenComparing(Comparator.comparingInt(Object::hashCode)));
		}
		case IDP_MAIN -> new IDPMainOrder<>(l -> l);
		case IDP_ISR -> new IDPIsrOrder<>(l -> l);
		case IDP_LOCKSTEP_ALTERNATING -> new IDPLockStepAlternating<>(mServices, this::normalizePredicate,
				l -> InterruptAnnotation.getAnnotation(l), new BetterLockstepOrder<>(this::normalizePredicate));
		case SAME_THREAD -> new SameThreadOrder<>(this::normalizePredicate);
		case PSEUDO_LOCKSTEP -> new BetterLockstepOrder<>(this::normalizePredicate);
		case RANDOM -> new RandomDfsOrder<>(randomOrderSeed, false);
		case POSITIONAL_RANDOM -> new RandomDfsOrder<>(randomOrderSeed, true, this::normalizePredicate);
		case LOOP_LOCKSTEP -> {
			final var order =
					new LoopLockstepOrder<L>(icfg, mStateSplitter == null ? null : mStateSplitter::getOriginal);
			mStateSplitter = StateSplitter.extend(mStateSplitter, x -> ((PredicateWithLastThread) x).getUnderlying(),
					x -> ((PredicateWithLastThread) x).getLastThread());
			yield order;
		}
		};
	}

	private IDfsOrder<L, IPredicate> getSerialNumberDfsOrder(final Collection<? extends IcfgLocation> errorLocs) {
		final Set<String> errorThreads = errorLocs.stream().map(IcfgLocation::getProcedure).collect(Collectors.toSet());
		return new ConstantDfsOrder<>(
				Comparator.<L, Boolean> comparing(x -> !errorThreads.contains(x.getPrecedingProcedure()))
						.thenComparing(Comparator.comparing(x -> x.getPrecedingProcedure()))
						.thenComparing(Comparator.comparingInt(Object::hashCode)));
	}

	private final IPersistentSetChoice<L, IPredicate> createPersistentSets(final IIcfg<?> icfg,
			final Collection<? extends IcfgLocation> errorLocs) {
		if (!mMode.hasPersistentSets()) {
			return null;
		}

		// Preliminary support for multiple independence relations
		if (ENABLE_MULTI_PERSISTENT_SETS && mIndependenceRelations.size() > 1) {
			final var persistent = mIndependenceRelations.stream()
					.map(indep -> createPersistentSets(icfg, errorLocs, indep)).collect(Collectors.toList());
			return new MultiPersistentSetChoice<>(persistent, mSleepMapFactory);
		}

		final IIndependenceRelation<IPredicate, L> independence =
				IndependenceBuilder.fromIndependence(mIndependenceRelations.get(0)).ensureUnconditional().build();
		return createPersistentSets(icfg, errorLocs, independence);
	}

	private IPersistentSetChoice<L, IPredicate> createPersistentSets(final IIcfg<?> icfg,
			final Collection<? extends IcfgLocation> errorLocs,
			final IIndependenceRelation<IPredicate, L> independence) {
		final IDfsOrder<IcfgEdge, IPredicate> relevantOrder =
				mMode.hasFixedOrder() ? (IDfsOrder<IcfgEdge, IPredicate>) mDfsOrder : null;

		return (IPersistentSetChoice<L, IPredicate>) new CachedPersistentSetChoice<>(
				new ThreadBasedPersistentSets<>(mServices, icfg,
						(IIndependenceRelation<IPredicate, IcfgEdge>) independence, relevantOrder, errorLocs),
				this::normalizePredicate);
	}

	private Object normalizePredicate(final IPredicate state) {
		if (mMode.hasFixedOrder() && mDfsOrder instanceof LoopLockstepOrder<?>) {
			// For stateful orders, we need to include the chosen order in the normalization if we want to guarantee
			// compatibility of persistent sets.
			return new Pair<>(((IMLPredicate) state).getProgramPoints(), mDfsOrder.getOrder(state));
		}
		return ((IMLPredicate) state).getProgramPoints();
	}

	public IPersistentSetChoice<L, IPredicate> getPersistentSets() {
		return mPersistent;
	}

	public IDfsOrder<L, IPredicate> getDfsOrder() {
		return mDfsOrder;
	}

	/**
	 * Apply POR to a given automaton.
	 *
	 * @param input
	 *            The automaton to which reduction is applied
	 * @param visitor
	 *            A visitor that traverses the reduced automaton
	 * @throws AutomataOperationCanceledException
	 */
	public void apply(final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> input,
			final IDfsVisitor<L, IPredicate> visitor) throws AutomataOperationCanceledException {
		apply(input, visitor, true);
	}

	private void apply(final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> input,
			final IDfsVisitor<L, IPredicate> visitor, final boolean recordDeadEnds)
			throws AutomataOperationCanceledException {

		if (mSleepMapFactory instanceof SleepMapStateFactory<?>) {
			((SleepMapStateFactory<?>) mSleepMapFactory).reset();
		}

		final ITraversal<L, IPredicate> dfsTraversal;
		if (mDeadEndStore == null) {
			// BasicTraversal runs a DFS on a provided automaton.
			dfsTraversal = new BasicTraversal<>(mAutomataServices);
		} else {
			// If dead end support is enabled, wrap the BasicTraversal in a DeadEndPruningTraversal.
			dfsTraversal = new DeadEndPruningTraversal<>(mDeadEndStore, recordDeadEnds,
					new BasicTraversal<>(mAutomataServices));
		}

		// Apply partial order reduction.
		ITraversal<L, IPredicate> traversal = buildReducedTraversal(mMode, dfsTraversal);

		// At the lowest level (before any of the above operations are applied) handle stateful preference orders.
		if (mDfsOrder instanceof final LoopLockstepOrder<L> lockstep) {
			traversal = new StatefulOrderTraversal<>(lockstep, traversal);
		}

		// Traverse the automaton.
		traversal.traverse(input, mDfsOrder, visitor);
	}

	// TODO Maybe this pattern of building traversals can over time replace this class (PartialOrderReductionFacade)
	// which has grown bloated, full of special cases, and inflexible.
	// It remains to see if we can integrate dead end pruning, covering optimizations, stateful orders, state splitters,
	// DPOR, dynamic stratification, etc. into this pattern.
	// Some fields of this class may become fields of the respective ITraversal implementations.
	private ITraversal<L, IPredicate> buildReducedTraversal(final PartialOrderMode mode,
			final ITraversal<L, IPredicate> underlying) {
		return switch (mode) {
		case NONE -> underlying;
		case SLEEP_NEW_STATES -> buildSleepTraversal(underlying);
		case PERSISTENT_SETS -> new PersistentSetTraversal<>(mPersistent, underlying);
		case PERSISTENT_SLEEP_NEW_STATES, PERSISTENT_SLEEP_NEW_STATES_FIXEDORDER ->
				new CompatibilityEnsuringTraversal<>(mPersistent,
						buildSleepTraversal(new PersistentSetTraversal<>(mPersistent, underlying)));
		};
	}

	private ITraversal<L, IPredicate> buildSleepTraversal(final ITraversal<L, IPredicate> underlying) {
		if (mIndependenceRelations.size() > 1) {
			return new SleepMapTraversal<>(mIndependenceRelations, mSleepMapFactory, mGetBudget, underlying);
		}

		assert !mIndependenceRelations.isEmpty() : "Sleep sets require an independence relation";
		final IIndependenceRelation<IPredicate, L> independence = mIndependenceRelations.get(0);
		return new SleepSetTraversal<>(independence, mSleepFactory, underlying);
	}

	private interface ITraversal<L, S> {
		// TODO clarify role of order: is it the DFS order or the preference order?
		void traverse(INwaOutgoingLetterAndTransitionProvider<L, S> automaton, IDfsOrder<L, S> order,
				IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException;
	}

	private record BasicTraversal<L, S>(AutomataLibraryServices automataServices) implements ITraversal<L, S> {
		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton, final IDfsOrder<L, S> order,
				final IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException {
			DepthFirstTraversal.traverse(automataServices, automaton, order, visitor);
		}
	}

	// TODO once we generally support stateful orders, use the given order (which might wrap the lockstep order)
	private record StatefulOrderTraversal<L extends IIcfgTransition<?>>(LoopLockstepOrder<L> lockstep,
			ITraversal<L, IPredicate> underlying) implements ITraversal<L, IPredicate> {
		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> automaton,
				final IDfsOrder<L, IPredicate> order, final IDfsVisitor<L, IPredicate> visitor)
				throws AutomataOperationCanceledException {
			underlying.traverse(lockstep.wrapAutomaton(automaton), order, visitor);
		}
	}

	// TODO Support changing state type from S to reduction state type R by lifting positional order on S to order on R
	private record SleepSetTraversal<L, S>(IIndependenceRelation<S, L> independence,
			ISleepSetStateFactory<L, S, S> sleepFactory, ITraversal<L, S> underlying) implements ITraversal<L, S> {
		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton, final IDfsOrder<L, S> order,
				final IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException {
			final var reduction = new MinimalSleepSetReduction<>(automaton, sleepFactory, independence, order);
			underlying.traverse(reduction, order, visitor);
		}
	}

	// We need this extra layer such that compatibility is ensured before the order reaches SleepTraversal.
	private record CompatibilityEnsuringTraversal<L, S>(IPersistentSetChoice<L, S> persistent,
			ITraversal<L, S> underlying) implements ITraversal<L, S> {
		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton, final IDfsOrder<L, S> order,
				final IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException {
			final var compatibleOrder = PersistentSetReduction.ensureCompatibility(persistent, order);
			underlying.traverse(automaton, compatibleOrder, visitor);
		}
	}

	// TODO Support changing state type from S to reduction state type R
	private record SleepMapTraversal<L, S>(List<IIndependenceRelation<S, L>> independenceRelations,
			ISleepMapStateFactory<L, S, S> sleepMapFactory,
			Function<SleepMapReduction<L, S, S>, IBudgetFunction<L, S>> getBudget, ITraversal<L, S> underlying)
			implements ITraversal<L, S> {
		public SleepMapTraversal {
			assert independenceRelations.size() > 1 : "Sleep maps require multiple independence relations";
		}

		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton, final IDfsOrder<L, S> order,
				final IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException {
			final var reduction = new SleepMapReduction<>(automaton, independenceRelations, order, sleepMapFactory,
					getBudget.andThen(CachedBudget::new));
			underlying.traverse(reduction, order, visitor);
		}
	}

	private record PersistentSetTraversal<L, S>(IPersistentSetChoice<L, S> persistent, ITraversal<L, S> underlying)
			implements ITraversal<L, S> {
		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton, final IDfsOrder<L, S> order,
				final IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException {
			final var reduced = new PersistentSetReduction<>(automaton, persistent);
			underlying.traverse(reduced, order, visitor);
		}
	}

	private record DeadEndPruningTraversal<L, S>(IDeadEndStore<?, S> deadEndStore, boolean recordDeadEnds,
			ITraversal<L, S> underlying) implements ITraversal<L, S> {
		@Override
		public void traverse(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton, final IDfsOrder<L, S> order,
				final IDfsVisitor<L, S> visitor) throws AutomataOperationCanceledException {
			// Record dead-end states (if enabled).
			final var deadEndVisitor =
					recordDeadEnds ? new DeadEndCollectingSearchVisitor<>(visitor, deadEndStore) : visitor;

			// Filter known dead-end states from the automaton
			final var prunedAutomaton = new FilteredStatesNwa<>(automaton, deadEndStore::isDeadEndState);

			underlying.traverse(prunedAutomaton, order, deadEndVisitor);
		}
	}

	/**
	 * Constructs the reduced automaton explicitly.
	 *
	 * @param input
	 *            The automaton to be reduced.
	 * @param emptyStackFactory
	 *            A state factory used for the reduced automaton.
	 * @return An explicit representation of the reduced automaton
	 * @throws AutomataOperationCanceledException
	 *             in case of cancellation or timeout
	 */
	public NestedWordAutomaton<L, IPredicate> constructReduction(
			final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> input,
			final IEmptyStackStateFactory<IPredicate> emptyStackFactory) throws AutomataOperationCanceledException {
		final AutomatonConstructingVisitor<L, IPredicate> visitor;
		if (mStateSplitter != null) {
			visitor = new AutomatonConstructingVisitor<>(x -> input.isInitial(mStateSplitter.getOriginal(x)),
					x -> input.isFinal(mStateSplitter.getOriginal(x)), input.getVpAlphabet(), mAutomataServices,
					emptyStackFactory);
		} else {
			visitor = new AutomatonConstructingVisitor<>(input, mAutomataServices, emptyStackFactory);
		}
		apply(input, visitor, false);
		return visitor.getReductionAutomaton();
	}

	public NestedWordAutomaton<L, IPredicate> constructReduction(
			final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> abstraction,
			final Predicate<IPredicate> isAccepting) throws AutomataOperationCanceledException {
		final IDfsVisitor<L, IPredicate> buildVisitor = createBuildVisitor(abstraction.getVpAlphabet(), isAccepting);
		apply(abstraction, buildVisitor, false);
		AutomatonConstructingVisitor<L, IPredicate> builder;
		if (buildVisitor instanceof WrapperVisitor<?, ?, ?>) {
			builder = (AutomatonConstructingVisitor<L, IPredicate>) ((WrapperVisitor<L, IPredicate, ?>) buildVisitor)
					.getBaseVisitor();
		} else {
			builder = (AutomatonConstructingVisitor<L, IPredicate>) buildVisitor;
		}
		return builder.getReductionAutomaton();
	}

	private IDfsVisitor<L, IPredicate> createBuildVisitor(final VpAlphabet<L> alphabet,
			final Predicate<IPredicate> isAccepting) {
		IDfsVisitor<L, IPredicate> visitor = new AutomatonConstructingVisitor<>(x -> false, isAccepting, alphabet,
				new AutomataLibraryServices(mServices), mSleepFactory);

		if (getDfsOrder() instanceof BetterLockstepOrder<?, ?>) {
			visitor = ((BetterLockstepOrder<L, IPredicate>) getDfsOrder()).wrapVisitor(visitor);
		}

		if (ENABLE_COVERING_OPTIMIZATION) {
			visitor = new CoveringOptimizationVisitor<>(visitor, new SleepSetCoveringRelation<>(mSleepFactory),
					CoveringMode.PRUNE);
		}
		return visitor;
	}

	public IStatisticsDataProvider getStatistics() {
		for (final var relation : mIndependenceRelations) {
			mStatistics.reportIndependenceStatistics(relation);
		}
		if (mPersistent != null) {
			mStatistics.reportPersistentSetStatistics(mPersistent);
		}
		return mStatistics;
	}

	private static final class Statistics extends AbstractStatisticsDataProvider {
		private int mIndependenceStatisticsCounter;
		private int mPersistentSetStatisticsCounter;

		private void reportIndependenceStatistics(final IIndependenceRelation<?, ?> relation) {
			final StatisticsData data = new StatisticsData();
			data.aggregateBenchmarkData(relation.getStatistics());
			mIndependenceStatisticsCounter++;
			include("Independence relation #" + mIndependenceStatisticsCounter + " benchmarks", () -> data);
		}

		private void reportPersistentSetStatistics(final IPersistentSetChoice<?, ?> persistent) {
			final StatisticsData data = new StatisticsData();
			data.aggregateBenchmarkData(persistent.getStatistics());
			mPersistentSetStatisticsCounter++;
			include("Persistent sets #" + mPersistentSetStatisticsCounter + " benchmarks", () -> data);
		}
	}

	public StateSplitter<IPredicate> getStateSplitter() {
		return mStateSplitter;
	}

	/**
	 * Helper class to split states of reduction automata into the original state (i.e., the state of the input
	 * automaton) and extra information added by reduction algorithms.
	 *
	 * @author Dominik Klumpp (klumpp@informatik.uni-freiburg.de)
	 *
	 * @param <S>
	 */
	public static class StateSplitter<S> {
		private final Function<S, S> mGetOriginal;
		private final Function<S, Object> mGetExtraInfo;

		public StateSplitter(final Function<S, S> getOriginal, final Function<S, Object> getExtraInfo) {
			mGetOriginal = Objects.requireNonNull(getOriginal);
			mGetExtraInfo = Objects.requireNonNull(getExtraInfo);
		}

		public S getOriginal(final S t) {
			return mGetOriginal.apply(t);
		}

		public Object getExtraInfo(final S t) {
			return mGetExtraInfo.apply(t);
		}

		static <T> StateSplitter<T> extend(final StateSplitter<T> first, final Function<T, T> newGetOriginal,
				final Function<T, Object> newGetExtraInfo) {
			assert newGetOriginal != null;
			assert newGetExtraInfo != null;
			if (first == null) {
				return new StateSplitter<>(newGetOriginal, newGetExtraInfo);
			}
			return new StateSplitter<>(first.mGetOriginal.andThen(newGetOriginal),
					addExtraInfo(first.mGetOriginal, first.mGetExtraInfo, newGetExtraInfo));
		}

		private static <T> Function<T, Object> addExtraInfo(final Function<T, T> oldGetOriginal,
				final Function<T, Object> oldGetInfo, final Function<T, Object> newGetInfo) {
			return x -> new Pair<>(oldGetInfo.apply(x), newGetInfo.apply(oldGetOriginal.apply(x)));
		}
	}
}
