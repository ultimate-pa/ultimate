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
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Function;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.ISymbolicIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.InterruptRegionAnnotator.RegionInfo;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.StatementWordAction;
import de.uni_freiburg.informatik.ultimate.util.datastructures.DataStructureUtils;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ImmutableList;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

/**
 * Independence class for interrupt-driven programs where an interrupt consisting of possibly multiple statements gets
 * executed atomically. Checks independence for interrupt and non-interrupt transitions in a way, such that they only
 * commute, if the whole interrupt commutes with the non-interrupt transition. If both transitions are not part of any
 * ISR, the underlying independence is applied.
 *
 * @param <S>
 *            The type of states of the underlying automaton
 * @param <L>
 *            The type of transitions of the underlying automaton
 */
public class AtomicInterruptIndependenceRelation<S, L extends IIcfgTransition<?>>
		implements IIndependenceRelation<S, L> {
	private static final boolean USE_CONTEXT_IN_PAIRWISE_INDEPENDENCE = true;

	private final IUltimateServiceProvider mServices;
	private final ILogger mLogger;
	private final ManagedScript mManagedScript;
	private final Map<RegionInfo, StatementWordAction> mWordActions = new IdentityHashMap<>();
	private final Map<S, Map<Pair<IAction, IAction>, Dependence>> mPairwiseIndependence = new HashMap<>();

	private final IIndependenceRelation<S, IAction> mUnderlying;
	private final Function<S, ImmutableList<IPredicate>> mGetContextConjuncts;
	private Function<List<IPredicate>, S> mConstructConjunctedContext;
	private final Map<IElement, Boolean> mHasInterruptAnnotation = new HashMap<>();
	private final Map<IElement, InterruptAnnotation> mInterruptAnnotation = new HashMap<>();
	private final Map<IIcfgTransition<?>, RegionInfo> mRegions;

	/**
	 * Constructor for an AtomicInterruptIndependenceRelation for the program represented as ICFG and wrt. the
	 * underlying independence relation. The resulting independence relation checks for independence of the whole isr
	 * instead of just the single statement if at least one of the two statements is part of an isr and returns the
	 * independence of underlying in all other cases.
	 *
	 * @param underlying
	 *            Independence relation to be modified wrt. interrupts
	 * @param icfg
	 *            ICFG of the IDP annotated with InterruptAnnotations
	 */
	public AtomicInterruptIndependenceRelation(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript script, final IIndependenceRelation<S, IAction> underlying,
			final Function<S, ImmutableList<IPredicate>> contextToConjuncts,
			final Function<List<IPredicate>, S> conjunctContext) {
		this(services, logger, script, underlying, Map.of(), contextToConjuncts, conjunctContext);
	}

	public AtomicInterruptIndependenceRelation(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript script, final IIndependenceRelation<S, IAction> underlying,
			final Map<IIcfgTransition<?>, RegionInfo> regions,
			final Function<S, ImmutableList<IPredicate>> contextToConjuncts,
			final Function<List<IPredicate>, S> conjunctContext) {
		mServices = services;
		mLogger = logger;
		mManagedScript = script;

		mRegions = regions;
		mUnderlying = underlying;
		mGetContextConjuncts = contextToConjuncts;
		mConstructConjunctedContext = conjunctContext;
	}

	@Override
	public boolean isSymmetric() {
		return mUnderlying.isSymmetric();
	}

	@Override
	public boolean isConditional() {
		return mUnderlying.isConditional();
	}

	@Override
	public Dependence isIndependent(final S state, final L a, final L b) {
		// Fork and join edges are always dependent
		if (fromSameThread(a, b) || !succOfSameThread(a) || !succOfSameThread(b)) {
			return Dependence.DEPENDENT;
		}
		if (isNonISRTransition(a) && isNonISRTransition(b)) {
			return mUnderlying.isIndependent(state, a, b);
		}
		return getInterruptDependence(state, a, b);
	}

	private boolean fromSameThread(final L a, final L b) {
		return Objects.equals(a.getPrecedingProcedure(), b.getPrecedingProcedure());
	}

	private boolean succOfSameThread(final L a) {
		return Objects.equals(a.getPrecedingProcedure(), a.getSucceedingProcedure());
	}

	private boolean isNonISRTransition(final L a) {
		return !hasInterruptAnnotation(a);
	}

	private Dependence getInterruptDependence(final S state, final L a, final L b) {
		assert mRegions.containsKey(a) || mRegions.containsKey(b);
		return compareRegions(state, a, b);
	}

	@SuppressWarnings("unchecked")
	private Dependence compareRegions(final S state, final L a, final L b) {
		final var infoA = mRegions.get(a);
		final var infoB = mRegions.get(b);
		final var regionA = infoA == null ? Set.of(a) : (Set<L>) infoA.members();
		final var regionB = infoB == null ? Set.of(b) : (Set<L>) infoB.members();

		final var guardA = infoA == null ? a : infoA.guard();
		final var guardB = infoB == null ? b : infoB.guard();

		if (infoA != null && infoB != null && !infoA.containsLoop() && !infoB.containsLoop()) {
			final boolean needsComposition = !mWordActions.containsKey(infoA) || !mWordActions.containsKey(infoB);

			if (needsComposition && mManagedScript.isLocked() && !mManagedScript.requestLockRelease()) {
				return getPairwiseIndependence(state, regionA, regionB, guardA, guardB);
			}

			final var wordA = mWordActions.computeIfAbsent(infoA, this::constructWordAction);
			final var wordB = mWordActions.computeIfAbsent(infoB, this::constructWordAction);
			return mUnderlying.isIndependent(state, wordA, wordB);
		}
		return getPairwiseIndependence(state, regionA, regionB, guardA, guardB);
	}

	private StatementWordAction constructWordAction(final RegionInfo info) {
		final var procedure = info.guard().getPrecedingProcedure();
		return new StatementWordAction(mServices, mLogger, mManagedScript, constructRegionsTraces(info), procedure,
				procedure);
	}

	private Dependence getPairwiseIndependence(final S state, final Set<L> regionA, final Set<L> regionB,
			final IAction guardA, final IAction guardB) {
		final var guardPair = new Pair<>(guardA, guardB);
		if (getCachedUnconditionalPairwiseDependence(guardPair) == Dependence.INDEPENDENT) {
			return Dependence.INDEPENDENT;
		}
		final var contextCache = mPairwiseIndependence.get(state);
		var cached = contextCache != null ? contextCache.get(guardPair) : null;
		if (cached == null && isSymmetric()) {
			cached = contextCache != null ? contextCache.get(new Pair<>(guardB, guardA)) : null;
		}
		if (cached != null) {
			return cached;
		}
		S context = null;
		if (USE_CONTEXT_IN_PAIRWISE_INDEPENDENCE) {
			context = constructIndependentContext(state, regionA, regionB);
		}
		final var res = compareRegionMembers(context, regionA, regionB);
		assert res != null;
		mPairwiseIndependence.computeIfAbsent(state, s -> new HashMap<>()).put(new Pair<>(guardA, guardB), res);
		if (context != state) {
			mPairwiseIndependence.computeIfAbsent(context, s -> new HashMap<>()).put(new Pair<>(guardA, guardB), res);
		}
		return res;
	}

	private Dependence getCachedUnconditionalPairwiseDependence(final Pair<IAction, IAction> guardsAB) {
		final var uncondCache = mPairwiseIndependence.get(null);
		if (uncondCache == null) {
			return Dependence.UNKNOWN;
		}
		var independence = uncondCache.get(guardsAB);
		if (independence == null && isSymmetric()) {
			independence = uncondCache.get(new Pair<>(guardsAB.getSecond(), guardsAB.getFirst()));
		}
		if (independence == null) {
			return Dependence.UNKNOWN;
		}
		return independence;
	}

	private Dependence compareRegionMembers(final S state, final Set<L> regionA, final Set<L> regionB) {
		for (final L left : regionA) {
			for (final L right : regionB) {
				if (mUnderlying.isIndependent(state, left, right) != Dependence.INDEPENDENT) {
					return Dependence.DEPENDENT;
				}
			}
		}
		return Dependence.INDEPENDENT;
	}

	private S constructIndependentContext(final S state, final Set<L> regionA, final Set<L> regionB) {
		if (state == null) {
			return null;
		}
		final var regionVarsA =
				regionA.stream().flatMap(t -> TransFormula.collectAllProgramVars(t.getTransformula()).stream())
						.collect(Collectors.toSet());
		final var regionVarsB =
				regionB.stream().flatMap(t -> TransFormula.collectAllProgramVars(t.getTransformula()).stream())
						.collect(Collectors.toSet());
		final var interruptVars = DataStructureUtils.union(regionVarsA, regionVarsB);
		final var independentConjuncts = getIndependentConjuncts(state, interruptVars);
		if (independentConjuncts.isEmpty()) {
			return null;
		}
		return mConstructConjunctedContext.apply(independentConjuncts);
	}

	private ImmutableList<IPredicate> getIndependentConjuncts(final S state, final Set<IProgramVar> interruptVars) {
		Objects.requireNonNull(state);
		final List<IPredicate> independentConjuncts = new ArrayList<>();
		final var conjuncts = mGetContextConjuncts.apply(state);
		for (final IPredicate predicate : conjuncts) {
			if (DataStructureUtils.haveEmptyIntersection(interruptVars, predicate.getVars())) {
				independentConjuncts.add(predicate);
			}
		}
		return new ImmutableList<>(independentConjuncts);
	}

	private static Set<List<IAction>> constructRegionsTraces(final RegionInfo regionInfo) {
		final Set<List<IAction>> traces = new HashSet<>();
		final var members = regionInfo.members();
		final var guard = regionInfo.guard();
		final ArrayDeque<List<IIcfgTransition<?>>> bfsQueue = new ArrayDeque<>();
		bfsQueue.offer(List.of(guard));
		while (!bfsQueue.isEmpty()) {
			final var currentList = bfsQueue.poll();
			final var lastStep = currentList.getLast();
			final var succTransitions = lastStep.getTarget().getOutgoingEdges();
			if (succTransitions.isEmpty()) {
				traces.add(List.<IAction> copyOf(currentList));
			}
			for (final IIcfgTransition<?> iIcfgTransition : succTransitions) {
				if (!members.contains(iIcfgTransition)) {
					traces.add(List.<IAction> copyOf(currentList));
					continue;
				}
				if (currentList.contains(iIcfgTransition)) {
					// TODO: Is this necessary and when does it happen?
					assert iIcfgTransition == regionInfo.guard();
					traces.add(List.<IAction> copyOf(currentList));
					continue;
				}
				final var nextList = new ArrayList<>(currentList);
				nextList.add(iIcfgTransition);
				bfsQueue.offer(nextList);
			}
		}
		return traces;
	}

	private boolean hasInterruptAnnotation(final IElement element) {
		return mHasInterruptAnnotation.computeIfAbsent(element,
				e -> mInterruptAnnotation.computeIfAbsent(e, e1 -> InterruptAnnotation.getAnnotation(e1)) != null);
	}

	@Override
	public ISymbolicIndependenceRelation<L, S> getSymbolicRelation() {
		throw new UnsupportedOperationException();
	}
}
