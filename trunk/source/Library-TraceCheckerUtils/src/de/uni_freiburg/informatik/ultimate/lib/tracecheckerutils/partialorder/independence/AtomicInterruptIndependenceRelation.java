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

import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.ISymbolicIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.InterruptRegionAnnotator.RegionInfo;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.StatementWordAction;

/**
 * Independence class for interrupt-driven programs where an interrupt consisting of possibly multiple statements gets
 * executed atomically. Checks independence for interrupt and non-interrupt transitions in a way, that they only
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

	private final IUltimateServiceProvider mServices;
	private final ILogger mLogger;
	private final ManagedScript mManagedScript;
	private final Map<RegionInfo, StatementWordAction> mWordActions = new IdentityHashMap<>();
	private final Map<Set<IAction>, Dependence> mPairwiseIndependence = new HashMap<>();

	private final IIndependenceRelation<S, IAction> mUnderlying;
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
			final ManagedScript script, final IIndependenceRelation<S, IAction> underlying, final IIcfg<?> icfg) {
		this(services, logger, script, underlying, icfg, Map.of());
	}

	/** Uses validated ISR regions when available and supports annotation traversal for legacy graphs. */
	public AtomicInterruptIndependenceRelation(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript script, final IIndependenceRelation<S, IAction> underlying, final IIcfg<?> icfg,
			final Map<IIcfgTransition<?>, RegionInfo> regions) {
		mServices = services;
		mLogger = logger;
		mManagedScript = script;

		mRegions = regions;
		mUnderlying = underlying;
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
		// Fork and join edges change thread control locations beyond their transformulas.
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
				return getPairwiseIndependence(regionA, regionB, guardA, guardB);
			}

			final var wordA = mWordActions.computeIfAbsent(infoA, this::constructWordAction);
			final var wordB = mWordActions.computeIfAbsent(infoB, this::constructWordAction);
			return mUnderlying.isIndependent(state, wordA, wordB);
		}
		return getPairwiseIndependence(regionA, regionB, guardA, guardB);
	}

	private StatementWordAction constructWordAction(final RegionInfo info) {
		final var procedure = info.guard().getPrecedingProcedure();
		return new StatementWordAction(mServices, mLogger, mManagedScript, constructRegionsTraces(info), procedure,
				procedure);
	}

	private Dependence getPairwiseIndependence(final Set<L> regionA, final Set<L> regionB, final IAction guardA,
			final IAction guardB) {
		final var cached = mPairwiseIndependence.get(Set.of(guardA, guardB));
		if (cached != null) {
			return cached;
		}
		final var res = compareRegionMembers(regionA, regionB);
		mPairwiseIndependence.put(Set.of(guardA, guardB), res);
		return res;
	}

	private Dependence compareRegionMembers(final Set<L> regionA, final Set<L> regionB) {
		for (final L left : regionA) {
			for (final L right : regionB) {
				if (mUnderlying.isIndependent(null, left, right) != Dependence.INDEPENDENT) {
					return Dependence.DEPENDENT;
				}
			}
		}
		return Dependence.INDEPENDENT;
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
