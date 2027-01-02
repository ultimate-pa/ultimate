/*
 * Copyright (C) 2027 Dominik Klumpp (klumpp@lix.polytechnique.fr)
 * Copyright (C) 2027 Ecole Polytechnique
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

import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.Collection;
import java.util.Deque;
import java.util.HashMap;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import java.util.stream.IntStream;

import com.github.javabdd.BDD;
import com.github.javabdd.BDDFactory;
import com.github.javabdd.BDDFactory.ReorderMethod;
import com.github.javabdd.BDDPairing;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryServices;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.util.IDfsBookkeeping;

/**
 * A variant of {@link de.uni_freiburg.informatik.ultimate.util.DfsBookkeeping} targeted at checking emptiness of AFAs.
 *
 * The class takes the subset simulation between sets of AFA states into account when determining if a given set of
 * states should be considered already visited.
 *
 * Moreover, it automatically computes an "emptiness core" of a visited state set: a small subset whose language is
 * already empty. In the future, all state sets that contain this core are considered visited.
 *
 * NOTE: The class does not yet support the "loop head" bookkeeping needed to determine "complete" backtracks. To be
 * safe, all backtracks are thus considered to be incomplete.
 *
 * @param <L>
 *            the type of letters
 * @param <S>
 *            the type of AFA states
 */
public class BddBasedAntichainDfsBookkeeping<L, S> implements IDfsBookkeeping<L, Set<S>> {
	// Set this to one of the other constants in BDDFactory to enable automatic reordering when the size of the mVisited
	// BDD grows too large.
	// TODO This is currently mostly helpful to see the potential of reordering. Performance-wise, it is not a solution.
	// TODO Solve the BDD size issue, and then possibly remove this automatic reordering functionality.
	private static final ReorderMethod AUTOMATIC_REORDER_METHOD = BDDFactory.REORDER_NONE;

	private final AutomataLibraryServices mServices;
	private final ILogger mLogger;

	private final IAlternatingFiniteAutomaton<L, S> mAfa;

	private final BddFactory<Variable<S>> mFactory;
	private final BddFactory<S> mUnprimedFactory;
	private final BddFactory<S> mPrimedFactory;
	private final BDDPairing mUnprimedToPrimed;

	// The visited BDD is final but will be mutated
	private final BDD mVisited;
	private int mVisitedCounter;
	private final Deque<StackEntry<L, S>> mStack = new ArrayDeque<>();

	// Dynamic threshold used for reordering.
	private int mReorderThreshold = 10_000;

	public BddBasedAntichainDfsBookkeeping(final AutomataLibraryServices services,
			final IAlternatingFiniteAutomaton<L, S> afa) {
		mServices = services;
		mLogger = mServices.getLoggingService().getLogger(BddBasedAntichainDfsBookkeeping.class);

		mAfa = afa;

		mFactory = BddFactory.create();
		mUnprimedFactory = mFactory.withRenaming(Variable.Unprimed::new);
		mPrimedFactory = mFactory.withRenaming(Variable.Primed::new);
		mUnprimedToPrimed = mFactory.getManager().makePair();

		mVisited = mUnprimedFactory.getFalse();
	}

	@Override
	public boolean hasStarted() {
		return !mVisited.isZero();
	}

	@Override
	public boolean isStackEmpty() {
		return mStack.isEmpty();
	}

	@Override
	public boolean isVisited(final Set<S> node) {
		// TODO We are checking satisfaction here. What is a good implementation?
		final var nodeCube = cube(node, mUnprimedFactory);
		try {
			return BddFactory.entails(nodeCube, mVisited);
		} finally {
			nodeCube.free();
		}
	}

	@Override
	public Set<S> peek() {
		return mStack.peek().node();
	}

	@Override
	public boolean push(final Set<S> node, final L incomingLabel) {
		mStack.push(new StackEntry<>(node, incomingLabel, new HashMap<>()));
		mVisitedCounter++;

		final var nodeCube = cube(node, mUnprimedFactory);
		return markVisited(nodeCube);
	}

	@Override
	public boolean updateLoopHeadOnStack(final Set<S> node, final Set<S> successor) {
		// TODO #loopHeads loop head functionality is not yet supported

		// The successor is considered to be "on stack" if any node on the stack is a subset of the successor.
		return mStack.stream().anyMatch(entry -> successor.containsAll(entry.node()));
	}

	@Override
	public void backPropagateLoopHead(final Set<S> current, final Set<S> successor) {
		// TODO #loopHeads loop head functionality is not yet supported
	}

	@Override
	public boolean backtrack() {
		final StackEntry<L, S> backtrackedEntry = mStack.pop();
		assert isVisited(backtrackedEntry.node()) : "stack node must have been visited";

		// Compute emptiness core for the backtracked set of states
		final BDD coreCube = computeCoreCube(backtrackedEntry.node(), backtrackedEntry.successorCores());
		mLogger.debug("Computed core cube BDD of size %d for node set of size %d: %s", coreCube.nodeCount(),
				backtrackedEntry.node().size(), coreCube);

		if (!isStackEmpty()) {
			// Update the new topmost stack node (the predecessor of the backtracked node).
			final StackEntry<L, S> predecessorEntry = mStack.peek();
			predecessorEntry.addSuccessorCore(backtrackedEntry.incomingLabel(), coreCube.id());
		}

		// Mark the emptiness core (and thus, implicitly, all its supersets) as visited.
		markVisited(coreCube);

		// For now, we claim every backtrack is (potentially) incomplete, to be safe.
		// TODO #loopHeads Once loop head handling is supported, return true when possible.
		return false;
	}

	@Override
	public int getVisitedCount() {
		return mVisitedCounter;
	}

	// Consumes its argument.
	private boolean markVisited(final BDD node) {
		final int oldSize = mVisited.nodeCount();

		final boolean changed;
		final BDD oldVisited = mVisited.id();
		try {
			mVisited.orWith(node);
			changed = !mVisited.equals(oldVisited);
		} finally {
			oldVisited.free();
		}

		automaticReorder(oldSize);
		return changed;
	}

	private void automaticReorder(final int oldSize) {
		final int size = mVisited.nodeCount();
		mLogger.debug("Size of visited BDD: %d (delta: %d)", size, size - oldSize);

		if (size < mReorderThreshold) {
			return;
		}

		if (AUTOMATIC_REORDER_METHOD == BDDFactory.REORDER_NONE) {
			mLogger.warn("Visited BDD size is growing: currently %d nodes", size);
			mReorderThreshold *= 2;
		} else {
			mFactory.getManager().varBlockAll();
			mFactory.getManager().reorder(AUTOMATIC_REORDER_METHOD);
			final int reorderedSize = mVisited.nodeCount();

			mLogger.info("Reordering gain: %d (new size: %d)", size - reorderedSize, reorderedSize);
			mReorderThreshold = Integer.max(mReorderThreshold, reorderedSize * 2);
		}
	}

	private BDD computeCoreCube(final Set<S> node, final Map<L, BDD> successorCores) {
		mLogger.debug("Computing core for %s", node);

		// Add at least one non-accepting state to the core.
		final BDD acceptanceCore = node.stream().filter(Predicate.not(mAfa::isFinal)).map(mUnprimedFactory::variable)
				.collect(mUnprimedFactory.toDisjunction());
		mLogger.debug("acceptance core BDD: %s", acceptanceCore);
		assert checkCoreBDD(acceptanceCore, "acceptance core");

		// Add sufficient states to the core such that each letter is guaranteed to reach a core of one of the
		// successors of the entire node (for the same letter).
		final BDD successorsCore =
				mAfa.getAlphabet().stream().map(letter -> letterCore(node, letter, successorCores.get(letter)))
						.collect(mUnprimedFactory.toConjunction());
		mLogger.debug("successors core BDD: %s", acceptanceCore);
		assert checkCoreBDD(successorsCore, "successors core");

		final BDD coreBDD = acceptanceCore.andWith(successorsCore);
		mLogger.debug("core BDD: %s", coreBDD);
		assert checkCoreBDD(coreBDD, "core");

		final var coreCube = coreBDD.satOne();
		coreBDD.free();
		mLogger.debug("chosen core cube BDD: %s", coreCube);
		assert checkCoreBDD(coreCube, "core cube");

		// TODO If we just return coreBDD, is that all that's needed to avoid this arbitrary choice of assignment?
		// TODO Modulo additional cost due to larger BDDs (?), that would yield a much more powerful algorithm, right?
		return coreCube;
	}

	private BDD letterCore(final Set<S> node, final L letter, final BDD successorCores) {
		// If no successors were found, the letter is disabled or only leads to nodes that are on stack or visited.
		if (successorCores == null) {
			mLogger.debug("computing no-successors core for letter %s", letter);
			final var result = node.stream()
					// TODO may be optimizable with an isEnabled() method in AFAs
					.filter(state -> mAfa.getSuccessors(state, letter, mUnprimedFactory).isZero())
					.map(mUnprimedFactory::variable).collect(mUnprimedFactory.toDisjunction());
			mLogger.debug("no-successors core BDD: %s", result);

			if (result.isZero()) {
				// This should only happen when all successors are on stack or visited.
				// TODO Perhaps add an assertion?
				return mFactory.getTrue();
			}

			assert checkCoreBDD(result, "disabled letter core for " + letter);
			return result;
		}

		// Subtitute all variables in successorCores by their primed counterpart.
		final BDD primedSuccessorCores = primeWith(successorCores);
		final var relevantPrimedVars =
				support(primedSuccessorCores).mapToObj(Integer::valueOf).collect(Collectors.toSet());

		// Encode the transitions for the letter, and construct an implication to the primed successorCores.
		// For performance, transitionEncoding existentially quantifies all primed variables not used in successorCores.
		// This is equivalent to universally quantifying them in the whole implication (see next step).
		final BDD unquantifiedCore = transitionEncoding(node, letter, relevantPrimedVars).impWith(primedSuccessorCores);

		// Universally quantify the remaining primed variables.
		final var usedPrimedVariableSet = mFactory.getManager()
				.makeSet(support(unquantifiedCore)
						.filter(index -> mFactory.getSignature().getVariableName(index) instanceof Variable.Primed<S>)
						.toArray());
		final BDD result = unquantifiedCore.forAll(usedPrimedVariableSet);
		unquantifiedCore.free();
		usedPrimedVariableSet.free();

		mLogger.debug("letter core BDD: %s", result);
		assert checkCoreBDD(result, "letter core for " + letter);
		return result;
	}

	// Assumes the BDD's support contains only unprimed variables. Consumes the passed BDD.
	private BDD primeWith(final BDD bdd) {
		final var supportSet = bdd.support();

		// update mUnprimedToPrimed substitution
		for (final int unprimedIndex : supportSet.toArray()) {
			final var unprimedVariable = (Variable.Unprimed<S>) mFactory.getSignature().getVariableName(unprimedIndex);
			final int primedIndex =
					mFactory.getSignature().getVariableIndex(new Variable.Primed<>(unprimedVariable.state()));
			mUnprimedToPrimed.set(unprimedIndex, primedIndex);
		}
		supportSet.free();

		return bdd.replaceWith(mUnprimedToPrimed);
	}

	private BDD transitionEncoding(final Set<S> node, final L letter, final Set<Integer> relevantPrimedVars) {
		// encode the transition from each state in the set
		final var bdds = node.stream().map(state -> transitionEncoding(state, letter)).toList();

		// Compute the conjunction of BDDs, existentially quantifying all primed variables not in relevantPrimedVars.
		// The quantification is important, as otherwise the BDD size explodes.
		BDD conjunction = mFactory.getTrue();
		final var uselessPrimedVars = mFactory.emptySet();
		for (final BDD bdd : bdds) {
			final var bddUselessPrimedVars = bdd.getFactory()
					.makeSet(support(bdd).filter(index -> !relevantPrimedVars.contains(index)).filter(
							index -> mFactory.getSignature().getVariableName(index) instanceof Variable.Primed<S>)
							.toArray());
			uselessPrimedVars.unionWith(bddUselessPrimedVars);

			conjunction = conjunction.applyEx(bdd, BDDFactory.and, uselessPrimedVars);
			bdd.free();
		}
		uselessPrimedVars.free();

		return conjunction;
	}

	private BDD transitionEncoding(final S state, final L letter) {
		final var succ = mAfa.getSuccessors(state, letter, mPrimedFactory);
		assert usesOnlyPrimedVariables(succ) : "primed factory returns unprimed variables";
		return mUnprimedFactory.variable(state).impWith(succ);
	}

	private boolean usesOnlyPrimedVariables(final BDD bdd) {
		return support(bdd).mapToObj(mFactory.getSignature()::getVariableName)
				.allMatch(Variable.Primed.class::isInstance);
	}

	private static <X> BDD cube(final Collection<X> node, final BddFactory<X> factory) {
		return node.stream().map(factory::variable).collect(factory.toConjunction());
	}

	private static IntStream support(final BDD bdd) {
		final var support = bdd.support();
		try {
			return Arrays.stream(support.toArray());
		} finally {
			support.free();
		}
	}

	private static boolean checkCoreBDD(final BDD bdd, final String coreType) {
		assert !bdd.isZero() : "could not find " + coreType;
		assert !bdd.isOne() : "found empty " + coreType;
		assert BddFactory.isPositive(bdd) : "non-positive BDD for " + coreType;
		return true;
	}

	private record StackEntry<L, S>(Set<S> node, L incomingLabel, Map<L, BDD> successorCores) {
		private void addSuccessorCore(final L letter, final BDD successorCore) {
			final var disjunction = successorCores().computeIfAbsent(letter, x -> successorCore.getFactory().zero());
			disjunction.orWith(successorCore);
		}
	}

	private sealed interface Variable<S> {
		record Unprimed<S>(S state) implements Variable<S> {
			// simple record
		}

		record Primed<S>(S state) implements Variable<S> {
			// simple record
		}
	}
}
