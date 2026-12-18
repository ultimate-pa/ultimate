/*
 * Copyright (C) 2026 Marcel Ebbinghaus
 * Copyright (C) 2026 Dominik Klumpp (klumpp@lix.polytechnique.fr)
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 École Polytechnique
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Set;
import java.util.function.BiFunction;

import com.github.javabdd.BDD;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryException;
import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryServices;
import de.uni_freiburg.informatik.ultimate.automata.AutomataOperationCanceledException;
import de.uni_freiburg.informatik.ultimate.automata.IAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.IRun;
import de.uni_freiburg.informatik.ultimate.automata.Word;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaComplementation;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaComplementation.ComplementState;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaComplementation.IAfaComplementationStateFactory;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaIntersection;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaIntersection.IAfaIntersectionStateFactory;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaIntersection.IntersectionState;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaNondeterminization;
import de.uni_freiburg.informatik.ultimate.automata.afa.AfaNondeterminization.INondeterminizationStateFactory;
import de.uni_freiburg.informatik.ultimate.automata.afa.CachedAfa;
import de.uni_freiburg.informatik.ultimate.automata.afa.IAlternatingFiniteAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.afa.IndependenceAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.afa.IndependenceLetter;
import de.uni_freiburg.informatik.ultimate.automata.afa.LexicographicReductionAFA;
import de.uni_freiburg.informatik.ultimate.automata.afa.LexicographicReductionAFA.ReductionState;
import de.uni_freiburg.informatik.ultimate.automata.afa.NaiveUnionNwa;
import de.uni_freiburg.informatik.ultimate.automata.afa.NaiveUnionNwa.UnionState;
import de.uni_freiburg.informatik.ultimate.automata.afa.Nfa2Afa;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedRun;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWordAutomatonCache;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.ConstantDfsOrder;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.DepthFirstTraversal;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.IPreferenceOrderAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.LockstepPreferenceOrderAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.LockstepPreferenceOrderAutomaton.LockstepState;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.ConditionTransformingIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.visitors.AcceptingRunSearchVisitor;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.DebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.hoaretriple.IHoareTripleChecker;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicateUnifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.taskidentifier.SubtaskIterationIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.tracehandling.IRefinementStrategy;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ISymmetricDifferenceActionFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.afa.AfaConditionalCommutativityChecker;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.BasicCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.CegarLoopStatisticsDefinitions;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PredicateFactoryRefinement;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency.AfaConditionalCommutativityCounterexampleChecker.CommutativityProof;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.interpolantautomata.transitionappender.AbstractInterpolantAutomaton;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences.InterpolantAutomatonEnhancement;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.IIpAbStrategyModule;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.IpAbStrategyModuleStraightlineAll;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.StrategyFactory;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.TaCheckAndRefinementPreferences;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.NestedMap2;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

public class BiContextualCommutativityCegarLoop<L extends IIcfgTransition<?>> extends
		BasicCegarLoop<L, IAlternatingFiniteAutomaton<L, IntersectionState<IPredicate, ComplementState<UnionState<IPredicate>>>>> {
	// NOTE: Enabling this requires that we use the same BddFactory in every iteration!
	// TODO If we decide to support this, and it shows good results, we can probably eliminate this flag.
	private static final boolean REUSE_REDUCTION_BDD_CACHE = false;

	private final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> mProgram;
	private final IIndependenceRelation<UnionState<IPredicate>, L> mIndependenceRelation;
	private final IPreferenceOrderAutomaton<L, LockstepState> mOrderAutomaton;

	private final VpAlphabet<IndependenceLetter<L>> mIndependenceAlphabet;
	private final AfaConditionalCommutativityCounterexampleChecker<L, UnionState<IPredicate>, LockstepState> mConCounterexampleChecker;

	private final List<AbstractInterpolantAutomaton<L>> mOnDemandItpAutomata = new LinkedList<>();
	private final List<INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, IPredicate>> mIndependenceAutomata =
			new ArrayList<>();
	private final List<INwaOutgoingLetterAndTransitionProvider<L, IPredicate>> mInfeasibilityAutomata =
			new ArrayList<>();

	private boolean mCounterexampleWasRedundant;
	private INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, UnionState<IPredicate>> mIndependenceAutomaton;

	private CommutativityProof<L> mIndependenceProof;
	private final NestedMap2<ReductionState<L, UnionState<IPredicate>, LockstepState>, L, BDD> mReductionCache =
			new NestedMap2<>();

	private IAlternatingFiniteAutomaton<L, ReductionState<L, UnionState<IPredicate>, LockstepState>> mReduction;

	public BiContextualCommutativityCegarLoop(final DebugIdentifier name,
			final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> program, final IIcfg<IcfgLocation> rootNode,
			final CfgSmtToolkit csToolkit, final PredicateFactory predicateFactory, final TAPreferences taPrefs,
			final Set<IcfgLocation> errorLocs, final IUltimateServiceProvider services,
			final List<IRefinableIndependenceProvider<L>> independenceProviders, final Class<L> transitionClazz,
			final PredicateFactoryRefinement stateFactoryForRefinement,
			final ISymmetricDifferenceActionFactory<L> factory) {
		super(name, buildAbstraction(program, Collections.emptyList()), rootNode, csToolkit, predicateFactory, taPrefs,
				errorLocs, false, services, transitionClazz, stateFactoryForRefinement);
		mProgram = program;

		if (independenceProviders.size() != 1) {
			throw new UnsupportedOperationException(
					"Multiple independence relations are not supported with this CEGAR loop");
		}
		independenceProviders.get(0).initialize();
		final var independenceRelation = independenceProviders.get(0).retrieveIndependence();
		mIndependenceRelation =
				new ConditionTransformingIndependenceRelation<>(independenceRelation, UnionState<IPredicate>::state);

		mOrderAutomaton = createOrderAutomaton(rootNode);
		mIndependenceAlphabet = IndependenceLetter.constructAlphabet(program.getAlphabet());
		mConCounterexampleChecker = setupCommutativityConditionSynthesis(factory, transitionClazz);

		mIndependenceAutomaton = null;
		mCounterexampleWasRedundant = false;
	}

	private static <L>
			IAlternatingFiniteAutomaton<L, IntersectionState<IPredicate, ComplementState<UnionState<IPredicate>>>>
			buildAbstraction(final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> program,
					final List<INwaOutgoingLetterAndTransitionProvider<L, IPredicate>> infeasibilityAutomata) {
		final var unionAfa = new Nfa2Afa<>(new NaiveUnionNwa<>(infeasibilityAutomata, program.getVpAlphabet()));
		final var complAfa = new AfaComplementation<>(unionAfa, new IAfaComplementationStateFactory.Default<>());
		return new AfaIntersection<>(new Nfa2Afa<>(program), complAfa, new IAfaIntersectionStateFactory.Default<>());
	}

	private IPreferenceOrderAutomaton<L, LockstepState> createOrderAutomaton(final IIcfg<IcfgLocation> rootNode) {
		// TODO: Do we fix a specific order here (e.g. LockstepPreferenceOrderAutomaton) or leave it as a parameter?
		return new LockstepPreferenceOrderAutomaton<>(List.copyOf(rootNode.getProcedureEntryNodes().keySet()),
				mProgram.getVpAlphabet());
	}

	private AfaConditionalCommutativityCounterexampleChecker<L, UnionState<IPredicate>, LockstepState>
			setupCommutativityConditionSynthesis(final ISymmetricDifferenceActionFactory<L> factory,
					final Class<L> transitionClazz) {

		final BiFunction<Counterexample<L>, Set<L>, IRefinementStrategy<L>> createStrategy;
		{
			final boolean computeCounterexampleExecution = false;
			final TaCheckAndRefinementPreferences<L> taCheckAndRefinementPrefs =
					new TaCheckAndRefinementPreferences<>(getServices(), mPref, mPref.interpolation(),
							mSimplificationTechnique, mCsToolkit, mPredicateFactory, mIcfg,
							mPref.getConditionalCommutativityRefinementStrategy(), computeCounterexampleExecution);
			final var commutativityStrategyFactory = new StrategyFactory<>(mLogger, mPref, taCheckAndRefinementPrefs,
					mIcfg, mPredicateFactory, mPredicateFactoryInterpolantAutomata, transitionClazz);

			createStrategy = (counterexample, alphabet) -> commutativityStrategyFactory.constructStrategy(mServices,
					counterexample, createDummyAbstraction(alphabet),
					new SubtaskIterationIdentifier(mTaskIdentifier, getIteration()), mStateFactoryForRefinement,
					getPreconditionProvider(), getPostconditionProvider());
		}

		final var conComChecker = new AfaConditionalCommutativityChecker<>(mServices, mCsToolkit.getManagedScript(),
				factory, createStrategy, mProgram.getAlphabet(), mIndependenceRelation);

		final BiFunction<Word<L>, VpAlphabet<L>, IIpAbStrategyModule<L>> createAutomatonBuilder =
				(word, alphabet) -> new IpAbStrategyModuleStraightlineAll<>(mServices, mLogger, alphabet, word,
						mStateFactoryForRefinement);

		return new AfaConditionalCommutativityCounterexampleChecker<>(mServices, conComChecker, mOrderAutomaton,
				createAutomatonBuilder, mIndependenceRelation, mProgram.getAlphabet());
	}

	private <L> IAutomaton<L, ?> createDummyAbstraction(final Set<L> alphabet) {
		// TODO This is a horrible hack to smuggle the proper alphabet into the strategy factory.
		// See if this can't be done in a nicer way - e.g. giving the alphabet directly (and optionally the abstraction)
		return new NestedWordAutomatonCache<>(new AutomataLibraryServices(mServices), new VpAlphabet<>(alphabet),
				mStateFactoryForRefinement);
	}

	@Override
	protected List<?> getControlConfigurationsFromCounterexample(final IRun<L, ?> run) {

		final List<Set<Pair<IPredicate, Set<L>>>> result = new ArrayList<>();

		for (final var state : run.getStateSequence()) {
			final Set<IPredicate> programStates = new HashSet<>();
			final Set<L> sleepLetters = new HashSet<>();

			final Set<?> set = (Set<?>) state;
			boolean isInitial = false;

			// iterate over all states and collect the program states and sleep letters (or identify the inital config)
			for (final var intersectionState : set) {
				switch (intersectionState) {
				case IntersectionState.Initial(): {
					isInitial = true;
					break;
				}
				case IntersectionState.Left(final var abstractionState): {
					if (abstractionState instanceof IntersectionState.Left(final var programState)) {
						programStates.add((IPredicate) programState);
					}
					break;
				}
				case IntersectionState.Right(final var reductionState): {
					if (reductionState instanceof ReductionState.Sleep(final var independenceState, final var sleepLetter)) {
						sleepLetters.add((L) sleepLetter);
					}
					break;
				}
				default:
					throw new IllegalArgumentException("Unexpected value: " + intersectionState);
				}
			}

			// construct the initial config
			if (isInitial) {
				final Set<Pair<IPredicate, Set<L>>> initialConfig = new HashSet<>();
				for (final IPredicate initialState : mProgram.getInitialStates()) {
					initialConfig.add(new Pair<>(initialState, Set.of()));
				}
				result.add(initialConfig);
				continue;
			}

			// TODO: There should be exactly one program state (except for the initial config), right?
			if (programStates.size() != 1) {
				throw new IllegalStateException(
						"Expected exactly one program state, but found " + programStates.size());
			}

			// construct config
			final IPredicate programState = programStates.iterator().next();
			result.add(Set.of(new Pair<>(programState, sleepLetters)));
		}

		return result;
	}

	@Override
	protected boolean isAbstractionEmpty() throws AutomataOperationCanceledException {
		switchToOnDemandConstructionMode();

		mCegarLoopBenchmark.start(CegarLoopStatisticsDefinitions.EmptinessCheckTime);
		try {
			// construct reduction automaton
			// TODO perhaps this should be moved: only re-construct it when mIndependenceAutomaton changes
			final var reductionAfa = new LexicographicReductionAFA<>(mProgram.getAlphabet(), mIndependenceAutomaton,
					mIndependenceRelation, BiContextualCommutativityCegarLoop::isAcceptingInterpolantSink,
					mOrderAutomaton);

			mReduction = new CachedAfa<>(mReductionCache, reductionAfa);

			// intersect the current abstraction (initial abstraction minus interpolant automata) and the reduction AFA
			final var intersection =
					new AfaIntersection<>(mAbstraction, mReduction, new IAfaIntersectionStateFactory.Default<>());

			// check the intersection for emptiness (naive emptiness test)
			// TODO use an optimised emptiness check (possibly depending on settings), once it has been implemented
			final var nondet =
					new AfaNondeterminization<>(intersection, new INondeterminizationStateFactory.Default<>());
			mCounterexample = checkEmptiness(nondet);
			switchToReadonlyMode();

			if (!REUSE_REDUCTION_BDD_CACHE) {
				mReductionCache.clear();
			}

			// TODO re-enable this check once AFA word acceptance is implemented
			// assert mCounterexample == null || accepts(getServices(), mAbstraction, mCounterexample.getWord(), false)
			// : "Counterexample is not accepted by abstraction";

			return mCounterexample == null;
		} finally {
			mCegarLoopBenchmark.stop(CegarLoopStatisticsDefinitions.EmptinessCheckTime);
		}
	}

	private static boolean isAcceptingInterpolantSink(final UnionState<IPredicate> independenceState) {
		return SmtUtils.isFalseLiteral(independenceState.state().getFormula());
	}

	private <S> NestedRun<L, S> checkEmptiness(final INwaOutgoingLetterAndTransitionProvider<L, S> automaton)
			throws AutomataOperationCanceledException {
		final var visitor = new AcceptingRunSearchVisitor<L, S>(automaton::isFinal);
		DepthFirstTraversal.traverse(new AutomataLibraryServices(mServices), automaton,
				new ConstantDfsOrder<L, S>(Comparator.comparing(L::hashCode)), visitor);
		return visitor.getAcceptingRun();
	}

	@Override
	protected boolean refineAbstraction() throws AutomataLibraryException {
		final IPredicateUnifier predicateUnifier = mRefinementResult.getPredicateUnifier();
		final IHoareTripleChecker htc = getHoareTripleChecker();
		final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> ia = enhanceInterpolantAutomaton(
				mPref.interpolantAutomatonEnhancement(), predicateUnifier, htc, mInterpolAutomaton);

		if (mCounterexampleWasRedundant) {
			final var independenceAutomaton = new IndependenceAutomaton<>(mIndependenceProof.independentPair(),
					mIndependenceProof.differenceLetter(), mIndependenceAlphabet, ia);

			// update the union of independence automata
			addIndependenceAutomaton(independenceAutomaton);

			mIndependenceProof = null;

			// redundant trace is not accepted by the new reduction
			// TODO actually check this (at least if asserts are enabled)
			return true;
		}

		mInfeasibilityAutomata.add(ia);
		mAbstraction = buildAbstraction(mProgram, mInfeasibilityAutomata);

		// infeasible trace is not accepted by the new abstraction
		// TODO actually check this (at least if asserts are enabled)
		return true;
	}

	@Override
	protected INwaOutgoingLetterAndTransitionProvider<L, IPredicate> enhanceInterpolantAutomaton(
			final InterpolantAutomatonEnhancement enhanceMode, final IPredicateUnifier predicateUnifier,
			final IHoareTripleChecker htc, final NestedWordAutomaton<L, IPredicate> interpolantAutomaton) {
		final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> ia =
				super.enhanceInterpolantAutomaton(enhanceMode, predicateUnifier, htc, interpolantAutomaton);

		// update the list of on-demand interpolant automata
		if (ia instanceof final AbstractInterpolantAutomaton<L> aia) {
			aia.switchToReadonlyMode();
			mOnDemandItpAutomata.add(aia);
		} else {
			mCegarLoopBenchmark.reportInterpolantAutomatonStates(ia.size());
		}

		return ia;
	}

	@Override
	protected void constructInterpolantAutomaton() throws AutomataOperationCanceledException {
		// If we did a commutativity proof, we already set mInterpolAutomaton to the appropriate automaton.
		if (!mCounterexampleWasRedundant) {
			super.constructInterpolantAutomaton();
		}
	}

	@Override
	protected Pair<LBool, IProgramExecution<L, Term>> isCounterexampleFeasible()
			throws AutomataOperationCanceledException {
		final var controlConfigurations = getControlConfigurationsFromCounterexample(mCounterexample);

		// TODO: maybe use a word instead of nested word
		final var proof = mConCounterexampleChecker.getCommutativityProof(
				NestedWord.nestedWord(mCounterexample.getWord()), mIndependenceAutomaton, controlConfigurations);
		mCounterexampleWasRedundant = proof != null;
		if (mCounterexampleWasRedundant) {
			mIndependenceProof = proof;

			// These fields are used by various methods in the base classes, so we have to set them.
			mRefinementResult = proof.refinementResult();
			mInterpolAutomaton = mRefinementResult.getInfeasibilityProof();

			return new Pair<>(LBool.UNSAT, null);
		}

		return super.isCounterexampleFeasible();
	}

	private void addIndependenceAutomaton(
			final INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, IPredicate> automaton) {

		mIndependenceAutomata.add(automaton);
		mIndependenceAutomaton = new NaiveUnionNwa<>(mIndependenceAutomata, mIndependenceAlphabet);

		if (REUSE_REDUCTION_BDD_CACHE) {
			// Evict the initial state of the reduction AFA from the cache: its successors change when a new
			// independence automaton is added.
			assert mReductionCache.containsKey(new ReductionState.Initial<>()) : "initial state not in cache";
			final var cachedBDDs = mReductionCache.remove(new ReductionState.Initial<>());
			for (final BDD cachedBDD : cachedBDDs.values()) {
				cachedBDD.free();
			}
		}
	}

	@Override
	protected void finish() {
		for (final AbstractInterpolantAutomaton<L> ia : mOnDemandItpAutomata) {
			mCegarLoopBenchmark.reportInterpolantAutomatonStates(ia.size());
		}
		super.finish();
	}

	@Override
	protected void constructErrorAutomaton() {
		throw new UnsupportedOperationException(
				"Error automata not supported for " + BiContextualCommutativityCegarLoop.class);
	}

	private void switchToOnDemandConstructionMode() {
		for (final AbstractInterpolantAutomaton<L> aut : mOnDemandItpAutomata) {
			aut.switchToOnDemandConstructionMode();
		}
	}

	private void switchToReadonlyMode() {
		for (final AbstractInterpolantAutomaton<L> aut : mOnDemandItpAutomata) {
			aut.switchToReadonlyMode();
		}
	}
}
