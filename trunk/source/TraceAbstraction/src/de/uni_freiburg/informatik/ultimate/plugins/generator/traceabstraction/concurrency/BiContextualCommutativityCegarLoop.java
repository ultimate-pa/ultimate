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
import java.util.List;
import java.util.Set;
import java.util.function.Function;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryException;
import de.uni_freiburg.informatik.ultimate.automata.AutomataOperationCanceledException;
import de.uni_freiburg.informatik.ultimate.automata.IRun;
import de.uni_freiburg.informatik.ultimate.automata.Word;
import de.uni_freiburg.informatik.ultimate.automata.afa.IAlternatingFiniteAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.afa.IndependenceAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.afa.IndependenceLetter;
import de.uni_freiburg.informatik.ultimate.automata.afa.LexicographicReductionAFA;
import de.uni_freiburg.informatik.ultimate.automata.afa.NaiveUnionNwa;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedRun;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.IPreferenceOrderAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.LockstepPreferenceOrderAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.LockstepPreferenceOrderAutomaton.LockstepState;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.DebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.taskidentifier.SubtaskIterationIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.tracehandling.IRefinementStrategy;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ICopyActionFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.afa.AfaConditionalCommutativityChecker;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.BasicCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PredicateFactoryRefinement;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency.AfaConditionalCommutativityCounterexampleChecker.CommutativityProof;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer.RefinementStrategy;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.IIpAbStrategyModule;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.IpAbStrategyModuleStraightlineAll;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.StrategyFactory;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.TaCheckAndRefinementPreferences;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

public class BiContextualCommutativityCegarLoop<L extends IIcfgTransition<?>>
		extends BasicCegarLoop<L, IAlternatingFiniteAutomaton<L, IPredicate>> {

	private final IIndependenceRelation<NaiveUnionNwa.UnionState<IPredicate>, L> mUnconditionalIndependenceRelation;
	private final AfaConditionalCommutativityCounterexampleChecker<L, NaiveUnionNwa.UnionState<IPredicate>, LockstepState> mConCounterexampleChecker;
	private final IPreferenceOrderAutomaton<L, LockstepState> mOrderAutomaton;
	private final List<INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, IPredicate>> mIndependenceAutomata =
			new ArrayList<>();
	private boolean mCounterexampleWasRedundant;
	private INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, NaiveUnionNwa.UnionState<IPredicate>> mIndependenceAutomaton;
	private VpAlphabet<IndependenceLetter<L>> mIndependenceAlphabet;
	private CommutativityProof<L> mIndependenceProof;
	private LexicographicReductionAFA<L, NaiveUnionNwa.UnionState<IPredicate>, LockstepState> mReduction;
	private final Set<L> mAlphabet;

	public BiContextualCommutativityCegarLoop(final DebugIdentifier name,
			final IAlternatingFiniteAutomaton<L, IPredicate> initialAbstraction, final IIcfg<IcfgLocation> rootNode,
			final CfgSmtToolkit csToolkit, final PredicateFactory predicateFactory, final TAPreferences taPrefs,
			final Set<IcfgLocation> errorLocs, final IUltimateServiceProvider services, final Class<L> transitionClazz,
			final PredicateFactoryRefinement stateFactoryForRefinement, final ICopyActionFactory<L> copyFactory) {
		super(name, initialAbstraction, rootNode, csToolkit, predicateFactory, taPrefs, errorLocs, false, services,
				transitionClazz, stateFactoryForRefinement);

		// TODO setup unconditional / prefix-only commutativity relation
		// TODO any setup needed for commutativity synthesis
		// TODO: construct mIndependenceAlphabet
		mAlphabet = initialAbstraction.getAlphabet();
		mIndependenceAutomaton = null;
		mCounterexampleWasRedundant = false;
		mOrderAutomaton = createOrderAutomaton();
		mUnconditionalIndependenceRelation = createUnconditionalIndependenceRelation();
		mConCounterexampleChecker = setupCommutativityConditionSynthesis(copyFactory, transitionClazz);
	}

	private IIndependenceRelation<NaiveUnionNwa.UnionState<IPredicate>, L> createUnconditionalIndependenceRelation() {
		// TODO implement
		return null;
	}

	private IPreferenceOrderAutomaton<L, LockstepState> createOrderAutomaton() {
		// TODO implement
		// Do we fix a specific order here (e.g. LockstepPreferenceOrderAutomaton) or leave it as a parameter?
		// From where do we get the threads?
		return new LockstepPreferenceOrderAutomaton<>(null, new VpAlphabet<>(mAlphabet));
	}

	private AfaConditionalCommutativityCounterexampleChecker<L, NaiveUnionNwa.UnionState<IPredicate>, LockstepState>
			setupCommutativityConditionSynthesis(final ICopyActionFactory<L> copyFactory,
					final Class<L> transitionClazz) {

		Function<Counterexample<L>, IRefinementStrategy<L>> createStrategy;
		{
			final boolean computeCounterexampleExecution = false;
			// TODO: Which RefinementStrategy do we use? I defaulted to SMTINTERPOL for now
			final TaCheckAndRefinementPreferences<L> taCheckAndRefinementPrefs = new TaCheckAndRefinementPreferences<>(
					getServices(), mPref, mPref.interpolation(), mSimplificationTechnique, mCsToolkit,
					mPredicateFactory, mIcfg, RefinementStrategy.SMTINTERPOL, computeCounterexampleExecution);
			final var commutativityStrategyFactory = new StrategyFactory<>(mLogger, mPref, taCheckAndRefinementPrefs,
					mIcfg, mPredicateFactory, mPredicateFactoryInterpolantAutomata, transitionClazz);

			// TODO: can we use mStateFactoryForRefinement here?
			createStrategy = counterexample -> commutativityStrategyFactory.constructStrategy(mServices, counterexample,
					mAbstraction, new SubtaskIterationIdentifier(mTaskIdentifier, getIteration()),
					mStateFactoryForRefinement, getPreconditionProvider(), getPostconditionProvider());
		}

		final var conComChecker = new AfaConditionalCommutativityChecker<>(mServices, mCsToolkit.getManagedScript(),
				copyFactory, createStrategy, mUnconditionalIndependenceRelation);

		final Function<Word<L>, IIpAbStrategyModule<L>> createAutomatonBuilder =
				word -> new IpAbStrategyModuleStraightlineAll<>(mServices, mLogger, mAbstraction, word,
						mStateFactoryForRefinement);

		return new AfaConditionalCommutativityCounterexampleChecker<>(mServices, conComChecker, mOrderAutomaton,
				createAutomatonBuilder, mUnconditionalIndependenceRelation);
	}

	@Override
	protected List<?> getControlConfigurationsFromCounterexample(final IRun<L, ?> run) {
		// TODO pick program automaton states from each conjunction state in the run
		// TODO what else? sleep states? or only their letters? or even all reduction AFA states? ...
		throw new UnsupportedOperationException("not yet implemented");
	}

	@Override
	protected boolean isAbstractionEmpty() throws AutomataOperationCanceledException {
		// TODO construct reduction automaton and intersect with abstraction
		mReduction = new LexicographicReductionAFA<>(mAlphabet, mIndependenceAutomaton, mOrderAutomaton,
				mUnconditionalIndependenceRelation);
		// TODO use naive or optimized emptiness implementation
		throw new UnsupportedOperationException("not yet implemented");
	}

	@Override
	protected boolean refineAbstraction() throws AutomataLibraryException {
		// TODO keep a list of interpolant automata
		// TODO update the union of (complemented) feasibility interpolant automata
		// TODO update the union of independence automata
		// TODO (re-) create the intersection of program automaton and union of complemented interpolant automata
		// TODO: we need to be careful: infeasibility refinement now differs from independence refinement, we can use
		// mCounterexampleWasRedundant to identify the case
		if (mCounterexampleWasRedundant) {
			final IndependenceAutomaton<L, IPredicate> independenceAutomaton = new IndependenceAutomaton<>(
					mIndependenceProof.independentPair(), mIndependenceProof.differenceLetter(), mIndependenceAlphabet,
					mIndependenceProof.refinementResult().getInfeasibilityProof());
			addIndependenceAutomaton(independenceAutomaton);

			mIndependenceProof = null;
			mCounterexampleWasRedundant = false;

			// redundant trace is not accepted by the new abstraction
			return true;
		}

		throw new UnsupportedOperationException("not yet implemented");
	}

	@Override
	protected Pair<LBool, IProgramExecution<L, Term>> isCounterexampleFeasible()
			throws AutomataOperationCanceledException {
		// TODO try commutativity synthesis first (analogous to PartialOrderCegarLoop)
		final var controlConfigurations = getControlConfigurationsFromCounterexample(mCounterexample);
		// TODO: we need to pass a template letter to represent the symmetric difference.
		// I don't think that we can simply copy one of the letters as we did in the prefix case.
		// TODO: Is casting mCounterexample still sound here?
		final var proof = mConCounterexampleChecker.getCommutativityProof((NestedRun<L, IPredicate>) mCounterexample,
				mIndependenceAutomaton, controlConfigurations, null);
		if (proof != null) {
			mIndependenceProof = proof;
			mCounterexampleWasRedundant = true;
			return new Pair<>(LBool.UNSAT, null);
		}
		return super.isCounterexampleFeasible();
	}

	private void addIndependenceAutomaton(
			final INwaOutgoingLetterAndTransitionProvider<IndependenceLetter<L>, IPredicate> automaton) {

		mIndependenceAutomata.add(automaton);
		mIndependenceAutomaton = new NaiveUnionNwa<>(mIndependenceAutomata);
	}

	@Override
	protected void constructErrorAutomaton() {
		throw new UnsupportedOperationException(
				"Error automata not supported for " + BiContextualCommutativityCegarLoop.class);
	}
}
