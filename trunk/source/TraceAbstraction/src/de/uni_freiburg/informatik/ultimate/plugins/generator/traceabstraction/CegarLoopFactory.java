/*
 * Copyright (C) 2022 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2022 Frank Schüssele (schuessf@informatik.uni-freiburg.de)
 * Copyright (C) 2022 Dominik Klumpp (klumpp@informatik.uni-freiburg.de)
 * Copyright (C) 2022 University of Freiburg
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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction;

import java.util.Collections;
import java.util.List;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Supplier;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryException;
import de.uni_freiburg.informatik.ultimate.automata.AutomataOperationCanceledException;
import de.uni_freiburg.informatik.ultimate.automata.IAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INwaOutgoingLetterAndTransitionProvider;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.DefaultPreferenceOrder;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.DefaultPreferenceOrderAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.petrinet.netdatastructures.BoundedPetriNet;
import de.uni_freiburg.informatik.ultimate.automata.statefactory.IPetriNet2FiniteAutomatonStateFactory;
import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.RunningTaskInfo;
import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainExceptionWrapper;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.IcfgUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.DebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.proofs.IProofProducer;
import de.uni_freiburg.informatik.ultimate.lib.proofs.floydhoare.IFloydHoareAnnotation;
import de.uni_freiburg.informatik.ultimate.lib.proofs.floydhoare.NwaHoareProofProducer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.BacktranslatingProofProducer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.IInitialAbstractionProvider;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.NwaInitialAbstractionProvider;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.PartialOrderAbstractionProvider;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.Petri2FiniteAutomatonAbstractionProvider;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.PetriInitialAbstractionProvider;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.initialabstraction.PetriLbeInitialAbstractionProvider;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ICopyActionFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ISymmetricDifferenceActionFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.petrinetlbe.PetriNetLargeBlockEncoding.IPLBECompositionFactory;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency.BiContextualCommutativityCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency.CegarLoopForPetriNet;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency.IndependenceProviderFactory;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency.PartialOrderCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.ParallelNwaCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences.Concurrency;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer.FloydHoareAutomataReuse;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer.InterpolantAutomaton;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer.LanguageOperation;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Triple;

/**
 * A utility class that allows creating CEGAR loops for different programs (based on some common settings).
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * @author Frank Schüssele (schuessf@informatik.uni-freiburg.de)
 * @author Dominik Klumpp (klumpp@informatik.uni-freiburg.de)
 *
 * @param <L>
 *            The type of transitions in programs analyzed by the created CEGAR loops
 */
public class CegarLoopFactory<L extends IIcfgTransition<?>> {
	private final IUltimateServiceProvider mBaseServices;
	private final ILogger mLogger;

	private final Class<L> mTransitionClazz;
	private final TAPreferences mPrefs;
	private final Supplier<IPLBECompositionFactory<L>> mCreateCompositionFactory;
	private final ICopyActionFactory<L> mCopyFactory;
	private final ISymmetricDifferenceActionFactory<L> mSymmetricDifferenceFactory;

	private CegarLoopStatisticsGenerator mCegarLoopBenchmark;

	private IndependenceProviderFactory<L> mIndependenceProviderFactory;

	public CegarLoopFactory(final IUltimateServiceProvider services, final Class<L> transitionClazz,
			final TAPreferences taPrefs, final Supplier<IPLBECompositionFactory<L>> createCompositionFactory,
			final ICopyActionFactory<L> copyFactory,
			final ISymmetricDifferenceActionFactory<L> symmetricDifferenceFactory) {
		mBaseServices = services;
		mLogger = mBaseServices.getLoggingService().getLogger(CegarLoopFactory.class);

		mTransitionClazz = transitionClazz;
		mPrefs = taPrefs;
		mCreateCompositionFactory = createCompositionFactory;
		mCopyFactory = copyFactory;
		mSymmetricDifferenceFactory = symmetricDifferenceFactory;
	}

	/**
	 * Creates a new CEGAR loop.
	 *
	 * @param services
	 *            Ultimate services to use. In particular, this may be used to set a timeout.
	 * @param name
	 *            An identifier for the CEGAR loop
	 * @param root
	 *            The control flow graph of the analyzed program
	 * @param errorLocs
	 *            The error locations whose unreachability shall be proven
	 * @param witnessTransformer
	 *            An (optional) transformer for the abstraction using the witness
	 * @param rawFloydHoareAutomataFromFile
	 *            A list of automata to use if a CEGAR loop with Floyd/Hoare automata reuse is created
	 *
	 * @return the newly created CEGAR loop
	 */
	public Pair<? extends BasicCegarLoop<L, ?>, IProofProducer<IIcfg<IcfgLocation>, ?>> constructCegarLoop(
			final IUltimateServiceProvider services, final DebugIdentifier name, final IIcfg<IcfgLocation> root,
			final Set<IcfgLocation> errorLocs, final IWitnessTransformer<L> witnessTransformer,
			final List<INestedWordAutomaton<String, String>> rawFloydHoareAutomataFromFile) {
		mCegarLoopBenchmark = new CegarLoopStatisticsGenerator();

		final CfgSmtToolkit csToolkit = root.getCfgSmtToolkit();
		final PredicateFactory predicateFactory =
				new PredicateFactory(services, csToolkit.getManagedScript(), csToolkit.getSymbolTable());

		final Set<IcfgLocation> hoareAnnotationLocs = mPrefs.getHoareAnnotationPositions().getLocations(root);
		final PredicateFactoryRefinement stateFactoryForRefinement =
				new PredicateFactoryRefinement(services, csToolkit.getManagedScript(), predicateFactory,
						mPrefs.getHoareSettings().computeHoareAnnotation(), hoareAnnotationLocs);
		final boolean isConcurrent = IcfgUtils.isConcurrent(root);

		// handle CEGAR loops that are not based on finite automata
		if (isConcurrent) {
			final Concurrency automataTypeConcurrency;
			if (witnessTransformer != null && mPrefs.getAutomataTypeConcurrency() != Concurrency.FINITE_AUTOMATA) {
				mLogger.warn(
						"Violation witness validation is only supported for CEGAR loops based on %s. "
								+ "Ignoring concurrency settiong %s and switching to %s.",
						Concurrency.FINITE_AUTOMATA, mPrefs.getAutomataTypeConcurrency(), Concurrency.FINITE_AUTOMATA);
				automataTypeConcurrency = Concurrency.FINITE_AUTOMATA;
			} else {
				automataTypeConcurrency = mPrefs.getAutomataTypeConcurrency();
			}

			switch (automataTypeConcurrency) {
			case PARTIAL_ORDER_FA:
				requireNoReuse("POR-based analysis");
				requireNoWitnesses(witnessTransformer, "POR-based analysis");
				if (mIndependenceProviderFactory == null) {
					mIndependenceProviderFactory =
							new IndependenceProviderFactory<>(mBaseServices, mPrefs, mCopyFactory);
				}
				final var poCegar = new PartialOrderCegarLoop<>(name,
						createPartialOrderAbstraction(services, predicateFactory, stateFactoryForRefinement, root,
								errorLocs),
						root, csToolkit, predicateFactory, mPrefs, errorLocs, services,
						mIndependenceProviderFactory.createProviders(root, predicateFactory), mTransitionClazz,
						stateFactoryForRefinement, mCopyFactory);
				return new Pair<>(poCegar, null);

			case PETRI_NET:
				requireNoReuse("Petri net-based analysis");
				requireNoWitnesses(witnessTransformer, "Petri net-based analysis");
				final var pnCegar = new CegarLoopForPetriNet<>(name,
						createPetriAbstraction(services, predicateFactory, true, root, errorLocs), root, csToolkit,
						predicateFactory, mPrefs, errorLocs, services, mTransitionClazz, stateFactoryForRefinement);
				return new Pair<>(pnCegar, null);

			case PARTIAL_ORDER_AFA:
				requireNoReuse("POR-based analysis");
				requireNoWitnesses(witnessTransformer, "POR-based analysis");
				if (mIndependenceProviderFactory == null) {
					mIndependenceProviderFactory =
							new IndependenceProviderFactory<>(mBaseServices, mPrefs, mCopyFactory);
				}
				final Set<String> errorThreads =
						errorLocs.stream().map(IcfgLocation::getProcedure).collect(Collectors.toSet());

				final INwaOutgoingLetterAndTransitionProvider<L, IPredicate> program = createPartialOrderAbstraction(
						services, predicateFactory, stateFactoryForRefinement, root, errorLocs);

				// creates a default DefaultPreferenceOrderAutomaton, i.e. with a single sink state, that uses a
				// DefaultPreferenceOrder, i.e. orders threads by their name similar to BY_SERIAL_NUMBER
				final DefaultPreferenceOrderAutomaton<L> orderAutomaton = new DefaultPreferenceOrderAutomaton<>(
						new DefaultPreferenceOrder<>(errorThreads), program.getVpAlphabet());

				final var bccCegar = new BiContextualCommutativityCegarLoop<>(name, program, root, csToolkit,
						predicateFactory, mPrefs, orderAutomaton, errorLocs, services,
						mIndependenceProviderFactory.createProviders(root, predicateFactory), mTransitionClazz,
						stateFactoryForRefinement, mSymmetricDifferenceFactory);
				return new Pair<>(bccCegar, null);

			case FINITE_AUTOMATA:
				// do nothing, and fall through to the code below
			}
		}

		// handle finite automata-based CEGAR loops
		final var triple = createAutomataAbstractionProvider(services, isConcurrent, predicateFactory,
				stateFactoryForRefinement, witnessTransformer);
		final var abstraction = constructInitialAbstraction(triple.getFirst(), root, errorLocs);

		final var producer = triple.getSecond().get();
		final var backtranslator = triple.getThird();
		final var cegar = createFiniteAutomataCegarLoop(services, name, root, predicateFactory, errorLocs,
				rawFloydHoareAutomataFromFile, stateFactoryForRefinement, witnessTransformer, abstraction, producer);
		final var proofProducer = producer == null || backtranslator == null ? null
				: new BacktranslatingProofProducer<>(root, producer, backtranslator);
		return new Pair<>(cegar, proofProducer);
	}

	private NwaCegarLoop<L> createFiniteAutomataCegarLoop(final IUltimateServiceProvider services,
			final DebugIdentifier name, final IIcfg<IcfgLocation> root, final PredicateFactory predicateFactory,
			final Set<IcfgLocation> errorLocs,
			final List<INestedWordAutomaton<String, String>> rawFloydHoareAutomataFromFile,
			final PredicateFactoryRefinement stateFactoryForRefinement, final IWitnessTransformer<L> witnessTransformer,
			final INestedWordAutomaton<L, IPredicate> abstraction, final NwaHoareProofProducer<L> proofProducer) {

		final LanguageOperation languageOperation = services.getPreferenceProvider(Activator.PLUGIN_ID)
				.getEnum(TraceAbstractionPreferenceInitializer.LABEL_LANGUAGE_OPERATION, LanguageOperation.class);
		final CfgSmtToolkit csToolkit = root.getCfgSmtToolkit();

		if (languageOperation != LanguageOperation.DIFFERENCE) {
			return new IncrementalInclusionCegarLoop<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs,
					errorLocs, proofProducer, services, languageOperation, mTransitionClazz, stateFactoryForRefinement);
		}
		if (mPrefs.interpolantAutomaton() == InterpolantAutomaton.TOTALINTERPOLATION) {
			return new CegarLoopSWBnonRecursive<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs,
					errorLocs, proofProducer, services, mTransitionClazz, stateFactoryForRefinement);
		}

		return switch (mPrefs.getFloydHoareAutomataReuse()) {
		case EAGER -> new EagerReuseCegarLoop<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs, errorLocs,
				proofProducer, services, Collections.emptyList(), rawFloydHoareAutomataFromFile, mTransitionClazz,
				stateFactoryForRefinement);
		case LAZY_IN_ORDER -> new LazyReuseCegarLoop<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs,
				errorLocs, proofProducer, services, Collections.emptyList(), rawFloydHoareAutomataFromFile,
				mTransitionClazz, stateFactoryForRefinement);
		case NONE -> {
			if (mPrefs.isSequentialKInductionCegarLoop() && !IcfgUtils.isConcurrent(root)) {
				yield new NwaCegarLoopWithKInduction<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs,
						errorLocs, proofProducer, services, mTransitionClazz, stateFactoryForRefinement);
			}
			if (mPrefs.isParallelCegarLoop() && !IcfgUtils.isConcurrent(root)) {
				yield new ParallelNwaCegarLoop<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs,
						errorLocs, proofProducer, services, mTransitionClazz, stateFactoryForRefinement);
			}
			yield new NwaCegarLoop<>(name, abstraction, root, csToolkit, predicateFactory, mPrefs, errorLocs,
					proofProducer, services, mTransitionClazz, stateFactoryForRefinement);
		}
		};
	}

	private void requireNoReuse(final String analysis) {
		if (mPrefs.getFloydHoareAutomataReuse() != FloydHoareAutomataReuse.NONE) {
			throw new UnsupportedOperationException("Floyd/Hoare automaton reuse not supported for " + analysis);
		}
	}

	private static void requireNoWitnesses(final IWitnessTransformer<?> witnessTransformer, final String analysis) {
		if (witnessTransformer != null) {
			throw new UnsupportedOperationException("Witness automata not supported for " + analysis);
		}
	}

	private Triple<IInitialAbstractionProvider<L, ? extends INestedWordAutomaton<L, IPredicate>>, Supplier<NwaHoareProofProducer<L>>, Function<IFloydHoareAnnotation<IPredicate>, IFloydHoareAnnotation<IcfgLocation>>>
			createAutomataAbstractionProvider(final IUltimateServiceProvider services, final boolean isConcurrent,
					final PredicateFactory predicateFactory, final PredicateFactoryRefinement stateFactory,
					final IWitnessTransformer<L> witnessTransformer) {
		if (!isConcurrent) {
			final var provider = new NwaInitialAbstractionProvider<L>(services, stateFactory, mPrefs.interprocedural(),
					predicateFactory, mPrefs.getHoareSettings());
			if (witnessTransformer == null) {
				return new Triple<>(provider, provider::getProofProducer, provider::backtranslateProof);
			}
			return new Triple<>(
					new WitnessAutomatonAbstractionProvider<>(predicateFactory, provider, witnessTransformer),
					() -> null, null);
		}

		final var netProvider = createPetriAbstractionProvider(services, predicateFactory, false);
		if (!mPrefs.applyOneShotPOR()) {
			final var provider =
					new Petri2FiniteAutomatonAbstractionProvider.Eager<>(services, netProvider, stateFactory);
			if (witnessTransformer == null) {
				return new Triple<>(provider,
						() -> provider.getProofProducer(predicateFactory, mPrefs.getHoareSettings()), null);
			}
			return new Triple<>(
					new WitnessAutomatonAbstractionProvider<>(predicateFactory, provider, witnessTransformer),
					() -> null, null);
		}

		if (witnessTransformer != null) {
			throw new UnsupportedOperationException(
					"Witness validation with partial order reduction is not supported yet.");
		}
		return new Triple<>(new PartialOrderAbstractionProvider<>(
				// Partial Order reductions aim to avoid the explicit construction of the full finite automaton.
				// Hence we use the lazy abstraction provider.
				new Petri2FiniteAutomatonAbstractionProvider.Lazy<>(services, netProvider, stateFactory), services,
				stateFactory, predicateFactory, mPrefs.getPartialOrderMode(), mPrefs.getDfsOrderType(),
				mPrefs.getDfsOrderSeed()), () -> null, null);
	}

	private BoundedPetriNet<L, IPredicate> createPetriAbstraction(final IUltimateServiceProvider services,
			final PredicateFactory predicateFactory, final boolean removeDead, final IIcfg<IcfgLocation> icfg,
			final Set<IcfgLocation> errorLocs) {
		return constructInitialAbstraction(createPetriAbstractionProvider(services, predicateFactory, removeDead), icfg,
				errorLocs);
	}

	private IInitialAbstractionProvider<L, BoundedPetriNet<L, IPredicate>> createPetriAbstractionProvider(
			final IUltimateServiceProvider services, final PredicateFactory predicateFactory,
			final boolean removeDead) {
		final var netProvider = new PetriInitialAbstractionProvider<L>(services, predicateFactory, removeDead);
		if (!mPrefs.applyOneShotLbe()) {
			return netProvider;
		}
		return new PetriLbeInitialAbstractionProvider<>(services, netProvider, mTransitionClazz,
				mPrefs.lbeIndependenceSettings(), mCreateCompositionFactory.get());
	}

	private INwaOutgoingLetterAndTransitionProvider<L, IPredicate> createPartialOrderAbstraction(
			final IUltimateServiceProvider services, final PredicateFactory predicateFactory,
			final IPetriNet2FiniteAutomatonStateFactory<IPredicate> stateFactory, final IIcfg<IcfgLocation> icfg,
			final Set<IcfgLocation> errorLocs) {
		return constructInitialAbstraction(
				createPartialOrderAbstractionProvider(services, predicateFactory, stateFactory), icfg, errorLocs);
	}

	private IInitialAbstractionProvider<L, ? extends INwaOutgoingLetterAndTransitionProvider<L, IPredicate>>
			createPartialOrderAbstractionProvider(final IUltimateServiceProvider services,
					final PredicateFactory predicateFactory,
					final IPetriNet2FiniteAutomatonStateFactory<IPredicate> stateFactory) {
		final var netProvider = createPetriAbstractionProvider(services, predicateFactory, false);
		return new Petri2FiniteAutomatonAbstractionProvider.Lazy<>(services, netProvider, stateFactory);
	}

	private <A extends IAutomaton<L, ?>> A constructInitialAbstraction(final IInitialAbstractionProvider<L, A> provider,
			final IIcfg<IcfgLocation> icfg, final Set<IcfgLocation> errorLocs) {
		// OverallTime should include InitialAbstractionConstructionTime. Hence we start and stop both stopwatches.
		mCegarLoopBenchmark.start(CegarLoopStatisticsDefinitions.OverallTime);
		mCegarLoopBenchmark.start(CegarLoopStatisticsDefinitions.InitialAbstractionConstructionTime);
		try {
			return provider.getInitialAbstraction(icfg, errorLocs);
		} catch (final AutomataOperationCanceledException ex) {
			final RunningTaskInfo runningTaskInfo =
					new RunningTaskInfo(this.getClass(), "constructing initial abstraction");
			ex.addRunningTaskInfo(runningTaskInfo);
			throw new ToolchainExceptionWrapper(Activator.PLUGIN_ID, ex);
		} catch (final ToolchainCanceledException ex) {
			final RunningTaskInfo runningTaskInfo =
					new RunningTaskInfo(this.getClass(), "constructing initial abstraction");
			ex.addRunningTaskInfo(runningTaskInfo);
			throw ex;
		} catch (final AutomataLibraryException e) {
			throw new ToolchainExceptionWrapper(Activator.PLUGIN_ID, e);
		} finally {
			mCegarLoopBenchmark.stop(CegarLoopStatisticsDefinitions.InitialAbstractionConstructionTime);
			mCegarLoopBenchmark.stop(CegarLoopStatisticsDefinitions.OverallTime);
		}
	}

	public CegarLoopStatisticsGenerator getStatistics() {
		return mCegarLoopBenchmark;
	}

	public void shutdown() {
		if (mIndependenceProviderFactory != null) {
			mIndependenceProviderFactory.shutdown();
		}
	}
}
