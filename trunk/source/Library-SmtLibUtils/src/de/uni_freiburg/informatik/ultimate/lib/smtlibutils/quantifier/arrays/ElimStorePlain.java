/*
 * Copyright (C) 2017 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2017 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.arrays;

import java.util.Arrays;
import java.util.Collections;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.ArrayEqualityExplicator;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.ArrayIndexEqualityManager;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.ArrayOccurrenceAnalysis;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.MultiDimensionalSelectOverNestedStore;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.MultiDimensionalSelectOverStoreEliminationUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.MultiDimensionalSelectOverStoreEliminationUtils.SelectOverStoreReplacement;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.BinaryEqualityRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.NnfTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.NnfTransformer.QuantifierHandling;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.DualJunctionDer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.DualJunctionQuantifierElimination.EliminationResult;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.EliminationTask;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.QuantifierUtils;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ThreeValuedEquivalenceRelation;

/**
 * Elimination of a single array variable. Applies the following steps until the eliminatee does not occur any more.
 * <ol>
 * <li>DER preprocessing ({@link DerPreprocessor}) if the eliminatee is one side of an array equality (resp. array
 * disequality for universal quantification). If the {@link DerPreprocessor} introduced a DER relation, we eliminate
 * the eliminatee via {@link DualJunctionDer}.
 * <li>Anti-DER preprocessing ({@link ArrayEqualityExplicator}) for array disequalities (resp. array equalities for
 * universal quantification) that contain the eliminatee.
 * <li>Elimination of select-over-store terms ({@link MultiDimensionalSelectOverStoreEliminationUtils}).
 * <li>Elimination of the remaining stores and selects ({@link Elim1Store}).
 * </ol>
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public class ElimStorePlain {

	/**
	 * @param useSolver
	 *            If false, we do not use an SMT solver for comparing indices (see {@link ArrayIndexEqualityManager}).
	 * @param allowCaseSplits
	 *            If false, we do not introduce case splits, e.g., because the equality of two indices is unknown. If
	 *            the elimination would need a case split, we return null.
	 * @return null if we cannot eliminate the eliminatee
	 */
	public static EliminationResult applyComplexEliminationRules(final IUltimateServiceProvider services,
			final ILogger logger, final ManagedScript mgdScript, final EliminationTask eTask, final boolean useSolver,
			final boolean allowCaseSplits) {
		if (!QuantifierUtils.isQuantifierFree(eTask.getTerm())) {
			throw new AssertionError("Alternating quantifiers not yet supported");
		}
		if (eTask.getEliminatees().size() != 1) {
			throw new AssertionError("need exactly one eliminatee");
		}
		final TermVariable eliminatee = eTask.getEliminatees().iterator().next();
		final int quantifier = eTask.getQuantifier();
		final ArrayOccurrenceAnalysis aoa =
				new ArrayOccurrenceAnalysis(mgdScript.getScript(), eTask.getTerm(), eliminatee);
		if (!aoa.getValueOfStore().isEmpty() || !aoa.getOtherFunctionApplications().isEmpty()) {
			// cannot eliminated this array
			return null;
		}
		if (someDerOrAntiDerRelationIsNotDualJunct(mgdScript, eTask, eliminatee)) {
			return null;
		}
		// Each step returns null if it fails. Otherwise it returns its result and the auxiliary variables that it
		// introduced. We stop as soon as the eliminatee does not occur any more.
		final List<Function<EliminationTask, EliminationResult>> steps = List.of(
				et -> applyDerPreprocessing(services, logger, mgdScript, et, eliminatee,
						aoa.getDerRelations(quantifier), useSolver, allowCaseSplits),
				et -> applyAntiDerPreprocessing(mgdScript, et, eliminatee, aoa.getAntiDerRelations(quantifier)),
				et -> eliminateSelectOverStores(services, logger, mgdScript, et, eliminatee, useSolver,
						allowCaseSplits),
				et -> new Elim1Store(mgdScript, services, useSolver, allowCaseSplits).elim1(et));
		final Set<TermVariable> newAuxVars = new LinkedHashSet<>();
		EliminationTask current = eTask;
		for (final Function<EliminationTask, EliminationResult> step : steps) {
			final EliminationResult stepResult = step.apply(current);
			if (stepResult == null) {
				return null;
			}
			newAuxVars.addAll(stepResult.getNewEliminatees());
			current = stepResult.getEliminationTask();
			if (!varOccurs(eliminatee, current.getTerm())) {
				return new EliminationResult(current, newAuxVars);
			}
		}
		throw new AssertionError("var is still there: " + eliminatee);
	}

	/**
	 * We do not eliminate if a correspondingFiniteJunction (disjunction for ∃, conjunction for ∀) that is a dualJunct
	 * contains a DER relation or an anti-DER relation for the eliminatee. The {@link DerPreprocessor} can handle such
	 * relations only if they are dualJuncts and we treat anti-DER relations ({@link ArrayEqualityExplicator}) the same
	 * way. Returning null allows the QuantifierPushTermWalker to apply distributivity, afterwards these relations are
	 * dualJuncts. Introduced in ab9c32ac244, see
	 * QuantifierEliminationRegressionTest#someNonSelfUpdateCasesButNoTopLevelDerRelation.
	 */
	private static boolean someDerOrAntiDerRelationIsNotDualJunct(final ManagedScript mgdScript,
			final EliminationTask eTask, final TermVariable eliminatee) {
		final int quantifier = eTask.getQuantifier();
		final Term[] dualJuncts = QuantifierUtils.getDualFiniteJuncts(quantifier, eTask.getTerm());
		final Map<Boolean, List<Term>> part = Arrays.stream(dualJuncts).collect(
				Collectors.partitioningBy(x -> QuantifierUtils.isCorrespondingFiniteJunction(quantifier, x)));
		final Term distributers =
				QuantifierUtils.applyDualFiniteConnective(mgdScript.getScript(), quantifier, part.get(true));
		final ArrayOccurrenceAnalysis aoa =
				new ArrayOccurrenceAnalysis(mgdScript.getScript(), distributers, eliminatee);
		return !aoa.getDerRelations(quantifier).isEmpty() || !aoa.getAntiDerRelations(quantifier).isEmpty();
	}

	/**
	 * Step 1: DER preprocessing, see {@link DerPreprocessor}. If the {@link DerPreprocessor} introduced a DER relation
	 * for the eliminatee as a dualJunct, we eliminate the eliminatee via DER. We do not try to eliminate the new
	 * auxiliary variables here, the caller gets them as new eliminatees.
	 */
	private static EliminationResult applyDerPreprocessing(final IUltimateServiceProvider services,
			final ILogger logger, final ManagedScript mgdScript, final EliminationTask et,
			final TermVariable eliminatee, final List<BinaryEqualityRelation> derRelations, final boolean useSolver,
			final boolean allowCaseSplits) {
		if (derRelations.isEmpty()) {
			return new EliminationResult(et, Collections.emptySet());
		}
		final ArrayIndexEqualityManager aiem = new ArrayIndexEqualityManager(new ThreeValuedEquivalenceRelation<>(),
				et.constructSubformulaContext(mgdScript.getScript()).getCriticalConstraint(), logger, mgdScript,
				useSolver);
		final DerPreprocessor de = new DerPreprocessor(services, mgdScript, et.getQuantifier(), eliminatee,
				et.getTerm(), derRelations, aiem);
		aiem.unlockSolver();
		if (!allowCaseSplits && de.getNumberOfCaseSplits() > 0) {
			return null;
		}
		final Set<TermVariable> newAuxVars = new LinkedHashSet<>(de.getNewAuxVars());
		if (!de.introducedDerPossibility()) {
			return new EliminationResult(et.update(de.getResult()), newAuxVars);
		}
		final EliminationResult afterDer =
				new DualJunctionDer(mgdScript, services, false).tryToEliminate(et.update(de.getResult()));
		if (afterDer == null || !afterDer.getEliminationTask().getEliminatees().isEmpty()) {
			throw new AssertionError("unsuccessful DER");
		}
		newAuxVars.addAll(afterDer.getNewEliminatees());
		return new EliminationResult(afterDer.getEliminationTask(), newAuxVars);
	}

	/**
	 * Step 2: anti-DER preprocessing, see {@link ArrayEqualityExplicator}.
	 */
	private static EliminationResult applyAntiDerPreprocessing(final ManagedScript mgdScript,
			final EliminationTask et, final TermVariable eliminatee,
			final List<BinaryEqualityRelation> antiDerRelations) {
		if (antiDerRelations.isEmpty()) {
			return new EliminationResult(et, Collections.emptySet());
		}
		final ArrayEqualityExplicator aadk =
				new ArrayEqualityExplicator(mgdScript, et.getQuantifier(), eliminatee, et.getTerm(), antiDerRelations);
		return new EliminationResult(et.update(aadk.getResultTerm()), new LinkedHashSet<>(aadk.getNewAuxVars()));
	}

	/**
	 * Step 3: Replace all select-over-store terms on the eliminatee, see
	 * {@link MultiDimensionalSelectOverStoreEliminationUtils}.
	 */
	private static EliminationResult eliminateSelectOverStores(final IUltimateServiceProvider services,
			final ILogger logger, final ManagedScript mgdScript, final EliminationTask et,
			final TermVariable eliminatee, final boolean useSolver, final boolean allowCaseSplits) {
		Term term = et.getTerm();
		ArrayOccurrenceAnalysis aoa = new ArrayOccurrenceAnalysis(mgdScript.getScript(), term, eliminatee);
		if (aoa.getArraySelectOverStores().isEmpty()) {
			return new EliminationResult(et, Collections.emptySet());
		}
		final ArrayIndexEqualityManager aiem = new ArrayIndexEqualityManager(new ThreeValuedEquivalenceRelation<>(),
				et.constructSubformulaContext(mgdScript.getScript()).getCriticalConstraint(), logger, mgdScript,
				useSolver);
		while (!aoa.getArraySelectOverStores().isEmpty()) {
			final MultiDimensionalSelectOverNestedStore mdsos = aoa.getArraySelectOverStores().get(0);
			final SelectOverStoreReplacement replaced =
					MultiDimensionalSelectOverStoreEliminationUtils.replace(mgdScript, aiem, term, mdsos);
			if (!allowCaseSplits && replaced.numberOfCaseSplits() > 0) {
				aiem.unlockSolver();
				return null;
			}
			term = new NnfTransformer(mgdScript, services, QuantifierHandling.KEEP).transform(replaced.term());
			aoa = new ArrayOccurrenceAnalysis(mgdScript.getScript(), term, eliminatee);
		}
		aiem.unlockSolver();
		return new EliminationResult(et.update(term), Collections.emptySet());
	}

	private static boolean varOccurs(final TermVariable var, final Term term) {
		return Arrays.stream(term.getFreeVars()).anyMatch(x -> (x == var));
	}

}
