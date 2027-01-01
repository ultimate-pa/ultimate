/*
 * Copyright (C) 2015 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2015 University of Freiburg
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
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.PolyPacSimplificationTermWalker;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.ExtendedSimplificationResult;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SubTermFinder;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.CondisDepthCodeGenerator.CondisDepthCode;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.DualJunctionQuantifierElimination.EliminationResult;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.smtinterpol.util.DAGSize;
import de.uni_freiburg.informatik.ultimate.util.datastructures.DataStructureUtils;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

/**
 * Auxiliary methods for {@link QuantifierPushTermWalker}, which transforms a Term into a form where quantifiers are
 * pushed as much inwards as possible and quantifiers are eliminated via local quantifier elimination techniques if
 * possible.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public final class QuantifierPusher {

	public enum PqeTechniques {
		/**
		 * Apply all our partial quantifier elimination techniques that can be applied locally to subterms without
		 * knowing the input term on which the quantifier elimination was called on.
		 */
		ALL_LOCAL,
		/**
		 * Include also elimination techniques that need to know the context of subterms.
		 */
		ALL,
		/**
		 * Apply only eliminations that will not enlarge the boolean structure of the formula and that do not use an
		 * SMT-solve.
		 */
		LIGHT,
	}

	public enum FormulaClassification {
		NOT_QUANTIFIED, CORRESPONDING_FINITE_CONNECTIVE, DUAL_FINITE_CONNECTIVE, SAME_QUANTIFIER, DUAL_QUANTIFIER, ATOM,
	}

	public enum SimplificationOccasion {
		ATOM, AFTER_ELIMINATION_TECHNIQUES, AFTER_DISTRIBTIVITY;

		public String getLogString() {
			final String result;
			switch (this) {
			case AFTER_ELIMINATION_TECHNIQUES:
				result = "after elimination techniques";
				break;
			case AFTER_DISTRIBTIVITY:
				result = "after distributivity";
				break;
			case ATOM:
				result = "of atom";
				break;
			default:
				throw new AssertionError("unknown value " + this);
			}
			return result;
		}
	}

	private QuantifierPusher() {
		// do not instantiate
	}

	public static Term pushInner(final IUltimateServiceProvider services, final ManagedScript mgdScript,
			final boolean applyDistributivity, final PqeTechniques pqeTechniques,
			final SimplificationTechnique simplificationTechnique, final Context context,
			final QuantifiedFormula quantifiedFormula) {
		final Context childContext = context.constructChildContextForQuantifiedFormula(mgdScript.getScript(),
				Arrays.asList(quantifiedFormula.getVariables()));
		final Term subFormulaPushed = QuantifierPushTermWalker.eliminate(services, mgdScript, applyDistributivity,
				pqeTechniques, simplificationTechnique, childContext, quantifiedFormula.getSubformula());
		final Term res = SmtUtils.quantifier(mgdScript.getScript(), quantifiedFormula.getQuantifier(),
				new HashSet<>(Arrays.asList(quantifiedFormula.getVariables())), subFormulaPushed);
		return res;
	}

	public static Term applyEliminationToAtom(final IUltimateServiceProvider services, final ManagedScript mgdScript,
			final boolean applyDistributivity, final PqeTechniques pqeTechniques, final Context context,
			final QuantifiedFormula quantifiedFormula) {
		final EliminationTask et = new EliminationTask(quantifiedFormula, context);
		final Term elimResult;
		if (et.getEliminatees().size() < quantifiedFormula.getVariables().length) {
			// instant removal of variables that do not occur
			elimResult = et.toTerm(mgdScript.getScript());
		} else {
			elimResult = applyNewEliminationTechniquesExhaustively(services, mgdScript, pqeTechniques, et);
		}
		return elimResult;
	}

	public static Term pushOverCorrespondingFiniteConnective(final Script script,
			final QuantifiedFormula quantifiedFormula) {
		assert quantifiedFormula.getSubformula() instanceof ApplicationTerm;
		final ApplicationTerm appTerm = (ApplicationTerm) quantifiedFormula.getSubformula();
		assert appTerm.getFunction().getApplicationString()
				.equals(SmtUtils.getCorrespondingFiniteConnective(quantifiedFormula.getQuantifier()));
		final Term[] oldParams = appTerm.getParameters();
		final Term[] newParams = new Term[oldParams.length];
		for (int i = 0; i < oldParams.length; i++) {
			newParams[i] = SmtUtils.quantifier(script, quantifiedFormula.getQuantifier(),
					new HashSet<>(Arrays.asList(quantifiedFormula.getVariables())), oldParams[i]);
		}
		return script.term(appTerm.getFunction().getName(), newParams);
	}

	public static Term tryToPushOverDualFiniteConnective(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final boolean applyDistributivity, final PqeTechniques pqeTechniques,
			final SimplificationTechnique simplificationTechnique, final EliminationTask et) {

		final Pair<Boolean, Term> pair = QuantifierPushUtils.preprocessDualFiniteJunction(services, mgdScript,
				applyDistributivity, pqeTechniques, simplificationTechnique, et, false, true);

		if (!pair.getFirst()) {
			return pair.getSecond();
		}
		final EliminationTask preprocessedEt =
				new EliminationTask((QuantifiedFormula) pair.getSecond(), et.getQuantifiedFormulaContext());

		final Term eliminationResult =
				applyNewEliminationTechniquesExhaustively(services, mgdScript, pqeTechniques, preprocessedEt);
		if (eliminationResult != null) {
			// quantifier was at least partially removed
			return eliminationResult;
		}
		if (!applyDistributivity) {
			// we applied everything that can bring some success without applying
			// distributivity
			return null;
		}

		if (QuantifierPushUtils.OPTION_ELIMINATEE_SEQUENTIALIZATION) {
			final Term seq = QuantifierPushUtilsForSubsetPush.sequentialSubsetPush(services, mgdScript,
					applyDistributivity, pqeTechniques, simplificationTechnique, preprocessedEt);
			if (seq != null) {
				return seq;
			}
		}
		return applyDistributivityAndPush(services, mgdScript, pqeTechniques, simplificationTechnique, preprocessedEt,
				QuantifierPushUtils.OPTION_SCOUT_BASED_DISTRIBUTIVITY_RECOMMENDATION,
				QuantifierPushUtils.OPTION_EVALUATE_SUCCESS_OF_DISTRIBUTIVITY_APPLICATION);
	}

	private static Term applyDistributivityAndPush(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final PqeTechniques pqeTechniques,
			final SimplificationTechnique simplificationTechnique, final EliminationTask et,
			final boolean derBasedDistributivityParameterPreselection,
			final boolean evaluateSuccessOfDistributivityApplication) {
		final Term[] dualFiniteParams = QuantifierUtils.getDualFiniteJuncts(et.getQuantifier(), et.getTerm());
		if (dualFiniteParams.length == 1) {
			throw new AssertionError("No dual finite junction");
		}

		if (derBasedDistributivityParameterPreselection) {
			final int rec = XnfScout.computeRecommendation(mgdScript.getScript(), et.getEliminatees(), dualFiniteParams,
					et.getQuantifier());
			if (rec != -1) {
				final Term correspondingFinite =
						applyDistributivityAndPushOneStep(services, mgdScript, et.getQuantifier(), et.getEliminatees(),
								et.getQuantifiedFormulaContext(), dualFiniteParams, rec);
				return correspondingFinite;
			}
		}
		for (int i = 0; i < dualFiniteParams.length; i++) {
			// this loop just selects some
			// correspondingFiniteJunction that we start with
			// recursive calls will take of other
			// correspondingFiniteJunctions.
			// Hence, we do not continue to iterate
			// after the first correspondingFiniteJunction
			// was found.
			if (isCorrespondingFinite(dualFiniteParams[i], et.getQuantifier())) {
				final List<TermVariable> freeVars = Arrays.asList(dualFiniteParams[i].getFreeVars());
				if (DataStructureUtils.intersection(new HashSet<>(freeVars), et.getEliminatees()).isEmpty()) {
					throw new AssertionError("Useless application of distibutivity, no eliminatee involved.");
				}
				final Term correspondingFinite = applyDistributivityAndPushOneStep(services, mgdScript,
						et.getQuantifier(), et.getEliminatees(), et.getQuantifiedFormulaContext(), dualFiniteParams, i);
				if (!evaluateSuccessOfDistributivityApplication) {
					return correspondingFinite;
				}

				// Since this is already the distributivity method, we assume that application
				// of distributivity is desired for subsequent calls.
				final boolean applyDistributivity = true;
				final Term pushed = QuantifierPushTermWalker.eliminate(services, mgdScript, applyDistributivity,
						pqeTechniques, simplificationTechnique, et.getQuantifiedFormulaContext(), correspondingFinite);
				if (allStillQuantified(et.getEliminatees(), pushed)) {
					// we should not pay the high price for applying distributivity if we do not get
					// a formula with less quantified variales in return
					// TODO 20190323 Matthias: WARNING
					// <pre>
					// returns false negatives if the QuantifierPusher
					// would rename the quantified variables (currently not the case)
					// returns false positives if the coincidentally there is an inner quantified
					// variables that has the same name.
					// </pre>
					return null;
				} else {
					return pushed;
				}
			}
		}
		// failed to apply distributivity, return original
		return null;
	}

	/**
	 * @return eliminatees that do not occur as free variable in any of the termsWithoutMasterEliminatee
	 */
	public static List<TermVariable> determineMinionEliminatees(final Collection<TermVariable> eliminatees,
			final List<Term> termsWithoutMasterEliminatee) {
		return eliminatees.stream()
				.filter(eliminatee -> termsWithoutMasterEliminatee.stream()
						.allMatch(param -> !Arrays.asList(param.getFreeVars()).contains(eliminatee)))
				.collect(Collectors.toList());
	}

	private static boolean allStillQuantified(final Set<TermVariable> eliminatees, final Term pushed) {
		final Set<Term> quantifiedFormulas = SubTermFinder.find(pushed, x -> (x instanceof QuantifiedFormula), false);
		final Set<TermVariable> allQuantifiedVars = quantifiedFormulas.stream()
				.map(x -> ((QuantifiedFormula) x).getVariables()).flatMap(Stream::of).collect(Collectors.toSet());
		return allQuantifiedVars.containsAll(eliminatees);
	}

	private static Term applyDistributivityAndPushOneStep(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final int quantifier, final Set<TermVariable> eliminatees,
			final Context context, final Term[] dualFiniteParams, final int i) {
		final Term[] correspondingFiniteParams =
				QuantifierUtils.getCorrespondingFiniteJuncts(quantifier, dualFiniteParams[i]);
		final List<Term> otherDualFiniteParams = new ArrayList<>(dualFiniteParams.length - 1);
		for (int j = 0; j < dualFiniteParams.length; j++) {
			if (j != i) {
				otherDualFiniteParams.add(dualFiniteParams[j]);
			}
		}
		final Term[] resultOuterParams = new Term[correspondingFiniteParams.length];
		int offset = 0;
		for (final Term cfp : correspondingFiniteParams) {
			final List<Term> resultInnerParams = new ArrayList<>();
			resultInnerParams.add(cfp);
			resultInnerParams.addAll(otherDualFiniteParams);
			resultOuterParams[offset] =
					QuantifierUtils.applyDualFiniteConnective(mgdScript.getScript(), quantifier, resultInnerParams);
			resultOuterParams[offset] =
					SmtUtils.quantifier(mgdScript.getScript(), quantifier, eliminatees, resultOuterParams[offset]);
			offset++;
		}
		final ILogger logger = services.getLoggingService().getLogger(QuantifierPusher.class);
		if (logger.isDebugEnabled()) {
			final CondisDepthCode cdc = CondisDepthCode
					.of(QuantifierUtils.applyDualFiniteConnective(mgdScript.getScript(), quantifier, dualFiniteParams));
			final String message = "Distributing " + resultOuterParams.length + " "
					+ QuantifierUtils.getNameOfCorrespondingJuncts(quantifier) + " over " + dualFiniteParams.length
					+ " " + QuantifierUtils.getNameOfDualJuncts(quantifier) + ". " + "Applying distributivity to a "
					+ cdc + " term";
			logger.info(message);
		}
		final Term result = QuantifierUtils.applyCorrespondingFiniteConnective(mgdScript.getScript(), quantifier,
				resultOuterParams);
		final Term simplifiedResult = simplify(services, mgdScript, SimplificationOccasion.AFTER_DISTRIBTIVITY,
				SimplificationTechnique.POLY_PAC, context, result);
		return simplifiedResult;
	}

	private static boolean isCorrespondingFinite(final Term term, final int quantifier) {
		if (term instanceof ApplicationTerm) {
			return ((ApplicationTerm) term).getFunction().getApplicationString()
					.equals(SmtUtils.getCorrespondingFiniteConnective(quantifier));
		}
		return false;
	}

	private static Term applyNewEliminationTechniquesExhaustively(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final PqeTechniques pqeTechniques, final EliminationTask inputEt) {
		final List<DualJunctionQuantifierElimination> elimtechniques =
				generateNewEliminationTechniques(pqeTechniques, mgdScript, services);
		final EliminationResult er = tryToEliminateOne(services, inputEt, elimtechniques);
		if (er == null) {
			// no elimination possible
			return null;
		} else {
			EliminationTask resultEt = er.integrateNewEliminatees();
			assert (resultEt.getQuantifiedFormulaContext() == inputEt.getQuantifiedFormulaContext())
					: "Illegal modification of context";
			// 20220807 Matthias: This simplification reduced the size of the formula in
			// 32 of 191 regression tests.
			final Term simplifiedTerm = simplify(services, mgdScript,
					SimplificationOccasion.AFTER_ELIMINATION_TECHNIQUES, SimplificationTechnique.POLY_PAC,
					resultEt.constructSubformulaContext(mgdScript.getScript()), resultEt.getTerm());
			resultEt = resultEt.update(simplifiedTerm);
			return resultEt.toTerm(mgdScript.getScript());
		}
	}

	private static EliminationResult tryToEliminateOne(final IUltimateServiceProvider services,
			final EliminationTask currentEt, final List<DualJunctionQuantifierElimination> elimtechniques) {
		final ILogger logger = services.getLoggingService().getLogger(QuantifierPusher.class);
		for (final DualJunctionQuantifierElimination djqe : elimtechniques) {
			final EliminationResult er = djqe.tryToEliminate(currentEt);
			if (logger.isDebugEnabled()) {
				final CondisDepthCode termCdc = CondisDepthCode.of(currentEt.getTerm());
				final CondisDepthCode contextCdc =
						CondisDepthCode.of(currentEt.getQuantifiedFormulaContext().getCriticalConstraint());
				if (er != null) {
					final Set<TermVariable> eliminated = new HashSet<>(currentEt.getEliminatees());
					eliminated.removeAll(er.getEliminationTask().getEliminatees());
					logger.debug(String.format("Applying %s to %s term with %s context. Eliminated %s Introduced %s",
							djqe.getAcronym(), termCdc, contextCdc, eliminated, er.getNewEliminatees()));
				} else {
					logger.debug(
							String.format("Applying %s to %s term with %s context. Could not eliminate any variable %s",
									djqe.getAcronym(), termCdc, contextCdc, currentEt.getEliminatees()));
				}

			}
			if (er != null) {
				if (er.getEliminationTask().getEliminatees().equals(currentEt.getEliminatees())) {
					logger.warn(
							"no eliminatee completely removed, nonetheless the elimination was considered successful");
				}
				return er;
			}
		}
		return null;
	}

	private static List<DualJunctionQuantifierElimination> generateNewEliminationTechniques(
			final PqeTechniques pqeTechniques, final ManagedScript mgdScript, final IUltimateServiceProvider services) {
		final List<DualJunctionQuantifierElimination> elimtechniques = new ArrayList<>();
		final boolean useSgiElimination = false;
		if (useSgiElimination) {
			elimtechniques.add(new DualJunctionSgi(mgdScript, services));
		}
		switch (pqeTechniques) {
		case ALL:
			elimtechniques.add(new DualJunctionDer(mgdScript, services, false));
			elimtechniques.add(new DualJunctionQeAdapter2014(mgdScript, services, new XnfIrd(mgdScript, services)));
			elimtechniques.add(new DualJunctionTir(mgdScript, services, true));
			elimtechniques.add(new DualJunctionQeAdapter2014(mgdScript, services, new XnfUpd(mgdScript, services)));
			elimtechniques.add(new DualJunctionDml(mgdScript, services));
			final boolean useOldEliminationForDivAndMod = false;
			if (useOldEliminationForDivAndMod) {
				elimtechniques.add(new DualJunctionDer(mgdScript, services, true));
			}
			elimtechniques.add(new DualJunctionAvt(mgdScript, services, true));
			elimtechniques.add(new DualJunctionSaa(mgdScript, services, true));
			break;
		case ALL_LOCAL:
			elimtechniques.add(new DualJunctionDer(mgdScript, services, false));
			elimtechniques.add(new DualJunctionQeAdapter2014(mgdScript, services, new XnfIrd(mgdScript, services)));
			elimtechniques.add(new DualJunctionTir(mgdScript, services, false));
			elimtechniques.add(new DualJunctionQeAdapter2014(mgdScript, services, new XnfUpd(mgdScript, services)));
			elimtechniques.add(new DualJunctionDer(mgdScript, services, true));
			break;
		case LIGHT:
			elimtechniques.add(new DualJunctionDer(mgdScript, services, false));
			elimtechniques.add(new DualJunctionQeAdapter2014(mgdScript, services, new XnfIrd(mgdScript, services)));
			elimtechniques.add(new DualJunctionTir(mgdScript, services, false));
			elimtechniques.add(new DualJunctionAvt(mgdScript, services, false));
			break;
		default:
			throw new AssertionError("unknown value " + pqeTechniques);
		}
		return elimtechniques;
	}

	public static FormulaClassification classify(final Term term) {
		if (term instanceof QuantifiedFormula) {
			final QuantifiedFormula qf = (QuantifiedFormula) term;
			return classify(qf.getQuantifier(), qf.getSubformula());
		} else {
			return FormulaClassification.NOT_QUANTIFIED;
		}
	}

	public static FormulaClassification classify(final int quantifier, final Term subformula) {
		final FormulaClassification result;
		if (subformula instanceof QuantifiedFormula) {
			final QuantifiedFormula quantifiedSubFormula = (QuantifiedFormula) subformula;
			if (quantifiedSubFormula.getQuantifier() == quantifier) {
				result = FormulaClassification.SAME_QUANTIFIER;
			} else {
				result = FormulaClassification.DUAL_QUANTIFIER;
			}
		} else if (subformula instanceof ApplicationTerm) {
			final ApplicationTerm appTerm = (ApplicationTerm) subformula;
			if (QuantifierUtils.isDualFiniteJunction(quantifier, appTerm)) {
				result = FormulaClassification.DUAL_FINITE_CONNECTIVE;
			} else if (QuantifierUtils.isCorrespondingFiniteJunction(quantifier, appTerm)) {
				result = FormulaClassification.CORRESPONDING_FINITE_CONNECTIVE;
			} else {
				result = FormulaClassification.ATOM;
			}
		} else {
			result = FormulaClassification.ATOM;
		}
		return result;
	}

	public static Term processDualQuantifier(final IUltimateServiceProvider services, final ManagedScript mgdScript,
			final boolean applyDistributivity, final PqeTechniques pqeTechniques,
			final SimplificationTechnique simplificationTechnique, final EliminationTask et) {
		assert et.getTerm() instanceof QuantifiedFormula;
		final QuantifiedFormula quantifiedSubFormula = (QuantifiedFormula) et.getTerm();
		assert quantifiedSubFormula.getQuantifier() == SmtUtils.getOtherQuantifier(et.getQuantifier());
		// The subformula of `et` is the quantified formula quantifiedSubFormula, hence it gets the context of the
		// subformula. The context inside quantifiedSubFormula is constructed when quantifiedSubFormula is processed.
		final Context subformulaContext = et.constructSubformulaContext(mgdScript.getScript());
		final Term quantifiedSubFormulaPushed = QuantifierPushTermWalker.eliminate(services, mgdScript,
				applyDistributivity, pqeTechniques, simplificationTechnique, subformulaContext, quantifiedSubFormula);
		final Term result = SmtUtils.quantifier(mgdScript.getScript(), et.getQuantifier(),
				new HashSet<>(et.getEliminatees()), quantifiedSubFormulaPushed);
		return result;
	}

	public static Term simplify(final IUltimateServiceProvider services, final ManagedScript mgdScript,
			final SimplificationOccasion occasion, final SimplificationTechnique simplificationTechnique,
			final Context context, final Term term) {
		if (simplificationTechnique == SimplificationTechnique.POLY_PAC) {
			// Pass the critical constraint as a PolyPoNeContext, its facts are already converted.
			final Term result =
					PolyPacSimplificationTermWalker.simplify(services, mgdScript, context.getPolyPoNeContext(), term);
			final ILogger logger = services.getLoggingService().getLogger(QuantifierPusher.class);
			if (logger.isDebugEnabled()) {
				final CondisDepthCode termCdc = CondisDepthCode.of(term);
				logger.info(String.format("Simplification %s via %s: tree size %s -> %s CDC code %s",
						occasion.getLogString(), simplificationTechnique, new DAGSize().treesize(term),
						new DAGSize().treesize(result), termCdc));
			}
			return result;
		}
		final ExtendedSimplificationResult esr = SmtUtils.simplifyWithStatistics(mgdScript, term,
				context.getCriticalConstraint(), services, simplificationTechnique);
		final ILogger logger = services.getLoggingService().getLogger(QuantifierPusher.class);
		if (logger.isDebugEnabled()) {
			final CondisDepthCode termCdc = CondisDepthCode.of(term);
			logger.info("Simplification " + occasion.getLogString() + " via " + String.valueOf(simplificationTechnique)
					+ ": " + esr.buildSizeReductionMessage() + " CDC code " + termCdc);
		}
		return esr.getSimplifiedTerm();
	}

}
