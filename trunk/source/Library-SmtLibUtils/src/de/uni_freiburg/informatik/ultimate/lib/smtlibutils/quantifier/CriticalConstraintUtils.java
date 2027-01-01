/*
 * Copyright (C) 2021 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2021 University of Freiburg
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
import java.util.List;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.PolyPacSimplificationTermWalker;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.NnfTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.NnfTransformer.QuantifierHandling;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Static methods for computing the critical constraint of a subformula from the critical constraint of its parent. The
 * critical constraint is explained in "Small Formulas for Large Programms: On-Line Constraint Simplification in
 * Scalable Static Analysis" by Isil Dillig, Thomas Dillig and Alex Aiken. See also {@link Context}.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public final class CriticalConstraintUtils {

	/**
	 * Transformations that can be done with the critical constraint.
	 *
	 *
	 */
	public enum CcTransformation {
		NONE,
		/**
		 * Bring negated siblings in for critical constraint in NNF. This seems beneficial for the
		 * {@link PolyPacSimplificationTermWalker}: If the sibling is a disjunction, we effectively add the negated
		 * disjuncts conjunctively to the critical constraint negated conjuncts are potentially polynomials. One may
		 * wonder if negated siblings can be disjunctions, since we negate the siblings only if the root is a
		 * disjunction. However this happens at a stage of the algorithm where children of the disjunction are
		 * processed, children may become disjunctions during the processing and and the root disjunction is only
		 * flattened after the processing. This comes however with two shortcomings.
		 * <li>(1) The obvious costs for the NNF transformation.
		 * <li>(2) If a sibling `(not F)` is in NNF, the {@link PolyPacSimplificationTermWalker} will not see that it is
		 * the negation of `F` (unless `F` is an atom).
		 */
		TO_NNF,
		/**
		 * Bring siblings to NNF and replace all quantified formulas by true.
		 */
		OVERAPPROXIMATE_QUANTIFIERS,
		/**
		 * Optimization of {@link #TO_NNF} that addresses both shortcomings mentioned in {@link #TO_NNF}. The negated
		 * siblings are only pushed one step inwards if the sibling is a disjunction. However an empirical evaluation
		 * shows that {@link #NONE} outputs smaller slightly smaller results than {@link #PUSH_DISJUNCTION_ONE_STEP} and
		 * is faster.
		 */
		PUSH_DISJUNCTION_ONE_STEP
	}

	private CriticalConstraintUtils() {
		// do not instantiate
	}

	/**
	 * Transformation of an initial critical constraint. If the {@link CcTransformation} is
	 * {@link CcTransformation#OVERAPPROXIMATE_QUANTIFIERS}, we replace the quantified formulas of the critical
	 * constraint by true.
	 */
	public static Term transformInitialCriticalConstraint(final Script script, final Term criticalConstraint,
			final CcTransformation ccTransformation) {
		if (ccTransformation == CcTransformation.OVERAPPROXIMATE_QUANTIFIERS) {
			return QuantifierOverapproximator.apply(script, criticalConstraint);
		}
		return criticalConstraint;
	}

	/**
	 * @param parentCriticalConstraint
	 *            If ccTransformation is {@link CcTransformation#OVERAPPROXIMATE_QUANTIFIERS}, the critical constraint
	 *            of the parent must not contain quantified formulas (which holds for the critical constraint of a
	 *            {@link Context}).
	 */
	public static Term buildCriticalContraintForQuantifiedFormula(final Script script,
			final Term parentCriticalConstraint, final Collection<TermVariable> boundVars,
			final CcTransformation ccTransformation) {
		final Term quantified =
				SmtUtils.quantifier(script, QuantifiedFormula.EXISTS, boundVars, parentCriticalConstraint);
		final Term result;
		if (ccTransformation == CcTransformation.OVERAPPROXIMATE_QUANTIFIERS) {
			assert QuantifierUtils.isQuantifierFree(parentCriticalConstraint) : "parent was not overapproximated";
			// The only quantified formula is the one that we constructed here (if some boundVar occurs in the parent's
			// critical constraint). We replace it by true.
			result = (quantified instanceof QuantifiedFormula ? script.term("true") : quantified);
		} else {
			result = quantified;
		}
		return result;
	}

	/**
	 * Keep only the conjuncts of the parentCriticalConstraint that do not contain any of the bound variables. We assume
	 * that the parentCriticalConstraint is a conjunction of atoms.
	 */
	public static Term buildConjunctiveCriticalContraintForQuantifiedFormula(final Script script,
			final Term parentCriticalConstraint, final List<TermVariable> boundVars) {
		final Term[] conjuncts = SmtUtils.getConjuncts(parentCriticalConstraint);
		final List<Term> resultConjuncts = new ArrayList<>();
		for (final Term conjunct : conjuncts) {
			assert SmtUtils.isAtomicFormula(conjunct) : "non-atom in critical constraint";
			if (!Arrays.stream(conjunct.getFreeVars()).anyMatch(boundVars::contains)) {
				resultConjuncts.add(conjunct);
			}
		}
		return SmtUtils.and(script, resultConjuncts);
	}

	/**
	 * @param parentCriticalConstraint
	 *            If ccTransformation is {@link CcTransformation#OVERAPPROXIMATE_QUANTIFIERS}, the critical constraint
	 *            of the parent must not contain quantified formulas (which holds for the critical constraint of a
	 *            {@link Context}).
	 */
	public static Term buildCriticalConstraintForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final Term parentCriticalConstraint, final FunctionSymbol symb,
			final List<Term> allParams, final int selectedParam, final CcTransformation ccTransformation) {
		final List<Term> otherParams = new ArrayList<>(allParams);
		otherParams.remove(selectedParam);
		return buildCriticalConstraintForConDis(services, mgdScript, parentCriticalConstraint,
				symb.getApplicationString(), otherParams, ccTransformation);
	}

	/**
	 * @param parentCriticalConstraint
	 *            If ccTransformation is {@link CcTransformation#OVERAPPROXIMATE_QUANTIFIERS}, the critical constraint
	 *            of the parent must not contain quantified formulas (which holds for the critical constraint of a
	 *            {@link Context}).
	 */
	private static Term buildCriticalConstraintForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final Term parentCriticalConstraint, final String connective,
			final List<Term> otherParams, final CcTransformation ccTransformation) {
		final List<Term> newConjuncts =
				buildNewConjunctsForConDis(services, mgdScript, connective, otherParams, ccTransformation);
		return buildCriticalConstraintForConDis(mgdScript.getScript(), parentCriticalConstraint, newConjuncts,
				ccTransformation);
	}

	/**
	 * @param newConjuncts
	 *            the result of {@link #buildNewConjunctsForConDis}
	 * @param parentCriticalConstraint
	 *            If ccTransformation is {@link CcTransformation#OVERAPPROXIMATE_QUANTIFIERS}, the critical constraint
	 *            of the parent must not contain quantified formulas (which holds for the critical constraint of a
	 *            {@link Context}).
	 * @return the conjunction of the parentCriticalConstraint and the newConjuncts
	 */
	public static Term buildCriticalConstraintForConDis(final Script script, final Term parentCriticalConstraint,
			final List<Term> newConjuncts, final CcTransformation ccTransformation) {
		assert (ccTransformation != CcTransformation.OVERAPPROXIMATE_QUANTIFIERS
				|| QuantifierUtils.isQuantifierFree(parentCriticalConstraint)) : "parent was not overapproximated";
		final List<Term> ccConjuncts = new ArrayList<>(newConjuncts.size() + 1);
		ccConjuncts.add(parentCriticalConstraint);
		ccConjuncts.addAll(newConjuncts);
		return SmtUtils.and(script, ccConjuncts);
	}

	/**
	 * @return the conjuncts that the critical constraint of a parameter of a conjunction or disjunction
	 *         ({@code connective}) has in addition to the critical constraint of the conjunction or disjunction, i.e.,
	 *         the transformed siblings {@code otherParams} (for a conjunction) resp. the transformed negated siblings
	 *         (for a disjunction). Empty for an equality.
	 */
	public static List<Term> buildNewConjunctsForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final String connective, final List<Term> otherParams,
			final CcTransformation ccTransformation) {
		final List<Term> ccConjuncts = new ArrayList<>(otherParams.size());
		if (connective.equals("and")) {
			if (ccTransformation == CcTransformation.OVERAPPROXIMATE_QUANTIFIERS) {
				for (final Term otherParam : otherParams) {
					ccConjuncts.add(QuantifierOverapproximator.apply(mgdScript.getScript(), otherParam));
				}
			} else {
				ccConjuncts.addAll(otherParams);
			}
		} else if (connective.equals("or")) {
			for (final Term otherParam : otherParams) {
				final Term otherParamNegated;
				switch (ccTransformation) {
				case NONE:
					otherParamNegated = SmtUtils.not(mgdScript.getScript(), otherParam);
					break;
				case PUSH_DISJUNCTION_ONE_STEP:
					assert !SmtUtils.isFunctionApplication(otherParam, "=>") : "Implication not allowed here";
					if (SmtUtils.isFunctionApplication(otherParam, "or")) {
						otherParamNegated = NnfTransformer.pushNot1StepInside(mgdScript.getScript(), otherParam,
								QuantifierHandling.CRASH);
					} else {
						otherParamNegated = SmtUtils.not(mgdScript.getScript(), otherParam);
					}
					break;
				case OVERAPPROXIMATE_QUANTIFIERS:
					otherParamNegated = QuantifierOverapproximator.apply(mgdScript.getScript(),
							new NnfTransformer(mgdScript, services, QuantifierHandling.KEEP)
									.transform(SmtUtils.not(mgdScript.getScript(), otherParam)));
					break;
				case TO_NNF:
					otherParamNegated = new NnfTransformer(mgdScript, services, QuantifierHandling.KEEP)
							.transform(SmtUtils.not(mgdScript.getScript(), otherParam));
					break;
				default:
					throw new AssertionError("unknown value " + ccTransformation);

				}
				ccConjuncts.add(otherParamNegated);
			}
		} else if (connective.equals("=")) {
			// Do not add any conjuncts. Equalities do not contribute to the critical constraint.
			// TODO 20210516 Matthias: Decide whether we really want to support non-NNF
			// terms here.
		} else {
			throw new AssertionError("Supported: conjunction and disjunction. Got: " + connective);
		}
		return ccConjuncts;
	}

	public static Term buildConjunctiveCriticalConstraintForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final Term parentCriticalConstraint, final FunctionSymbol symb,
			final List<Term> allParams, final int selectedParam) {
		final List<Term> otherParams = new ArrayList<>(allParams);
		otherParams.remove(selectedParam);
		return buildConjunctiveCriticalConstraintForConDis(services, mgdScript, parentCriticalConstraint, symb,
				otherParams);
	}

	private static Term buildConjunctiveCriticalConstraintForConDis(final IUltimateServiceProvider services,
			final ManagedScript mgdScript, final Term parentCriticalConstraint, final FunctionSymbol symb,
			final List<Term> otherParams) {
		Term result;
		if (symb.getName().equals("and")) {
			result = SmtUtils.and(mgdScript.getScript(),
					otherParams.stream().filter(SmtUtils::isAtomicFormula).collect(Collectors.toList()));
		} else if (symb.getName().equals("or")) {
			final List<Term> otherParamsNegated = otherParams.stream().filter(SmtUtils::isAtomicFormula)
					.map(x -> new NnfTransformer(mgdScript, services, QuantifierHandling.KEEP)
							.transform(SmtUtils.not(mgdScript.getScript(), x)))
					.collect(Collectors.toList());
			result = SmtUtils.and(mgdScript.getScript(), otherParamsNegated);
		} else if (symb.getName().equals("=")) {
			// TODO 20210516 Matthias: Decide whether we really want to support non-NNF
			// terms here.
			result = mgdScript.getScript().term("true");
		} else {
			throw new AssertionError("only conjunction and disjunction are supported");
		}
		result = SmtUtils.and(mgdScript.getScript(), result, parentCriticalConstraint);
		return result;
	}
}
