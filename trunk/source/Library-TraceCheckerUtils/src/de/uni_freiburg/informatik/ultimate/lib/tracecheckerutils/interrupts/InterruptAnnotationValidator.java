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
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts;

import java.math.BigInteger;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation.ISRLocation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptBoundary;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.SetPriorityAnnotation;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IActionWithBranchEncoders;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgInternalTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.BitvectorUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.ArrayUpdate;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays.ArrayUpdate.ArrayUpdateException;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/** Checks ISR annotations and standalone priority updates against the final ICFG. */
public final class InterruptAnnotationValidator {
	private InterruptAnnotationValidator() {
	}

	/**
	 * Validates annotations without modifying the ICFG. The marked wrapper template and its thread instances are each
	 * checked independently. Graphs with interrupt annotations but without boundary metadata cannot be validated.
	 *
	 * @param icfg
	 *            The final ICFG, including the ISR wrapper registry and boundary markers.
	 * @return Whether every ISR annotation has the expected location role and IRQ and every priority update is
	 *         standalone.
	 */
	public static boolean validate(final IIcfg<?> icfg) {
		final Map<IElement, InterruptAnnotation> expected = new HashMap<>();
		final var wrappers = new HashSet<String>();
		try {
			for (final var region : InterruptRegionAnnotator.collectRegions(icfg)) {
				final var entry = region.boundary().asAnnotation(ISRLocation.ENTRY);
				expected.put(region.guard(), entry);
				expected.put(region.guard().getSource(), entry);
				wrappers.add(region.guard().getPrecedingProcedure());

				final var inner = region.boundary().asAnnotation(ISRLocation.ISR);
				region.interior().forEach(location -> expected.put(location, inner));
				region.body().forEach(edge -> expected.put(edge, inner));
			}
		} catch (final UnsupportedOperationException e) {
			return false;
		}

		for (final var procedure : icfg.getProgramPoints().values()) {
			for (final var location : procedure.values()) {
				if (!matches(location, expected.remove(location))) {
					return false;
				}
				for (final var edge : location.getOutgoingEdges()) {
					final var setPriority = SetPriorityAnnotation.getAnnotation(edge);
					if (!matches(edge, expected.remove(edge))
							|| (InterruptBoundary.getAnnotation(edge) != null
									&& !wrappers.contains(edge.getPrecedingProcedure()))
							|| (setPriority != null && !isStandaloneSetPriority(edge, setPriority))) {
						return false;
					}
				}
			}
		}
		return expected.isEmpty();
	}

	/**
	 * Checks that every edge annotated with {@link SetPriorityAnnotation} in the ICFG is a standalone priority
	 * assignment matching its annotation.
	 */
	public static void validateSetPriorityEdges(final IIcfg<?> icfg) {
		for (final var procedure : icfg.getProgramPoints().values()) {
			for (final var location : procedure.values()) {
				for (final var edge : location.getOutgoingEdges()) {
					final var setPriority = SetPriorityAnnotation.getAnnotation(edge);
					if (setPriority != null && !isStandaloneSetPriority(edge, setPriority)) {
						throw new UnsupportedOperationException(
								"Invalid set-priority edge in " + edge.getPrecedingProcedure()
										+ ": priority assignment is no longer a standalone update");
					}
				}
			}
		}
	}

	/**
	 * Checks whether an edge carrying a {@link SetPriorityAnnotation} is a standalone priority array update.
	 */
	public static boolean isStandaloneSetPriority(final IIcfgTransition<?> edge,
			final SetPriorityAnnotation annotation) {
		if (!(edge instanceof IIcfgInternalTransition<?>)) {
			return false;
		}
		// Parallel composition can retain branch encoders only in the alternate transformula.
		if (edge instanceof final IActionWithBranchEncoders action
				&& !action.getTransitionFormulaWithBranchEncoders().getBranchEncoders().isEmpty()) {
			return false;
		}
		final var transFormula = edge.getTransformula();
		if (!transFormula.getAuxVars().isEmpty() || !transFormula.getBranchEncoders().isEmpty()
				|| transFormula.getAssignedVars().size() != 1 || transFormula.getInVars().size() != 1
				|| transFormula.getOutVars().size() != 1) {
			return false;
		}
		final var assignedVar = transFormula.getAssignedVars().iterator().next();
		if (!SetPriorityAnnotation.PRIORITIES_VARIABLE.equals(assignedVar.getGloballyUniqueId())) {
			return false;
		}
		final var inTerm = transFormula.getInVars().get(assignedVar);
		final var outTerm = transFormula.getOutVars().get(assignedVar);
		if (inTerm == null || outTerm == null) {
			return false;
		}
		final ArrayUpdate update;
		try {
			update = new ArrayUpdate(transFormula.getFormula(), false, true);
		} catch (final ArrayUpdateException e) {
			return false;
		}
		if (!inTerm.equals(update.getOldArray()) || !outTerm.equals(update.getNewArray())
				|| update.getIndex().size() != 1) {
			return false;
		}
		final var irqIndex = extractIntegerConstant(update.getIndex().get(0));
		final var priority = extractIntegerConstant(update.getValue());
		return BigInteger.valueOf(annotation.getIrqIndex()).equals(irqIndex)
				&& annotation.getPriority().equals(priority);
	}

	private static BigInteger extractIntegerConstant(final Term term) {
		if (SmtSortUtils.isIntSort(term.getSort())) {
			if (term instanceof final ConstantTerm constTerm) {
				final var rational = SmtUtils.toRational(constTerm);
				return rational.isIntegral() ? rational.numerator() : null;
			}
			if (term instanceof final ApplicationTerm app && app.getFunction().isIntern()
					&& "-".equals(app.getFunction().getName()) && app.getParameters().length == 1) {
				final var operand = extractIntegerConstant(app.getParameters()[0]);
				return operand == null ? null : operand.negate();
			}
			return null;
		}
		if (SmtSortUtils.isBitvecSort(term.getSort())) {
			final var bvConst = BitvectorUtils.constructBitvectorConstant(term);
			return bvConst == null ? null : bvConst.toSignedInt();
		}
		return null;
	}

	private static boolean matches(final IElement element, final InterruptAnnotation expected) {
		final var actual = InterruptAnnotation.getAnnotation(element);
		if (expected == null || actual == null) {
			return expected == actual;
		}
		return expected.getLocation() == actual.getLocation() && expected.getIrq().equals(actual.getIrq());
	}
}
