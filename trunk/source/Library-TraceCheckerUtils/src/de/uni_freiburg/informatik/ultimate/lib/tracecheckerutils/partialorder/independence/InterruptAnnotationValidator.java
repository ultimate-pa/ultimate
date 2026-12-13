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

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation.ISRLocation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptBoundary;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;

/** Checks ISR annotations against the regions described by the ICFG's dispatch and completion markers. */
public final class InterruptAnnotationValidator {
	private InterruptAnnotationValidator() {
	}

	/**
	 * Validates annotations without modifying the ICFG. The marked wrapper template and its thread instances are each
	 * checked independently. Graphs with interrupt annotations but without boundary metadata cannot be validated.
	 *
	 * @param icfg
	 *            The final ICFG, including the ISR wrapper registry and boundary markers.
	 * @return Whether every ISR annotation has the expected location role and IRQ.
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
					if (!matches(edge, expected.remove(edge)) || InterruptBoundary.getAnnotation(edge) != null
							&& !wrappers.contains(edge.getPrecedingProcedure())) {
						return false;
					}
				}
			}
		}
		return expected.isEmpty();
	}

	private static boolean matches(final IElement element, final InterruptAnnotation expected) {
		final var actual = InterruptAnnotation.getAnnotation(element);
		if (expected == null || actual == null) {
			return expected == actual;
		}
		return expected.getLocation() == actual.getLocation() && expected.getIrq().equals(actual.getIrq());
	}
}
