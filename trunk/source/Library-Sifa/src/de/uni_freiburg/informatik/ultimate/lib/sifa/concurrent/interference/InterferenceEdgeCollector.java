/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Library-Sifa plug-in.
 *
 * The ULTIMATE Library-Sifa plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Library-Sifa plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Library-Sifa plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Library-Sifa plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Library-Sifa plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference;

import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.IcfgUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.relations.TransFormulaToInterferencePredicate;

/**
 * Collects the edges that may interfere with other threads and translates their transformulas into relations on global
 * variables. The invariant at the source location of an edge may change between iterations, but its transformula stays
 * the same. We therefore translate each edge only once.
 */
public final class InterferenceEdgeCollector {

	private final Map<IcfgLocation, List<TranslatedEdgeInterference>> mTranslatedEdgesBySource;

	public InterferenceEdgeCollector(final IIcfg<IcfgLocation> icfg,
			final TransFormulaToInterferencePredicate translator) {
		mTranslatedEdgesBySource = translateEdges(icfg, translator);
	}

	public Set<IcfgLocation> getSourceLocations() {
		return mTranslatedEdgesBySource.keySet();
	}

	public List<TranslatedEdgeInterference> getAllTranslatedEdges() {
		return mTranslatedEdgesBySource.values().stream().flatMap(List::stream).toList();
	}

	public List<TranslatedEdgeInterference> collect(final Map<IcfgLocation, IPredicate> locationInvariants) {
		return locationInvariants.keySet().stream().map(mTranslatedEdgesBySource::get).filter(Objects::nonNull)
				.flatMap(List::stream).toList();
	}

	private static Map<IcfgLocation, List<TranslatedEdgeInterference>> translateEdges(final IIcfg<IcfgLocation> icfg,
			final TransFormulaToInterferencePredicate translator) {
		final Map<IcfgLocation, List<TranslatedEdgeInterference>> translatedEdgesBySource = new LinkedHashMap<>();
		IcfgUtils.getAllLocations(icfg).forEach(source -> {
			final List<TranslatedEdgeInterference> translatedEdges = new ArrayList<>();
			for (final IcfgEdge edge : source.getOutgoingEdges()) {
				final TranslatedEdgeInterference translated = translateEdge(source, edge, translator);
				if (translated != null) {
					translatedEdges.add(translated);
				}
			}
			if (!translatedEdges.isEmpty()) {
				translatedEdges.sort(InterferenceUtils.INTERFERENCE_EDGE_ORDER);
				translatedEdgesBySource.put(source, List.copyOf(translatedEdges));
			}
		});
		return Collections.unmodifiableMap(translatedEdgesBySource);
	}

	private static TranslatedEdgeInterference translateEdge(final IcfgLocation source, final IcfgEdge edge,
			final TransFormulaToInterferencePredicate translator) {
		final IcfgLocation target = edge.getTarget();
		if (target == null || edge.getTransformula() == null) {
			return null;
		}
		final String forkedProcedureName = InterferenceUtils.getForkedProcedureNameOrNull(edge);
		final boolean interferenceRelevant = InterferenceUtils.hasRelevantInterferenceEffect(edge);
		// Even an assignment to a local variable can change the abstract location of the thread.
		if (!interferenceRelevant && translator.isLocationStutterStep(source, target)) {
			return null;
		}
		final Set<IProgramVar> additionallyChangedGlobals = InterferenceUtils.getAdditionalChangedGlobals(edge);
		final IPredicate transitionPredicate = forkedProcedureName == null
				? translator.translateForInterference(edge.getTransformula(), source.getProcedure(), source, target,
						additionallyChangedGlobals)
				: translator.translateForInterferenceWithFork(edge.getTransformula(), source.getProcedure(), source,
						target, forkedProcedureName, translator.getInitialLocation(forkedProcedureName),
						additionallyChangedGlobals);
		return new TranslatedEdgeInterference(source, target, InterferenceGrouping.keyFor(translator, source, target),
				transitionPredicate,
				InterferenceUtils.getChangedGlobals(edge.getTransformula(), additionallyChangedGlobals),
				forkedProcedureName);
	}
}
