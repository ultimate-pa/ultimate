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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation.ISRLocation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptBoundary;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.ConditionAnnotation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgInternalTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;

/** Reconstructs marked ISR regions after ICFG construction and thread instantiation. */
public final class InterruptRegionAnnotator {
	private InterruptRegionAnnotator() {
	}

	/** Annotates marked regions and indexes their guards and body edges by membership. */
	public static Map<IIcfgTransition<?>, RegionInfo> annotate(final IIcfg<?> icfg) {
		assert InterruptAnnotationValidator.validateSetPriorityEdges(icfg)
				: "Invalid set-priority edge: priority assignment is no longer a standalone update";
		final Map<IIcfgTransition<?>, RegionInfo> membership = new HashMap<>();
		for (final var region : collectRegions(icfg)) {
			final var entry = region.boundary().asAnnotation(ISRLocation.ENTRY);
			entry.annotate(region.guard());
			entry.annotate(region.guard().getSource());
			final var inner = region.boundary().asAnnotation(ISRLocation.ISR);
			region.interior().forEach(inner::annotate);
			region.body().forEach(inner::annotate);

			final Set<IIcfgTransition<?>> members = new HashSet<>(region.body());
			members.add(region.guard());
			final var info = new RegionInfo(members, region.guard(), region.containsLoop(), region.containsBranching());
			for (final var edge : members) {
				membership.put(edge, info);
			}
		}
		return Map.copyOf(membership);
	}

	static List<Region> collectRegions(final IIcfg<?> icfg) {
		final var templates = InterruptBoundary.Wrappers.getProcedures(icfg);
		if (templates.isEmpty()) {
			return List.of();
		}
		final var procedures = new HashSet<>(templates);
		for (final var instances : icfg.getCfgSmtToolkit().getConcurrencyInformation().getThreadInstanceMap()
				.values()) {
			for (final var instance : instances) {
				if (templates.contains(instance.getThreadTemplateName())) {
					procedures.add(instance.getThreadInstanceName());
				}
			}
		}

		final List<Region> regions = new ArrayList<>();
		for (final var procedure : procedures) {
			regions.add(collectRegion(icfg, procedure));
		}
		return regions;
	}

	private static Region collectRegion(final IIcfg<?> icfg, final String procedure) {
		final var points = icfg.getProgramPoints().get(procedure);
		require(points != null, procedure, "missing wrapper procedure");
		final Set<IIcfgTransition<?>> guards = new HashSet<>();
		final Set<IIcfgTransition<?>> completions = new HashSet<>();
		for (final var point : points.values()) {
			for (final var edge : point.getOutgoingEdges()) {
				final var boundary = InterruptBoundary.getAnnotation(edge);
				if (boundary == null) {
					continue;
				}
				if (boundary.getKind() == InterruptBoundary.Kind.COMPLETION) {
					completions.add(edge);
				} else {
					final var condition = ConditionAnnotation.getAnnotation(edge);
					require(condition != null, procedure, "dispatch guard lost its branch polarity");
					if (!condition.isNegated()) {
						guards.add(edge);
					}
				}
			}
		}
		require(guards.size() == 1, procedure, "expected exactly one positive dispatch guard");
		final var guard = guards.iterator().next();
		final var boundary = InterruptBoundary.getAnnotation(guard);
		final var tf = guard.getTransformula();
		require(guard instanceof IIcfgInternalTransition<?> && tf.getAssignedVars().isEmpty()
				&& tf.getInVars().entrySet().stream()
						.anyMatch(e -> boundary.getEnabledVariable().equals(e.getKey().getGloballyUniqueId())
								&& tf.getFormula().equals(e.getValue())),
				procedure, "dispatch guard is no longer a standalone assume of the enabled variable");

		final var dispatcher = guard.getSource();
		final Set<IcfgLocation> exits = new HashSet<>();
		final var errors = icfg.getProcedureErrorNodes().get(procedure);
		if (errors != null) {
			exits.addAll(errors);
		}
		for (final var completion : completions) {
			final var completionTf = completion.getTransformula();
			require(completion instanceof IIcfgInternalTransition<?>
					&& boundary.hasSameOwner(InterruptBoundary.getAnnotation(completion))
					&& SmtUtils.isTrueLiteral(completionTf.getFormula()) && completionTf.getAssignedVars().isEmpty()
					&& completion.getSource().getOutgoingEdges().size() == 1, procedure,
					"completion marker is no longer a standalone no-op");
			exits.add(completion.getSource());
		}

		final var pending = new ArrayDeque<DfsVisit>();
		final Set<IcfgLocation> active = new HashSet<>();
		final Set<IcfgLocation> interior = new HashSet<>();
		final Set<IcfgLocation> reachedExits = new HashSet<>();
		final Set<IIcfgTransition<?>> body = new HashSet<>();
		boolean containsLoop = false;
		boolean containsBranching = false;
		pending.push(new DfsVisit(guard.getTarget(), false));
		while (!pending.isEmpty()) {
			final var visit = pending.pop();
			final var location = visit.location();
			if (visit.leaving()) {
				active.remove(location);
				continue;
			}
			require(location != dispatcher && procedure.equals(location.getProcedure())
					&& location != icfg.getProcedureExitNodes().get(procedure), procedure,
					"handler left its region without a completion marker");
			if (exits.contains(location)) {
				reachedExits.add(location);
				continue;
			}
			containsLoop |= active.contains(location);
			if (interior.add(location)) {
				active.add(location);
				pending.push(new DfsVisit(location, true));
				final var outgoing = location.getOutgoingEdges();
				require(!outgoing.isEmpty(), procedure, "unmarked terminal location in handler");
				containsBranching |= outgoing.size() > 1;
				for (final var edge : outgoing) {
					require(edge instanceof IIcfgInternalTransition<?>, procedure,
							"handler contains a non-internal edge");
					body.add(edge);
					pending.push(new DfsVisit(edge.getTarget(), false));
				}
			}
		}
		for (final var location : interior) {
			checkIncomingEdges(location, guard, body, procedure);
		}
		for (final var location : reachedExits) {
			checkIncomingEdges(location, guard, body, procedure);
		}
		for (final var completion : completions) {
			require(reachedExits.contains(completion.getSource()) && !interior.contains(completion.getTarget())
					&& !reachedExits.contains(completion.getTarget()), procedure,
					"completion marker does not leave the handler");
			// Keep the ISR active until the marker executes, but exclude the marker edge from the summary.
			if (errors == null || !errors.contains(completion.getSource())) {
				interior.add(completion.getSource());
			}
		}

		return new Region(boundary, guard, interior, body, containsLoop, containsBranching);
	}

	private static void checkIncomingEdges(final IcfgLocation location, final IIcfgTransition<?> guard,
			final Set<IIcfgTransition<?>> body, final String procedure) {
		require(location.getIncomingEdges().stream().allMatch(e -> e == guard || body.contains(e)), procedure,
				"handler has an incoming edge that bypasses the dispatch guard");
	}

	private static void require(final boolean condition, final String procedure, final String message) {
		if (!condition) {
			throw new UnsupportedOperationException("Cannot reconstruct ISR in " + procedure + ": " + message);
		}
	}

	/**
	 * Membership and control-flow properties of an ISR region. The members include the dispatch guard. The flags
	 * describe the body, including branches to error locations and excluding the dispatcher and completion edges.
	 */
	public record RegionInfo(Set<IIcfgTransition<?>> members, IIcfgTransition<?> guard, boolean containsLoop,
			boolean containsBranching) {
		public RegionInfo {
			members = Set.copyOf(members);
		}
	}

	record Region(InterruptBoundary boundary, IIcfgTransition<?> guard, Set<IcfgLocation> interior,
			Set<IIcfgTransition<?>> body, boolean containsLoop, boolean containsBranching) {
	}

	private record DfsVisit(IcfgLocation location, boolean leaving) {
	}
}
