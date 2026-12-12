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
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.domain;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Set;
import java.util.WeakHashMap;
import java.util.function.BinaryOperator;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.SymbolicTools;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Partitions states according to the abstract locations of the threads. We apply join and widening separately to each
 * partition to preserve the relation between thread locations and the values of program variables.
 */
public final class LocationPartitionedDomain implements IDomain {
	// This partition contains disjuncts without a location equality. If we exceed the maximum number
	// of partitions, we also merge the surplus partitions into this one.
	private static final Map<String, Term> CATCH_ALL = Map.of();

	private final IDomain mUnderlyingDomain;
	private final SymbolicTools mTools;
	private final Set<String> mLocationVariableNames;
	private final int mMaxPartitions;
	private final int mMaxDisjunctsPerPartition;
	private final WeakHashMap<IPredicate, Map<Map<String, Term>, IPredicate>> mPartitionCache = new WeakHashMap<>();

	private LocationPartitionedDomain(final IDomain underlying, final SymbolicTools tools,
			final Set<String> locationVariableNames, final int maxPartitions, final int maxDisjunctsPerPartition) {
		mUnderlyingDomain = underlying;
		mTools = tools;
		mLocationVariableNames = Set.copyOf(locationVariableNames);
		mMaxPartitions = maxPartitions;
		mMaxDisjunctsPerPartition = maxDisjunctsPerPartition;
	}

	public static LocationPartitionedDomain create(final IDomain underlying, final SymbolicTools tools,
			final Map<String, TermVariable> locationVariablesByThread, final int maxPartitions,
			final int maxDisjunctsPerPartition) {
		final Set<String> names = new LinkedHashSet<>();
		locationVariablesByThread.values().forEach(tv -> names.add(tv.getName()));
		return new LocationPartitionedDomain(underlying, tools, names, maxPartitions, maxDisjunctsPerPartition);
	}

	@Override
	public IPredicate join(final IPredicate lhs, final IPredicate rhs) {
		return combine(lhs, rhs, mUnderlyingDomain::join);
	}

	@Override
	public IPredicate widen(final IPredicate old, final IPredicate widenWith) {
		return combine(old, widenWith, mUnderlyingDomain::widen);
	}

	@Override
	public IPredicate alpha(final IPredicate pred) {
		return mUnderlyingDomain.alpha(pred);
	}

	@Override
	public ResultForAlteredInputs isEqBottom(final IPredicate pred) {
		return mUnderlyingDomain.isEqBottom(pred);
	}

	@Override
	public ResultForAlteredInputs isSubsetEq(final IPredicate subset, final IPredicate superset) {
		return mUnderlyingDomain.isSubsetEq(subset, superset);
	}

	private IPredicate combine(final IPredicate lhs, final IPredicate rhs, final BinaryOperator<IPredicate> op) {
		final Map<Map<String, Term>, IPredicate> left = partitionByLocation(lhs);
		final Map<Map<String, Term>, IPredicate> right = partitionByLocation(rhs);
		final Set<Map<String, Term>> keys = new LinkedHashSet<>(left.keySet());
		keys.addAll(right.keySet());
		final List<Term> disjuncts = new ArrayList<>();
		for (final Map<String, Term> key : keys) {
			final IPredicate l = left.get(key);
			final IPredicate r = right.get(key);
			final IPredicate combined;
			if (l == null) {
				combined = r;
			} else if (r == null) {
				combined = l;
			} else {
				combined = op.apply(l, r);
			}
			if (!SmtUtils.isFalseLiteral(combined.getFormula())) {
				disjuncts.add(combined.getFormula());
			}
		}
		if (disjuncts.isEmpty()) {
			return mTools.bottom();
		}
		return mTools.orT(disjuncts);
	}

	private Map<Map<String, Term>, IPredicate> partitionByLocation(final IPredicate pred) {
		return mPartitionCache.computeIfAbsent(pred, this::computePartitions);
	}

	private Map<Map<String, Term>, IPredicate> computePartitions(final IPredicate pred) {
		final Map<Map<String, Term>, List<Term>> groups = new LinkedHashMap<>();
		for (final Term disjunct : mTools.dnfDisjuncts(pred)) {
			groups.computeIfAbsent(partitionKeyOf(disjunct), k -> new ArrayList<>()).add(disjunct);
		}
		mergeSurplusPartitions(groups);
		final Map<Map<String, Term>, IPredicate> result = new LinkedHashMap<>();
		groups.forEach((key, terms) -> result.put(key, limitDisjuncts(terms)));
		return result;
	}

	private Map<String, Term> partitionKeyOf(final Term disjunct) {
		final Map<String, Term> key = new LinkedHashMap<>();
		for (final Term conjunct : SmtUtils.getConjuncts(disjunct)) {
			addLocationEquality(key, conjunct);
		}
		return Map.copyOf(key);
	}

	private void addLocationEquality(final Map<String, Term> key, final Term conjunct) {
		final ApplicationTerm appl = SmtUtils.getFunctionApplication(conjunct, "=");
		if (appl == null) {
			return;
		}
		final Term[] params = appl.getParameters();
		String locationVariableName = null;
		Term constant = null;
		for (final Term param : params) {
			if (param instanceof final TermVariable tv && mLocationVariableNames.contains(tv.getName())) {
				locationVariableName = tv.getName();
			} else if (param instanceof ConstantTerm) {
				constant = param;
			}
		}
		if (locationVariableName != null && constant != null) {
			key.put(locationVariableName, constant);
		}
	}

	private void mergeSurplusPartitions(final Map<Map<String, Term>, List<Term>> groups) {
		final List<Map<String, Term>> keyed = new ArrayList<>();
		for (final Map<String, Term> key : groups.keySet()) {
			if (!key.isEmpty()) {
				keyed.add(key);
			}
		}
		if (keyed.size() <= mMaxPartitions) {
			return;
		}
		keyed.sort(Comparator.comparing(LocationPartitionedDomain::canonicalKey));
		final List<Term> catchAll = groups.computeIfAbsent(CATCH_ALL, k -> new ArrayList<>());
		for (final Map<String, Term> surplus : keyed.subList(mMaxPartitions, keyed.size())) {
			catchAll.addAll(groups.remove(surplus));
		}
	}

	private static String canonicalKey(final Map<String, Term> key) {
		return key.entrySet().stream().sorted(Entry.comparingByKey()).map(e -> e.getKey() + "=" + e.getValue())
				.collect(Collectors.joining(";"));
	}

	private IPredicate limitDisjuncts(final List<Term> terms) {
		if (terms.size() <= mMaxDisjunctsPerPartition) {
			return mTools.orT(terms);
		}
		final List<IPredicate> preds = new ArrayList<>(terms.size());
		terms.forEach(t -> preds.add(mTools.predicate(t)));
		final List<Term> joined = new ArrayList<>(mMaxDisjunctsPerPartition);
		int sourceIdx = 0;
		for (int targetIdx = 0; targetIdx < mMaxDisjunctsPerPartition; targetIdx++) {
			final int remainingTargets = mMaxDisjunctsPerPartition - targetIdx;
			final int groupSize = (int) Math.ceil((preds.size() - sourceIdx) / (double) remainingTargets);
			IPredicate joinedState = preds.get(sourceIdx);
			for (int i = sourceIdx + 1; i < sourceIdx + groupSize; i++) {
				joinedState = mUnderlyingDomain.join(joinedState, preds.get(i));
			}
			joined.add(joinedState.getFormula());
			sourceIdx += groupSize;
		}
		return mTools.orT(joined);
	}
}
