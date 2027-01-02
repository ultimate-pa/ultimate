/*
 * Copyright (C) 2026 Dominik Klumpp (klumpp@lix.polytechnique.fr)
 * Copyright (C) 2026 Ecole Polytechnique
 *
 * This file is part of the ULTIMATE Automata Library.
 *
 * The ULTIMATE Automata Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Automata Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Automata Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Automata Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Automata Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.automata.afa;

import java.util.Arrays;
import java.util.List;
import java.util.Set;
import java.util.Spliterator;
import java.util.Spliterators;
import java.util.function.Function;
import java.util.stream.Collector;
import java.util.stream.Stream;
import java.util.stream.StreamSupport;

import com.github.javabdd.BDD;
import com.github.javabdd.BDDFactory;
import com.github.javabdd.BDDVarSet;
import com.github.javabdd.JFactory;

/**
 * Used for construction of BDDs representing boolean formulas over a given type of variables.
 *
 * @param <V>
 *            the type of variables
 */
public class BddFactory<V> {
	// TODO Replace this test by a more efficient method to ensure minimality.
	private static final boolean NAIVE_MINIMALITY_TEST = true;

	private final BDDFactory mManager;
	private final IBddSignature<V> mSignature;

	public BddFactory(final BDDFactory manager, final IBddSignature<V> signature) {
		mManager = manager;
		mSignature = signature;
	}

	public static <V> BddFactory<V> create() {
		final var manager = JFactory.init(1000, 50); // TODO are these values good?
		return new BddFactory<>(manager, new SimpleBddSignature<>(manager));
	}

	public IBddSignature<V> getSignature() {
		return mSignature;
	}

	public BDDFactory getManager() {
		return mManager;
	}

	public BDD variable(final V variable) {
		return mManager.ithVar(mSignature.getVariableIndex(variable));
	}

	public BDD getTrue() {
		return mManager.one();
	}

	public BDD getFalse() {
		return mManager.zero();
	}

	public Collector<BDD, ?, BDD> toConjunction() {
		return Collector.of(mManager::one, BDD::andWith, BDD::andWith);
	}

	public Collector<BDD, ?, BDD> toDisjunction() {
		return Collector.of(mManager::zero, BDD::orWith, BDD::orWith);
	}

	// TODO in general, must return a stream of cubes (literals may be negated)
	// TODO this method does not try to compute prime implicants, but is specific to our use case -- move or fix it
	// FIXME this method does not correctly implement the computation of minimal assignments / cubes!!!!
	public Stream<Set<V>> primeImplicants(final BDD bdd) {
		final int[] relevantVariables = bdd.support().toArray();
		final var assignmentStream =
				streamAssignments(bdd).map(assignment -> convertAssignment(assignment, relevantVariables));

		if (!NAIVE_MINIMALITY_TEST) {
			return assignmentStream;
		}

		final var allAssignments = assignmentStream.toList();
		return allAssignments.stream().filter(assignment -> isAssignmentMinimal(allAssignments, assignment));
	}

	private static Stream<byte[]> streamAssignments(final BDD bdd) {
		return StreamSupport.stream(Spliterators.spliteratorUnknownSize(bdd.allsat(), Spliterator.ORDERED), false);
	}

	private Set<V> convertAssignment(final byte[] assignment, final int[] relevantVariables) {
		return (Set<V>) Set
				.of(Arrays.stream(relevantVariables).filter(variable -> evaluateAssignment(assignment, variable))
						.mapToObj(mSignature::getVariableName).toArray());
	}

	private static boolean evaluateAssignment(final byte[] assignment, final int variable) {
		final byte value = assignment[variable];
		return switch (value) {
		case -1 -> false;

		// FIXME This is a workaround and leads to non-minimal assignments. Implement the method properly!
		case 0 -> false; // throw new IllegalStateException("positive formula assumption violated");

		case 1 -> true;
		default -> throw new IllegalStateException("unexpected value in assignment");
		};
	}

	private boolean isAssignmentMinimal(final List<Set<V>> allAssignments, final Set<V> assignment) {
		return allAssignments.stream()
				.noneMatch(subset -> assignment.containsAll(subset) && assignment.size() > subset.size());
	}

	public <W> BddFactory<W> withRenaming(final Function<W, V> renamer) {
		return new BddFactory<>(mManager, new RenamingBddSignature<>(mSignature, renamer));
	}

	public BDDVarSet emptySet() {
		return mManager.emptySet();
	}

	public static boolean isPositive(final BDD bdd) {
		if (bdd.isOne() || bdd.isZero()) {
			return true;
		}

		final var low = bdd.low();
		final var high = bdd.high();
		try {
			return entails(low, high) && isPositive(low) && isPositive(high);
		} finally {
			low.free();
			high.free();
		}
	}

	public static boolean entails(final BDD assumption, final BDD consequence) {
		final var impBDD = assumption.imp(consequence);
		try {
			return impBDD.isOne();
		} finally {
			impBDD.free();
		}
	}
}
