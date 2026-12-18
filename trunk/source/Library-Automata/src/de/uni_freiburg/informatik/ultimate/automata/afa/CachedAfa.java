/*
 * Copyright (C) 2026 Marcel Ebbinghaus
 * Copyright (C) 2026 University of Freiburg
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

import java.util.Set;

import com.github.javabdd.BDD;

import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.NestedMap2;

public class CachedAfa<L, S> implements IAlternatingFiniteAutomaton<L, S> {
	private final Cache<L, S> mCache;
	private final IAlternatingFiniteAutomaton<L, S> mAfa;

	public CachedAfa(final IAlternatingFiniteAutomaton<L, S> afa) {
		this(afa, new Cache<>());
	}

	public CachedAfa(final IAlternatingFiniteAutomaton<L, S> afa, final Cache<L, S> cache) {
		mAfa = afa;
		mCache = cache;
	}

	public Cache<L, S> getCache() {
		return mCache;
	}

	@Override
	public Set<L> getAlphabet() {
		return mAfa.getAlphabet();
	}

	@Override
	public int size() {
		return mAfa.size();
	}

	@Override
	public Iterable<S> getInitialStates() {
		return mAfa.getInitialStates();
	}

	@Override
	public boolean isInitial(final S state) {
		return mAfa.isInitial(state);
	}

	@Override
	public boolean isFinal(final S state) {
		return mAfa.isFinal(state);
	}

	@Override
	public BDD getSuccessors(final S state, final L letter, final BddFactory<S> bddFactory) {
		final BDD cached = mCache.get(state, letter);
		if (cached != null) {
			return cached;
		}

		final BDD successors = mAfa.getSuccessors(state, letter, bddFactory);
		mCache.put(state, letter, successors);
		return successors;
	}

	@Override
	public Set<L> letters(final S state) {
		return mAfa.letters(state);
	}

	public static class Cache<L, S> {
		private final NestedMap2<S, L, BDD> mCache = new NestedMap2<>();

		public BDD get(final S state, final L letter) {
			final var bdd = mCache.get(state, letter);
			if (bdd != null) {
				return bdd.id();
			}
			return null;
		}

		public void put(final S state, final L letter, final BDD transition) {
			final var oldBdd = mCache.put(state, letter, transition.id());
			if (oldBdd != null) {
				oldBdd.free();
			}
		}

		public void remove(final S state) {
			assert mCache.containsKey(state) : "state not in cache";
			final var cachedBDDs = mCache.remove(state);
			cachedBDDs.values().stream().forEach(BDD::free);
		}

		public void clear() {
			mCache.values().forEach(BDD::free);
			mCache.clear();
		}
	}
}
