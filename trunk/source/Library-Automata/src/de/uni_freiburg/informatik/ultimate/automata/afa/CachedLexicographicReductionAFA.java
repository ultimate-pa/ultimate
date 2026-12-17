package de.uni_freiburg.informatik.ultimate.automata.afa;

import java.util.Map;
import java.util.Set;

import com.github.javabdd.BDD;

import de.uni_freiburg.informatik.ultimate.automata.afa.LexicographicReductionAFA.ReductionState;

public class CachedLexicographicReductionAFA<L, S1, S2>
		implements IAlternatingFiniteAutomaton<L, ReductionState<L, S1, S2>> {

	private final Map<SuccessorKey<L, ReductionState<L, S1, S2>>, BDD> mCache;
	private final LexicographicReductionAFA<L, S1, S2> mAfa;

	public CachedLexicographicReductionAFA(final Map<SuccessorKey<L, ReductionState<L, S1, S2>>, BDD> cache,
			final LexicographicReductionAFA<L, S1, S2> afa) {
		mCache = cache;
		mAfa = afa;
	}

	public Map<SuccessorKey<L, ReductionState<L, S1, S2>>, BDD> getCache() {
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
	public Iterable<ReductionState<L, S1, S2>> getInitialStates() {
		return mAfa.getInitialStates();
	}

	@Override
	public boolean isInitial(final ReductionState<L, S1, S2> state) {
		return mAfa.isInitial(state);
	}

	@Override
	public boolean isFinal(final ReductionState<L, S1, S2> state) {
		return mAfa.isFinal(state);
	}

	@Override
	public BDD getSuccessors(final ReductionState<L, S1, S2> state, final L letter,
			final BddFactory<ReductionState<L, S1, S2>> bddFactory) {

		final var key = new SuccessorKey<>(state, letter);
		final BDD cached = mCache.get(key);
		if (cached != null) {
			return cached.id();
		}

		final BDD successors = mAfa.getSuccessors(state, letter, bddFactory);
		mCache.put(key, successors.id());
		return successors;
	}

	@Override
	public Set<L> letters(final ReductionState<L, S1, S2> state) {
		return mAfa.letters(state);
	}

	public record SuccessorKey<L, S>(S state, L letter) {
	}

}
