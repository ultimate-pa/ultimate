package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.egraph;

import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;

import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.UnionFind;

/**
 * Signature table based on: Peter J. Downey, Ravi Sethi, and Robert Endre
 * Tarjan. 1980. Variations on the Common Subexpression Problem. J. ACM 27, 4
 * (Oct. 1980), 758–771. https://doi.org/10.1145/322217.322228
 */

public class SignatureTable {

	UnionFind<Term> mUnionFind;
	HashMap<Signature, ApplicationTerm> mSignatures;

	private static class Signature {
		private final FunctionSymbol mFunctionSymbol;
		private final ArrayList<Term> mArgRepresentatives;

		public Signature(final FunctionSymbol functionSymbol, final ArrayList<Term> argRepresentatives) {
			mFunctionSymbol = functionSymbol;
			mArgRepresentatives = argRepresentatives;
		}

		@Override
		public int hashCode() {
			// Super class properly implements List#hashCode().
			return mArgRepresentatives.hashCode() * mFunctionSymbol.hashCode();
		}

		@Override
		public boolean equals(final Object o) {
			// Optimizations over super.equals():
			if (o == this) {
				return true;
			}
			if (o instanceof Signature) {
				final Signature other = (Signature) o;
				if (mFunctionSymbol.equals(other.mFunctionSymbol)
						&& mArgRepresentatives.equals(other.mArgRepresentatives)) {
					return true;
				}
			}
			return false;
		}
	}

	public SignatureTable(final UnionFind<Term> unionFind) {
		mUnionFind = unionFind;
		mSignatures = new HashMap<>();
	}

	public void enter(final ApplicationTerm term) {
		final Signature sig = createSignature(term);
		mSignatures.put(sig, term);
	}

	public void delete(final ApplicationTerm term) {
		final Signature sig = createSignature(term);
		mSignatures.remove(sig);
	}

	public Term query(final ApplicationTerm term) {
		final Signature sig = createSignature(term);
		return mSignatures.get(sig);
	}

	public Collection<ApplicationTerm> values() {
		return mSignatures.values();
	}

	private Signature createSignature(final ApplicationTerm term) {

		final Term[] termParameters = term.getParameters();
		final ArrayList<Term> reprs = new ArrayList<>();
		for (final Term param : termParameters) {

			reprs.add(mUnionFind.find(param));
		}

		return new Signature(term.getFunction(), reprs);
	}
}
