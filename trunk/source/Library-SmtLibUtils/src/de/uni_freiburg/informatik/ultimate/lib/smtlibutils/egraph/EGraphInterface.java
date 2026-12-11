package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.egraph;

import java.util.HashMap;

import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.EqualityStatus;

public interface EGraphInterface {
	/**
	 * Whether a term is implied by the egraph or we do not know if it is implied.
	 **/
	public enum Implication {
		IMPLIED, UNKNOWN
	}

	void addFormula(final Term formula);

	Implication isImplied(final Term term);

	boolean areEquivalent(final Term a, final Term b);

	boolean areDistinct(final Term a, final Term b);

	EqualityStatus checkEqalityStatus(final Term a, final Term b);

	HashMap<Term, Term> getRepresentativeMap();
}
