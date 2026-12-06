package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.egraph;

import de.uni_freiburg.informatik.ultimate.logic.Term;

public interface EGraphInterface {
	/**
	 * Whether a term is implied by the egraph or we do not know if it is implied.
	 **/
	public enum Implication {
		IMPLIED, UNKNOWN
	}

	void addFormula(final Term formula);

	Implication isImplied(final Term term);
}
