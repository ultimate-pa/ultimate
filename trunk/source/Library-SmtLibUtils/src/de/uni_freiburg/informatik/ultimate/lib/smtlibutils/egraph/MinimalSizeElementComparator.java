package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.egraph;

import java.util.Comparator;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.CommuhashUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.smtinterpol.util.DAGSize;

/**
 * Comparator which orders {@link Term}s by increasing size. If two Terms of
 * size one are ordered using the order literal < constant symbol < variable.
 * Otherwise, in all other cases we order the Terms using
 * {@link CommuhashUtils#HASH_BASED_COMPERATOR}
 **/
class MinimalSizeElementComparator implements Comparator<Term> {
	private final DAGSize mDagSize;

	public MinimalSizeElementComparator() {
		mDagSize = new DAGSize();
	}

	/**
	 * Helper method that ranks {@link Term}s of size one, using the order literal <
	 * constant symbol < variable.
	 **/
	private static int rankTermOfSizeOne(final Term term) {
		if (SmtUtils.isFalseLiteral(term) || SmtUtils.isTrueLiteral(term)) {
			return 0;
		} else if (term instanceof ConstantTerm) {
			return 1;
		} else if (SmtUtils.isConstant(term)) {
			return 2;
		} else if (term instanceof TermVariable) {
			return 3;
		} else {
			throw new AssertionError("Unexpected term of size one");
		}
	}

	/**
	 * Helper method that compares two {@link Term}s of size one using the order
	 * literal < constant symbol < variable, breaking ties lexicographically.
	 **/
	private static int compareTermsOfSizeOne(final Term term1, final Term term2) {
		if (rankTermOfSizeOne(term1) < rankTermOfSizeOne(term2)) {
			return -1;
		} else if (rankTermOfSizeOne(term1) > rankTermOfSizeOne(term2)) {
			return 1;
		} else {
			return term1.toString().compareTo(term2.toString());
		}
	}

	@Override
	public int compare(final Term term1, final Term term2) {
		if (term1.equals(term2)) {
			return 0;
		}
		final long term1Size = mDagSize.treesize(term1);
		mDagSize.reset();
		final long term2Size = mDagSize.treesize(term2);
		mDagSize.reset();
		if (term1Size < term2Size) {
			return -1;
		} else if (term1Size > term2Size) {
			return 1;
		} else { // tiebreaking
			if (term1Size == 1) {
				return compareTermsOfSizeOne(term1, term2);
			} else {
				return CommuhashUtils.HASH_BASED_COMPERATOR.compare(term1, term2);
			}
		}
	}

}