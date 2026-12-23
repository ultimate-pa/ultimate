/*
 * Copyright (C) 2026 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE SmtLibUtils Library.
 *
 * The ULTIMATE SmtLibUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SmtLibUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SmtLibUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SmtLibUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SmtLibUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.EqualityStatus;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ThreeValuedEquivalenceRelation;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;

/**
 * A {@link ThreeValuedEquivalenceRelation} over {@link Term}s that is closed under congruence: if the relation
 * contains `(f s_1 ... s_n)` and `(f t_1 ... t_n)` and s_i and t_i are equal for each i, then both terms are in the
 * same equivalence class. This is sound for all function symbols of SMT-LIB because all functions are total.
 * <p>
 * We use composition instead of inheritance because some methods of {@link ThreeValuedEquivalenceRelation} (e.g.,
 * removeElement, transformElements, meet) modify the relation without reporting equalities and would hence invalidate
 * our data structures for the congruence closure.
 * <p>
 * Adding an {@link ApplicationTerm} also adds (recursively) its parameters (optionally only a subset, see
 * {@link #addElement(Term, Predicate)}). We do not descend into quantified
 * formulas, let terms, and annotated terms; they are treated like constants. The congruence closure follows the
 * classical approach with use lists and a signature table: For each representative we store the
 * {@link ApplicationTerm}s that have a parameter in its equivalence class. If two equivalence classes are merged, we
 * recompute the signature (function symbol, representatives of the parameters) of each term in the use list of the
 * outdated representative and merge the equivalence classes of two terms that have the same signature.
 * <p>
 * Literals (Boolean, numeric, bitvector) with different values are disequal: Two equivalence classes that both contain
 * a literal are {@link EqualityStatus#NOT_EQUAL} and merging them makes the relation inconsistent.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class TermCongruenceRelation {

	private final ThreeValuedEquivalenceRelation<Term> mTver;
	/**
	 * Maps each representative to the {@link ApplicationTerm}s that have a parameter in the equivalence class of the
	 * representative.
	 */
	private final Map<Term, List<ApplicationTerm>> mUseLists = new HashMap<>();
	/**
	 * Maps a signature (function symbol, representatives of the parameters) to a term that has this signature. Entries
	 * whose signature contains outdated representatives are never accessed again (a term that is not a representative
	 * never becomes a representative again).
	 */
	private final Map<List<Object>, ApplicationTerm> mSignatureTable = new HashMap<>();
	private final Deque<Term[]> mPendingEqualities = new ArrayDeque<>();
	/**
	 * All elements in the order in which they were added. Parameters of an {@link ApplicationTerm} are added before
	 * the {@link ApplicationTerm}.
	 */
	private final List<Term> mElements = new ArrayList<>();
	/**
	 * Maps each representative of an equivalence class that contains a literal to this literal.
	 */
	private final Map<Term, Term> mLiteralOfClass = new HashMap<>();
	/**
	 * Maps (sort, value) to a literal element with this sort and value. Allows us to put literals that have the same
	 * value but a different syntax into the same equivalence class. Hence two different equivalence classes that both
	 * contain a literal are disequal.
	 */
	private final Map<List<Object>, Term> mLiteralOfValue = new HashMap<>();
	/**
	 * Number of merges of equivalence classes. Allows users to detect that representatives have changed.
	 */
	private int mNumberOfMerges = 0;
	/**
	 * Number of merges that were caused by congruence.
	 */
	private int mNumberOfCongruenceMerges = 0;

	public TermCongruenceRelation() {
		mTver = new ThreeValuedEquivalenceRelation<>();
	}

	/**
	 * @param elementComparator
	 *            The representative of each equivalence class is its minimal element wrt. this comparator.
	 */
	public TermCongruenceRelation(final Comparator<Term> elementComparator) {
		mTver = new ThreeValuedEquivalenceRelation<>(elementComparator);
	}

	/**
	 * Add element and, if it is an {@link ApplicationTerm}, (recursively) its parameters.
	 *
	 * @return true iff the element was not contained in the relation before
	 */
	public boolean addElement(final Term elem) {
		return addElement(elem, x -> true);
	}

	/**
	 * Add element and, if it is an {@link ApplicationTerm}, (recursively) each parameter that satisfies
	 * `addParameter`. A parameter that is not an element is treated like an atom that is only equal to itself. Hence
	 * the relation is still sound but it is closed under congruence only if each parameter that could be merged with
	 * a different term is an element. The caller is responsible for this. E.g., it is sufficient to add each parameter
	 * that has a subterm that occurs in an equality that will be reported.
	 *
	 * @return true iff the element was not contained in the relation before
	 */
	public boolean addElement(final Term elem, final Predicate<Term> addParameter) {
		if (mTver.getRepresentative(elem) != null) {
			return false;
		}
		final ApplicationTerm appTerm = asApplicationTermWithParameters(elem);
		if (appTerm != null) {
			for (final Term param : appTerm.getParameters()) {
				if (addParameter.test(param)) {
					addElement(param, addParameter);
				}
			}
		}
		mTver.addElement(elem);
		mElements.add(elem);
		if (appTerm != null && !mTver.isInconsistent()) {
			for (final Term param : appTerm.getParameters()) {
				// If a parameter is not an element, we use it as key. If it becomes an element later, it is still the
				// representative of its (new) equivalence class.
				mUseLists.computeIfAbsent(getRepresentativeOrSelf(param), x -> new ArrayList<>()).add(appTerm);
			}
			final ApplicationTerm congruent = mSignatureTable.putIfAbsent(computeSignature(appTerm), appTerm);
			if (congruent != null) {
				mNumberOfCongruenceMerges++;
				mPendingEqualities.add(new Term[] { appTerm, congruent });
				processPendingEqualities();
			}
		}
		final Object value = getLiteralValue(elem);
		if (value != null && !mTver.isInconsistent()) {
			// A literal has no parameters, hence it is still in a singleton equivalence class.
			mLiteralOfClass.put(elem, elem);
			final Term sameValue = mLiteralOfValue.putIfAbsent(Arrays.asList(elem.getSort(), value), elem);
			if (sameValue != null) {
				mPendingEqualities.add(new Term[] { elem, sameValue });
				processPendingEqualities();
			}
		}
		return true;
	}

	/**
	 * @return The value of the term if it is a literal (Boolean, numeric, or bitvector), null otherwise.
	 */
	private static Object getLiteralValue(final Term term) {
		if (term == term.getTheory().mTrue) {
			return Boolean.TRUE;
		} else if (term == term.getTheory().mFalse) {
			return Boolean.FALSE;
		} else {
			return SmtUtils.tryToConvertToLiteral(term);
		}
	}

	/**
	 * @return true iff this relation did not already store the equality
	 */
	public boolean reportEquality(final Term elem1, final Term elem2) {
		if (mTver.getEqualityStatus(elem1, elem2) == EqualityStatus.EQUAL) {
			return false;
		}
		mPendingEqualities.add(new Term[] { elem1, elem2 });
		processPendingEqualities();
		return true;
	}

	private void processPendingEqualities() {
		while (!mPendingEqualities.isEmpty()) {
			if (mTver.isInconsistent()) {
				mPendingEqualities.clear();
				return;
			}
			final Term[] pair = mPendingEqualities.poll();
			final Term oldRep1 = mTver.getRepresentative(pair[0]);
			final Term oldRep2 = mTver.getRepresentative(pair[1]);
			if (oldRep1 == oldRep2) {
				continue;
			}
			mTver.reportEquality(pair[0], pair[1]);
			mNumberOfMerges++;
			if (mTver.isInconsistent()) {
				mPendingEqualities.clear();
				return;
			}
			final Term newRep = mTver.getRepresentative(pair[0]);
			final Term outdatedRep = (newRep == oldRep1 ? oldRep2 : oldRep1);
			final Term literal1 = mLiteralOfClass.remove(oldRep1);
			final Term literal2 = mLiteralOfClass.remove(oldRep2);
			if (literal1 != null && literal2 != null) {
				// Literals with the same value are in the same equivalence class, hence the values are different.
				mTver.reportDisequality(literal1, literal2);
				assert mTver.isInconsistent();
				mPendingEqualities.clear();
				return;
			}
			if (literal1 != null || literal2 != null) {
				mLiteralOfClass.put(newRep, literal1 != null ? literal1 : literal2);
			}
			final List<ApplicationTerm> outdatedUses = mUseLists.remove(outdatedRep);
			if (outdatedUses == null) {
				continue;
			}
			mUseLists.computeIfAbsent(newRep, x -> new ArrayList<>()).addAll(outdatedUses);
			for (final ApplicationTerm use : outdatedUses) {
				final ApplicationTerm congruent = mSignatureTable.putIfAbsent(computeSignature(use), use);
				if (congruent != null && mTver.getRepresentative(congruent) != mTver.getRepresentative(use)) {
					mNumberOfCongruenceMerges++;
					mPendingEqualities.add(new Term[] { use, congruent });
				}
			}
		}
	}

	private List<Object> computeSignature(final ApplicationTerm appTerm) {
		final Term[] params = appTerm.getParameters();
		final Object[] signature = new Object[params.length + 1];
		signature[0] = appTerm.getFunction();
		for (int i = 0; i < params.length; i++) {
			signature[i + 1] = getRepresentativeOrSelf(params[i]);
		}
		return Arrays.asList(signature);
	}

	/**
	 * @return representative if term is an element, term itself otherwise
	 */
	public Term getRepresentativeOrSelf(final Term term) {
		final Term rep = mTver.getRepresentative(term);
		return (rep == null ? term : rep);
	}

	/**
	 * Find the representative of an element that is congruent to the application of `fun` to `params`. The application
	 * does not have to be an element of the relation (it does not even have to be constructed).
	 *
	 * @return Representative of an element `(fun t_1 ... t_n)` such that t_i is equal to params[i] for each i, or null
	 *         if the relation does not contain such an element.
	 */
	public Term getRepresentativeOfCongruentElement(final FunctionSymbol fun, final Term[] params) {
		final Object[] signature = new Object[params.length + 1];
		signature[0] = fun;
		for (int i = 0; i < params.length; i++) {
			signature[i + 1] = getRepresentativeOrSelf(params[i]);
		}
		final ApplicationTerm congruent = mSignatureTable.get(Arrays.asList(signature));
		if (congruent == null) {
			return null;
		}
		return mTver.getRepresentative(congruent);
	}

	private static ApplicationTerm asApplicationTermWithParameters(final Term term) {
		if (term instanceof ApplicationTerm && ((ApplicationTerm) term).getParameters().length > 0) {
			return (ApplicationTerm) term;
		}
		return null;
	}

	/**
	 * @return true iff this relation did not already store the disequality
	 */
	public boolean reportDisequality(final Term elem1, final Term elem2) {
		return mTver.reportDisequality(elem1, elem2);
	}

	/**
	 * @return {@link EqualityStatus#NOT_EQUAL} also if both equivalence classes contain a literal (with different
	 *         values)
	 */
	public EqualityStatus getEqualityStatus(final Term elem1, final Term elem2) {
		final EqualityStatus result = mTver.getEqualityStatus(elem1, elem2);
		if (result == EqualityStatus.UNKNOWN && mLiteralOfClass.containsKey(mTver.getRepresentative(elem1))
				&& mLiteralOfClass.containsKey(mTver.getRepresentative(elem2))) {
			return EqualityStatus.NOT_EQUAL;
		}
		return result;
	}

	/**
	 * @return The literal in the equivalence class of elem, or null if the class does not contain a literal.
	 */
	public Term getLiteral(final Term elem) {
		return mLiteralOfClass.get(mTver.getRepresentative(elem));
	}

	/**
	 * @return representative or null if the element has not been added
	 */
	public Term getRepresentative(final Term elem) {
		return mTver.getRepresentative(elem);
	}

	public boolean isRepresentative(final Term elem) {
		return mTver.isRepresentative(elem);
	}

	public boolean isInconsistent() {
		return mTver.isInconsistent();
	}

	public Set<Term> getEquivalenceClass(final Term elem) {
		return mTver.getEquivalenceClass(elem);
	}

	public HashRelation<Term, Term> getDisequalities() {
		return mTver.getDisequalities();
	}

	/**
	 * @return all elements in the order in which they were added, parameters of an {@link ApplicationTerm} come before
	 *         the {@link ApplicationTerm}
	 */
	public List<Term> getAllElements() {
		return Collections.unmodifiableList(mElements);
	}

	public int getNumberOfMerges() {
		return mNumberOfMerges;
	}

	public int getNumberOfCongruenceMerges() {
		return mNumberOfCongruenceMerges;
	}

	@Override
	public String toString() {
		return mTver.toString();
	}
}
