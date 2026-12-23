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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.smtinterpol.util.DAGSize;
import de.uni_freiburg.informatik.ultimate.util.datastructures.EqualityStatus;

/**
 * Equality propagation based on a {@link TermCongruenceRelation}. We collect the equalities and disequalities that are
 * conjuncts of a context, partition the terms that occur in these equalities (and their subterms) into equivalence
 * classes that are closed under congruence, and replace in a given term each subterm by the simplest term of its
 * equivalence class. E.g., the context `(and (= x y) (= (select a x) 5))` allows us to replace `(select a y)` by `5`.
 * <p>
 * Additionally, we close the equivalence classes under simplification: If replacing the parameters of an element by
 * their representatives allows {@link SmtUtils#unfTerm} to simplify the element, we add the simplified term to the
 * equivalence class. E.g., the context `(and (= x 5) (= y (+ x 1)))` allows us to replace `y` by `6`.
 * <p>
 * By default, we do not use equalities between Boolean terms (see {@link #construct} for using Boolean facts) and we
 * do not replace subterms of quantified formulas (we would have to take care of bound variables).
 * <p>
 * Besides the propagation, {@link #checkLeaf} checks without an SMT solver whether the context implies a leaf of a
 * formula or its negation (a solver-free alternative to the leaf check of SimplifyDDA).
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public final class TverEqualityPropagation {

	private final Script mScript;
	private final Comparator<Term> mComparator;
	private final TermCongruenceRelation mRelation;
	/**
	 * Maps a term to the representative of its equivalence class (if the term is congruent to an element of the
	 * relation) or to itself (otherwise).
	 */
	private final Map<Term, Term> mClassRepresentativeCache = new HashMap<>();
	private final Map<Term, Term> mCanonicalCache = new HashMap<>();
	private int mNumberOfEqualities = 0;

	private TverEqualityPropagation(final Script script, final Term context, final boolean useBooleanFacts) {
		mScript = script;
		mComparator = new SimplerTermFirst();
		mRelation = new TermCongruenceRelation(mComparator);
		final List<Term[]> equalities = new ArrayList<>();
		final List<Term[]> disequalities = new ArrayList<>();
		for (final Term conjunct : SmtUtils.getConjuncts(context)) {
			collectFact(script, conjunct, useBooleanFacts, equalities, disequalities);
		}
		if (equalities.isEmpty() && disequalities.isEmpty()) {
			return;
		}
		// We add a subterm of an equality or disequality only if it contains a side of an equality ("seed"). Other
		// subterms can only be congruent to syntactically equal terms, the relation treats them like atoms.
		final Set<Term> seeds = new HashSet<>();
		for (final Term[] equality : equalities) {
			seeds.addAll(Arrays.asList(equality));
		}
		final Map<Term, Boolean> containsSeedCache = new HashMap<>();
		final Predicate<Term> containsSeed = x -> containsSeed(x, seeds, containsSeedCache);
		for (final Term[] equality : equalities) {
			for (final Term side : equality) {
				mRelation.addElement(side, containsSeed);
			}
		}
		for (final Term[] disequality : disequalities) {
			for (final Term side : disequality) {
				mRelation.addElement(side, containsSeed);
			}
		}
		if (mRelation.isInconsistent()) {
			return;
		}
		for (final Term[] equality : equalities) {
			for (int i = 1; i < equality.length; i++) {
				mRelation.reportEquality(equality[0], equality[i]);
				mNumberOfEqualities++;
				if (mRelation.isInconsistent()) {
					return;
				}
			}
		}
		for (final Term[] disequality : disequalities) {
			mRelation.reportDisequality(disequality[0], disequality[1]);
			if (mRelation.isInconsistent()) {
				return;
			}
		}
		if (mNumberOfEqualities > 0) {
			closeUnderSimplification();
		}
	}

	private static boolean containsSeed(final Term term, final Set<Term> seeds, final Map<Term, Boolean> cache) {
		if (seeds.contains(term)) {
			return true;
		}
		if (!(term instanceof ApplicationTerm) || ((ApplicationTerm) term).getParameters().length == 0) {
			return false;
		}
		final Boolean cached = cache.get(term);
		if (cached != null) {
			return cached;
		}
		boolean result = false;
		for (final Term param : ((ApplicationTerm) term).getParameters()) {
			if (containsSeed(param, seeds, cache)) {
				result = true;
				break;
			}
		}
		cache.put(term, result);
		return result;
	}

	/**
	 * @param context
	 *            Term that we check for equalities. This term is not added to the result. E.g., in the
	 *            {@link PolyPacSimplificationTermWalker} this is the critical constraint.
	 * @param term
	 *            Term in which we replace each subterm by the simplest term of its equivalence class.
	 * @return The input term if the context does not contain equalities or is inconsistent.
	 */
	public static Term apply(final ManagedScript mgdScript, final Term context, final Term term) {
		return construct(mgdScript, context, false).propagate(term);
	}

	/**
	 * @param context
	 *            Term whose conjuncts we use as facts. We use equalities and disequalities between non-Boolean terms.
	 * @param useBooleanFacts
	 *            If true, we additionally use equalities and disequalities between Boolean terms and the remaining
	 *            conjuncts: a conjunct φ is the fact `φ = true` and a conjunct `(not φ)` is the fact `φ = false`.
	 */
	public static TverEqualityPropagation construct(final ManagedScript mgdScript, final Term context,
			final boolean useBooleanFacts) {
		return new TverEqualityPropagation(mgdScript.getScript(), context, useBooleanFacts);
	}

	public boolean isInconsistent() {
		return mRelation.isInconsistent();
	}

	/**
	 * @return Term in which each subterm is replaced by the simplest term of its equivalence class. The input term if
	 *         the context does not contain equalities or is inconsistent.
	 */
	public Term propagate(final Term term) {
		if (mNumberOfEqualities == 0 || mRelation.isInconsistent()) {
			// If the context is inconsistent, every result would be correct. We keep the input.
			return term;
		}
		return canonicalize(term);
	}

	/**
	 * Check if the context implies a leaf of a formula (i.e., a literal) or its negation.
	 *
	 * @return `true` if the context implies the leaf, `false` if the context implies the negation of the leaf, null
	 *         if we cannot show either or if the context is inconsistent.
	 */
	public Term checkLeaf(final Term leaf) {
		if (mRelation.isInconsistent()) {
			return null;
		}
		if (SmtUtils.isFunctionApplication(leaf, "not")) {
			final Term result = checkAtom(((ApplicationTerm) leaf).getParameters()[0]);
			if (result == null) {
				return null;
			}
			return (result == mScript.getTheory().mTrue ? mScript.getTheory().mFalse : mScript.getTheory().mTrue);
		}
		return checkAtom(leaf);
	}

	private Term checkAtom(final Term atom) {
		final Term canonical = (mNumberOfEqualities == 0 ? atom : canonicalize(atom));
		if (canonical == mScript.getTheory().mTrue || canonical == mScript.getTheory().mFalse) {
			return canonical;
		}
		if (SmtUtils.isFunctionApplication(canonical, "=") && ((ApplicationTerm) canonical).getParameters().length == 2) {
			final EqualityStatus status = getEqualityStatusOfSides((ApplicationTerm) canonical);
			if (status == EqualityStatus.EQUAL) {
				return mScript.getTheory().mTrue;
			} else if (status == EqualityStatus.NOT_EQUAL) {
				return mScript.getTheory().mFalse;
			}
		}
		if (canonical != atom && SmtUtils.isFunctionApplication(atom, "=")
				&& ((ApplicationTerm) atom).getParameters().length == 2) {
			// The canonicalization may have replaced a side by a term that is not in the relation.
			final EqualityStatus status = getEqualityStatusOfSides((ApplicationTerm) atom);
			if (status == EqualityStatus.EQUAL) {
				return mScript.getTheory().mTrue;
			} else if (status == EqualityStatus.NOT_EQUAL) {
				return mScript.getTheory().mFalse;
			}
		}
		return null;
	}

	private EqualityStatus getEqualityStatusOfSides(final ApplicationTerm equality) {
		final Term lhs = getClassRepresentative(equality.getParameters()[0]);
		final Term rhs = getClassRepresentative(equality.getParameters()[1]);
		if (lhs == rhs) {
			return EqualityStatus.EQUAL;
		}
		if (mRelation.getRepresentative(lhs) == null || mRelation.getRepresentative(rhs) == null) {
			return EqualityStatus.UNKNOWN;
		}
		return mRelation.getEqualityStatus(lhs, rhs);
	}

	private static void collectFact(final Script script, final Term conjunct, final boolean useBooleanFacts,
			final List<Term[]> equalities, final List<Term[]> disequalities) {
		if (SmtUtils.isFunctionApplication(conjunct, "=")) {
			final Term[] params = ((ApplicationTerm) conjunct).getParameters();
			if (useBooleanFacts || !SmtSortUtils.isBoolSort(params[0].getSort())) {
				equalities.add(params);
			}
		} else if (SmtUtils.isFunctionApplication(conjunct, "not")) {
			final Term arg = ((ApplicationTerm) conjunct).getParameters()[0];
			if (SmtUtils.isFunctionApplication(arg, "=")
					&& (useBooleanFacts || !SmtSortUtils.isBoolSort(((ApplicationTerm) arg).getParameters()[0].getSort()))) {
				final Term[] params = ((ApplicationTerm) arg).getParameters();
				if (params.length == 2) {
					disequalities.add(params);
				}
			} else if (useBooleanFacts) {
				equalities.add(new Term[] { arg, script.getTheory().mFalse });
			}
		} else if (useBooleanFacts && conjunct != script.getTheory().mTrue) {
			equalities.add(new Term[] { conjunct, script.getTheory().mTrue });
			// The negation of an inequality is again an inequality (e.g., the negation of `(<= z s)` is `(< s z)`),
			// hence the fact `(not φ) = false` is not implicitly known.
			final Term negated = SmtUtils.not(script, conjunct);
			if (!SmtUtils.isFunctionApplication(negated, "not")) {
				equalities.add(new Term[] { negated, script.getTheory().mFalse });
			}
		}
	}

	/**
	 * For each element whose parameters are not representatives, we replace the parameters by their representatives
	 * and simplify. If the result is not merely congruent to the element (which the relation already knows), we add
	 * the result to the equivalence class of the element. We process elements in the order in which they were added
	 * (parameters before the terms that contain them), hence a single pass usually suffices. We repeat the pass only if
	 * two equivalence classes of elements that existed before were merged. Hence the loop terminates.
	 */
	private void closeUnderSimplification() {
		boolean merged = true;
		while (merged) {
			merged = false;
			final List<Term> elements = mRelation.getAllElements();
			final int numberOfElements = elements.size();
			for (int i = 0; i < numberOfElements; i++) {
				final Term elem = elements.get(i);
				final Term simplified = simplifyWithRepresentativesAsParameters(elem);
				if (simplified == null) {
					continue;
				}
				// We do not add parameters of `simplified` that are not elements yet (e.g., new terms constructed by
				// the simplification). This is sound but we may miss congruences.
				final boolean isNew = mRelation.addElement(simplified, x -> false);
				if (mRelation.getEqualityStatus(elem, simplified) == EqualityStatus.EQUAL) {
					continue;
				}
				mRelation.reportEquality(elem, simplified);
				if (mRelation.isInconsistent()) {
					return;
				}
				if (!isNew) {
					merged = true;
				}
			}
		}
	}

	/**
	 * @return The result of {@link SmtUtils#unfTerm} applied to the function symbol of elem and the representatives
	 *         of elem's parameters, or null if this result does not provide new information (it is elem, it is
	 *         already in the equivalence class of elem, or it is merely congruent to elem).
	 */
	private Term simplifyWithRepresentativesAsParameters(final Term elem) {
		if (!(elem instanceof ApplicationTerm)) {
			return null;
		}
		final ApplicationTerm appTerm = (ApplicationTerm) elem;
		final Term[] params = appTerm.getParameters();
		Term[] newParams = null;
		for (int i = 0; i < params.length; i++) {
			final Term rep = mRelation.getRepresentativeOrSelf(params[i]);
			if (rep != params[i]) {
				if (newParams == null) {
					newParams = params.clone();
				}
				newParams[i] = rep;
			}
		}
		if (newParams == null) {
			return null;
		}
		final Term simplified = SmtUtils.unfTerm(mScript, appTerm.getFunction(), newParams);
		final Term elemRep = mRelation.getRepresentative(elem);
		if (mRelation.getRepresentative(simplified) == elemRep) {
			return null;
		}
		if (simplified instanceof ApplicationTerm) {
			final ApplicationTerm simplifiedAppTerm = (ApplicationTerm) simplified;
			if (simplifiedAppTerm.getParameters().length > 0 && mRelation.getRepresentativeOfCongruentElement(
					simplifiedAppTerm.getFunction(), simplifiedAppTerm.getParameters()) == elemRep) {
				return null;
			}
		}
		return simplified;
	}

	/**
	 * @return The representative of the equivalence class of a term that is congruent to the given term, or the given
	 *         term itself if the relation does not contain a congruent term.
	 */
	private Term getClassRepresentative(final Term term) {
		final Term rep = mRelation.getRepresentative(term);
		if (rep != null) {
			return rep;
		}
		if (!(term instanceof ApplicationTerm)) {
			return term;
		}
		final Term cached = mClassRepresentativeCache.get(term);
		if (cached != null) {
			return cached;
		}
		final ApplicationTerm appTerm = (ApplicationTerm) term;
		final Term[] params = appTerm.getParameters();
		Term result = term;
		if (params.length > 0) {
			final Term[] paramReps = new Term[params.length];
			boolean someParamIsInRelation = false;
			for (int i = 0; i < params.length; i++) {
				paramReps[i] = getClassRepresentative(params[i]);
				if (paramReps[i] != params[i] || mRelation.getRepresentative(params[i]) != null) {
					someParamIsInRelation = true;
				}
			}
			// If no parameter is in the relation, a congruent element would be syntactically equal to the term, but
			// the term is not an element.
			if (someParamIsInRelation) {
				final Term congruentRep =
						mRelation.getRepresentativeOfCongruentElement(appTerm.getFunction(), paramReps);
				if (congruentRep != null) {
					result = congruentRep;
				}
			}
		}
		// The cache is valid only as long as the relation is not modified. We use it only in the canonicalization.
		mClassRepresentativeCache.put(term, result);
		return result;
	}

	/**
	 * @return Term in which each subterm is replaced by the simplest term of its equivalence class. If the term is
	 *         congruent to an element, we continue with the representative of its class. In order to guarantee
	 *         termination, a term whose canonicalization is in progress is mapped to itself. Hence a cycle (we are not
	 *         aware of an example) leads to a result that is not fully simplified but still equivalent.
	 */
	private Term canonicalize(final Term term) {
		final Term cached = mCanonicalCache.get(term);
		if (cached != null) {
			return cached;
		}
		mCanonicalCache.put(term, term);
		final Term classRep = getClassRepresentative(term);
		final Term result;
		if (classRep != term) {
			result = canonicalize(classRep);
		} else {
			final Term withCanonicalArguments = canonicalizeArguments(term);
			if (withCanonicalArguments == term) {
				result = term;
			} else {
				// E.g., `(+ x 1)` becomes `6` if `x` was replaced by `5`.
				final Term rep = mRelation.getRepresentative(withCanonicalArguments);
				result = (rep != null && mComparator.compare(rep, withCanonicalArguments) < 0 ? rep
						: withCanonicalArguments);
			}
		}
		mCanonicalCache.put(term, result);
		return result;
	}

	/**
	 * @return Term in which each argument is replaced by its canonical form (but not the term itself). We do not
	 *         descend into quantified formulas, let terms, and annotated terms.
	 */
	private Term canonicalizeArguments(final Term term) {
		if (!(term instanceof ApplicationTerm)) {
			return term;
		}
		final ApplicationTerm appTerm = (ApplicationTerm) term;
		final Term[] params = appTerm.getParameters();
		if (params.length == 0) {
			return term;
		}
		Term[] newParams = null;
		for (int i = 0; i < params.length; i++) {
			final Term canonical = canonicalize(params[i]);
			if (canonical != params[i]) {
				if (newParams == null) {
					newParams = params.clone();
				}
				newParams[i] = canonical;
			}
		}
		if (newParams == null) {
			return term;
		}
		return SmtUtils.unfTerm(mScript, appTerm.getFunction(), newParams);
	}

	/**
	 * Orders terms by tree size. Terms of size one are ordered literal < constant symbol < variable. Remaining ties are
	 * broken by {@link CommuhashUtils#HASH_BASED_COMPERATOR}. The order is total and if s is a proper subterm of t then
	 * s is smaller than t. Hence a representative never contains another element of its equivalence class.
	 */
	private static final class SimplerTermFirst implements Comparator<Term> {
		private final Map<Term, Long> mTreeSizes = new HashMap<>();

		/**
		 * Tree size, memoized for all subterms. For {@link ApplicationTerm}s we compute the size directly because
		 * {@link DAGSize#treesize} would first unlet the term.
		 */
		private long treeSize(final Term term) {
			final Long cached = mTreeSizes.get(term);
			if (cached != null) {
				return cached;
			}
			final long result;
			if (term instanceof ApplicationTerm) {
				long sum = 1;
				for (final Term param : ((ApplicationTerm) term).getParameters()) {
					sum += treeSize(param);
				}
				result = sum;
			} else if (term instanceof ConstantTerm || term instanceof TermVariable) {
				result = 1;
			} else {
				result = new DAGSize().treesize(term);
			}
			mTreeSizes.put(term, result);
			return result;
		}

		private static int rankOfTermOfSizeOne(final Term term) {
			// Compare with the literals of the theory, SmtUtils.isTrueLiteral would construct strings.
			if (term instanceof ConstantTerm || term == term.getTheory().mTrue || term == term.getTheory().mFalse) {
				return 0;
			} else if (term instanceof TermVariable) {
				return 2;
			} else {
				// constant symbol
				return 1;
			}
		}

		@Override
		public int compare(final Term term1, final Term term2) {
			if (term1 == term2) {
				return 0;
			}
			final int sizeComparison = Long.compare(treeSize(term1), treeSize(term2));
			if (sizeComparison != 0) {
				return sizeComparison;
			}
			if (treeSize(term1) == 1) {
				final int rankComparison = Integer.compare(rankOfTermOfSizeOne(term1), rankOfTermOfSizeOne(term2));
				if (rankComparison != 0) {
					return rankComparison;
				}
			}
			return CommuhashUtils.HASH_BASED_COMPERATOR.compare(term1, term2);
		}
	}
}
