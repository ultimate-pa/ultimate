/*
 * Copyright (C) 2019 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2019 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.arrays;

import java.util.Collections;
import java.util.List;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.IteRemover;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.Substitution;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public class MultiDimensionalSelectOverStoreEliminationUtils {

	/**
	 * A term together with the number of case splits that were introduced for its construction.
	 *
	 * @param term
	 *            the term
	 * @param numberOfCaseSplits
	 *            the number of ite conditions (of the select-over-store's replacement) that are neither true nor false
	 */
	public record SelectOverStoreReplacement(Term term, int numberOfCaseSplits) {
	}

	/**
	 * Replace the select-over-store mdsos in term by an equivalent ite term and remove the ite term afterwards.
	 *
	 * @return the resulting term together with the number of case splits, i.e., the number of ite conditions that are
	 *         neither true nor false
	 */
	public static SelectOverStoreReplacement replace(final ManagedScript mgdScript,
			final ArrayIndexEqualityManager aiem, final Term term, final MultiDimensionalSelectOverNestedStore mdsos) {
		final SelectOverStoreReplacement ite =
				transformMultiDimensionalSelectOverNestedStoreToIte(mdsos, mgdScript, aiem);
		final Map<Term, Term> substitutionMapping =
				Collections.singletonMap(mdsos.toTerm(mgdScript.getScript()), ite.term());
		final Term resultWithIte = Substitution.apply(mgdScript, substitutionMapping, term);
		final Term result = IteRemover.apply(mgdScript, resultWithIte);
		return new SelectOverStoreReplacement(result, ite.numberOfCaseSplits());
	}

	/**
	 * Construct an ite term that is equivalent to the select-over-store. The conditions of the ite term are the
	 * equalities of the select index and the store indices, outermost store first.
	 *
	 * @return the ite term together with the number of case splits, i.e., the number of ite conditions that are neither
	 *         true nor false (in the simplified ite term)
	 */
	public static SelectOverStoreReplacement transformMultiDimensionalSelectOverNestedStoreToIte(
			final MultiDimensionalSelectOverNestedStore mdsos, final ManagedScript mgdScript,
			final ArrayIndexEqualityManager aiem) {
		final ArrayIndex selectIndex = mdsos.getSelectIndex();
		final List<ArrayIndex> storeIndices = mdsos.getNestedStore().getIndices();
		Term ite = mdsos.constructNotEqualsReplacement(mgdScript.getScript());
		int numberOfCaseSplits = 0;
		for (int i = 0; i < storeIndices.size(); i++) {
			final ArrayIndex indexOfCurrentStore = mdsos.getNestedStore().getIndices().get(i);
			final Term eq = aiem.constructIndexEquality(selectIndex, indexOfCurrentStore);
			final Term valueOfCurrentStore = mdsos.getNestedStore().getValues().get(i);
			final Term newIte = SmtUtils.ite(mgdScript.getScript(), eq, valueOfCurrentStore, ite);
			if (SmtUtils.isTrueLiteral(eq)) {
				// the conditions of the inner stores are not reachable
				numberOfCaseSplits = 0;
			} else if (!SmtUtils.isFalseLiteral(eq) && newIte != ite) {
				// SmtUtils.ite returns the else part if the then part and the else part coincide
				numberOfCaseSplits++;
			}
			ite = newIte;
		}
		return new SelectOverStoreReplacement(ite, numberOfCaseSplits);
	}

}
