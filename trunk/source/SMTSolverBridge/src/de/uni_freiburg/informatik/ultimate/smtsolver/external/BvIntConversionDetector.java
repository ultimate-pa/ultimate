/*
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 * Copyright (C) 2026 LMU Munich
 *
 * This file is part of the ULTIMATE SMTSolverBridge.
 *
 * The ULTIMATE SMTSolverBridge is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SMTSolverBridge is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SMTSolverBridge. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SMTSolverBridge, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SMTSolverBridge grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.smtsolver.external;

import java.util.ArrayDeque;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.logic.AnnotatedTerm;
import de.uni_freiburg.informatik.ultimate.logic.Annotation;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.FormulaLet;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.LambdaTerm;
import de.uni_freiburg.informatik.ultimate.logic.LetTerm;
import de.uni_freiburg.informatik.ultimate.logic.MatchTerm;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Finds out whether terms contain a conversion between bit-vectors and integers, {@code bv2nat} or {@code nat2bv}, so
 * that the solver can be asked for its name before the first command with a conversion is streamed into it.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public final class BvIntConversionDetector {

	private BvIntConversionDetector() {
		// do not instantiate
	}

	/**
	 * @return whether {@code term} is an application of Ultimate's {@code bv2nat} or {@code nat2bv}
	 */
	public static boolean isConversion(final Term term) {
		if (!(term instanceof ApplicationTerm)) {
			return false;
		}
		final FunctionSymbol fun = ((ApplicationTerm) term).getFunction();
		return fun.isIntern() && (fun.getName().equals(BvIntConversionDialect.BV2NAT)
				|| fun.getName().equals(BvIntConversionDialect.NAT2BV));
	}

	/**
	 * Walks the terms as a DAG: linear in the number of their distinct subterms, and not recursive.
	 *
	 * @return whether one of {@code terms} contains a conversion between bit-vectors and integers
	 */
	public static boolean contains(final Term... terms) {
		final Set<Term> seen = Collections.newSetFromMap(new IdentityHashMap<>());
		final ArrayDeque<Object> todo = new ArrayDeque<>();
		for (final Term term : terms) {
			todo.add(term);
		}
		while (!todo.isEmpty()) {
			final Object next = todo.removeLast();
			if (next instanceof Object[]) {
				for (final Object elem : (Object[]) next) {
					todo.add(elem);
				}
				continue;
			}
			if (!(next instanceof Term) || !seen.add((Term) next)) {
				continue;
			}
			final Term term = (Term) next;
			if (isConversion(term)) {
				return true;
			}
			addChildren(term, todo);
		}
		return false;
	}

	private static void addChildren(final Term term, final ArrayDeque<Object> todo) {
		if (term instanceof ApplicationTerm) {
			for (final Term param : ((ApplicationTerm) term).getParameters()) {
				todo.add(param);
			}
		} else if (term instanceof AnnotatedTerm) {
			final AnnotatedTerm annotated = (AnnotatedTerm) term;
			todo.add(annotated.getSubterm());
			addAnnotationValues(annotated, todo);
		} else if (term instanceof QuantifiedFormula) {
			todo.add(((QuantifiedFormula) term).getSubformula());
		} else if (term instanceof LambdaTerm) {
			todo.add(((LambdaTerm) term).getSubterm());
		} else if (term instanceof LetTerm) {
			final LetTerm let = (LetTerm) term;
			todo.add(let.getValues());
			todo.add(let.getSubTerm());
		} else if (term instanceof MatchTerm) {
			final MatchTerm match = (MatchTerm) term;
			todo.add(match.getDataTerm());
			todo.add(match.getCases());
		}
		// term variables and constants have no subterms
	}

	private static void addAnnotationValues(final AnnotatedTerm annotated, final ArrayDeque<Object> todo) {
		for (final Annotation annotation : annotated.getAnnotations()) {
			if (annotation.getValue() != null) {
				todo.add(annotation.getValue());
			}
		}
	}

	/**
	 * A {@link FormulaLet} that also finds out whether the term contains a conversion between bit-vectors and integers,
	 * at the cost of one check per visited subterm: it needs no pass of its own.
	 */
	public static final class Let extends FormulaLet {
		private boolean mFoundConversion;

		/**
		 * @return whether the last term given to {@link #let(Term)} contains a conversion
		 */
		public boolean foundConversion() {
			return mFoundConversion;
		}

		@Override
		public Term let(final Term input) {
			mFoundConversion = false;
			return super.let(input);
		}

		/**
		 * Called for the whole term and for each term with a {@code :named} annotation.
		 */
		@Override
		public void enqueueLetter(final Term term) {
			check(term);
			super.enqueueLetter(term);
		}

		/**
		 * Called for every other subterm.
		 */
		@Override
		public void visitChild(final Term term) {
			check(term);
			super.visitChild(term);
		}

		private void check(final Term term) {
			if (mFoundConversion) {
				return;
			}
			if (isConversion(term)) {
				mFoundConversion = true;
			} else if (term instanceof QuantifiedFormula
					&& ((QuantifiedFormula) term).getSubformula() instanceof AnnotatedTerm) {
				// FormulaLet does not visit the patterns of a quantifier, which are few and small
				final ArrayDeque<Object> patterns = new ArrayDeque<>();
				addAnnotationValues((AnnotatedTerm) ((QuantifiedFormula) term).getSubformula(), patterns);
				mFoundConversion = contains(flatten(patterns));
			}
		}

		private static Term[] flatten(final ArrayDeque<Object> values) {
			final ArrayDeque<Term> terms = new ArrayDeque<>();
			while (!values.isEmpty()) {
				final Object value = values.removeLast();
				if (value instanceof Term) {
					terms.add((Term) value);
				} else if (value instanceof Object[]) {
					for (final Object elem : (Object[]) value) {
						values.add(elem);
					}
				}
			}
			return terms.toArray(new Term[terms.size()]);
		}
	}
}
