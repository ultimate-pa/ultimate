/*
 * Copyright (C) 2020 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2020 University of Freiburg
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
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials;

import java.util.Arrays;
import java.util.Collection;
import java.util.List;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolyPoNe.ParamVerdict.Kind;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * {@link PolyPoNe} that simplifies its params relative to a context, a conjunction of facts that is assumed to hold.
 * The context is collected in a separate {@link PolyPoNe}. Every new relation is first checked against it: a relation
 * the context already implies is not added, a relation that contradicts the context makes the result inconsistent.
 * <p>
 * The context is only read: {@link PolyPoNe#checkPolyRel} is called in a read-only {@link CheckMode}. Instead of the
 * new relation, we may add a different relation that is equivalent to it under the context. This is either the fusion
 * with a relation of the context ({@link Kind#FUSIBLE}, e.g. {@code x >= 42} with context {@code x <= 42} becomes
 * {@code x = 42}) or a fission ({@link Kind#FISSIONABLE}, e.g. {@code x > 42} with context {@code x >= 42} becomes
 * {@code x != 42}). The result of a fusion is checked against the context again, because it may allow further fusions,
 * but without fission, which could undo the fusion. A rewrite is only used if it increases the rank (equality >
 * disequality > inequality), otherwise a second simplification in the same context could undo it, see
 * {@link #rewriteIfRankIncreases}.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class PolyPoNeWithContext extends PolyPoNe {
	final PolyPoNe mContext;

	PolyPoNeWithContext(final Script script, final PolyPoNe context) {
		super(script);
		if (context.isInconsistent()) {
			throw new AssertionError("must not add inconsistent context");
		}
		mContext = context;
	}

	/** @return the conjunction of {@code params}, simplified with respect to the conjunction {@code context} */
	Term and(final Term context, final List<Term> params) {
		if (SmtUtils.isFalseLiteral(context)) {
			return mScript.term("false");
		}
		return and(Arrays.asList(SmtUtils.getConjuncts(context)), params);
	}

	private Term and(final Collection<Term> contextConjuncts, final List<Term> params) {
		mContext.add(contextConjuncts, false);
		if (mContext.isInconsistent()) {
			// The context is false, hence every result is correct.
			return mScript.term("false");
		}
		return super.and(params);
	}

	/**
	 * @return the disjunction of {@code params}, simplified with respect to {@code context}, which is a conjunction
	 *         also here
	 */
	Term or(final Term context, final List<Term> params) {
		if (SmtUtils.isFalseLiteral(context)) {
			return mScript.term("true");
		}
		return or(Arrays.asList(SmtUtils.getConjuncts(context)), params);
	}

	private Term or(final Collection<Term> contextConjuncts, final List<Term> params) {
		mContext.add(contextConjuncts, false);
		if (mContext.isInconsistent()) {
			// The context is false, hence every result is correct.
			return mScript.term("true");
		}
		return super.or(params);
	}

	/**
	 * Compares {@code polyRel} with the context first, then adds {@code polyRel} or its rewrite with the context
	 * (fusion or fission, see {@link #rewriteIfRankIncreases}) to the store.
	 */
	@Override
	public final boolean addPolyRel(final IPolynomialRelation polyRel) {
		if (isInconsistent()) {
			throw new AssertionError("must not add if already inconsistent");
		}

		IPolynomialRelation current = polyRel;
		ParamVerdict verdict = mContext.checkPolyRel(current, CheckMode.READ_ONLY_WITH_FISSION);
		// Repeat as long as the current relation can be fused with a relation of the context. Without fission, because
		// the fused relation implies its partner and fission with that partner would undo the fusion (x = 42 with
		// context x <= 42 would become x >= 42 again). This terminates: each fused relation implies its partner, hence
		// every relation of the context is used for at most one fusion.
		while (verdict.kind() == Kind.FUSIBLE) {
			current = verdict.replacement();
			verdict = mContext.checkPolyRel(current, CheckMode.READ_ONLY);
		}
		return switch (verdict.kind()) {
		case MAYBE_USEFUL -> super.addPolyRel(rewriteIfRankIncreases(polyRel, current));
		case FISSIONABLE -> super.addPolyRel(rewriteIfRankIncreases(polyRel, verdict.replacement()));
		case REDUNDANT -> false;
		case INCONSISTENT -> true;
		case FUSIBLE -> throw new AssertionError("the loop above ends only if the relation is not fusible");
		};
	}

	/**
	 * Fusion and fission with the same context relation E are inverse: if N implies E, the fission yields Q = E -> N,
	 * and fusing Q with E yields N again. Applying both, a second simplification in the same context undoes the first
	 * one (with context {@code z <= 4}: {@code z != 4} -> {@code z <= 3} -> {@code z != 4}), and simplifications that
	 * repeat until nothing changes (PolyPac) do not terminate. Hence a rewrite is only used if it increases the
	 * {@link #rank}, then it is never undone. Compared are the original relation and the final result, intermediate
	 * results of repeated fusions may have a lower rank.
	 */
	private static IPolynomialRelation rewriteIfRankIncreases(final IPolynomialRelation original,
			final IPolynomialRelation rewritten) {
		return rank(rewritten) > rank(original) ? rewritten : original;
	}

	/**
	 * Equality > disequality > inequality. Equalities and disequalities are preferred because DER and TIR can eliminate
	 * them. For a disjunction the store contains the negated disjuncts, hence in a disjunction a disequality is
	 * preferred over an equality.
	 */
	private static int rank(final IPolynomialRelation polyRel) {
		return switch (polyRel.getRelationSymbol()) {
		case EQ -> 2;
		case DISTINCT -> 1;
		default -> 0;
		};
	}

	@Override
	protected ParamVerdict checkNegative(final Term term) {
		final ParamVerdict contextCheck = mContext.checkNegative(term);
		if (contextCheck.kind() != Kind.MAYBE_USEFUL) {
			return contextCheck;
		} else {
			return super.checkNegative(term);
		}
	}

	@Override
	protected ParamVerdict checkPositive(final Term term) {
		final ParamVerdict contextCheck = mContext.checkPositive(term);
		if (contextCheck.kind() != Kind.MAYBE_USEFUL) {
			return contextCheck;
		} else {
			return super.checkPositive(term);
		}
	}

}
