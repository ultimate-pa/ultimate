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

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.IPolynomialRelation.TransformInequality;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolyPoNe.ParamVerdict;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolyPoNe.ParamVerdict.Kind;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialRelationUtils.EntailmentStatus;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialRelationUtils.PolyRelComparisonResult;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;

/**
 * Data structure for constructing simplified conjunctions and disjunctions. The parameters are of three kinds:
 * <ul>
 * <li>polynomial parameters: params that can be converted into an {@link IPolynomialRelation},
 * <li>negative parameters: other params that are negations,
 * <li>positive parameters: all other params.
 * </ul>
 * A new parameter is compared with the stored ones (see {@link ParamVerdict.Kind}): it may be redundant, contradict a
 * stored one (then the result is the absorbing element), or be fused with a stored one, e.g., {@code x <= 42} and
 * {@code x >= 42} become {@code x = 42}. The result of a fusion is added like a new relation, because it may allow
 * further fusions. For disjunctions we store the negated parameters, apply the rules for conjunctions, and negate again
 * when constructing the result, e.g., {@code x <=u 10 or x >=u 5} is {@code true} because {@code x >u 10 and x <u 5}
 * leaves no value.
 * <p>
 * <b>Store.</b> A relation is stored under the variable part of its polynomial (the variables with their coefficients,
 * without the constant). For a {@link BitvectorInequalityWithConstant} this is the variable part of the non-constant
 * side ({@code x + y} for {@code x + y + 2 <=u 5}), for a {@link BitvectorInequalityWithoutConstant} of
 * {@link BitvectorInequalityWithoutConstant#getKeySide()}. A new relation is only compared with the relations under the
 * same key (see {@link PolynomialRelationUtils}). Hence {@link #checkPolyRel} also tries the alternative representation
 * of the new relation, which may have a different key, e.g., for 8 bit {@code (bvnot x) <=u 100} is {@code x >=u 155},
 * which contradicts a stored {@code x <=u 5}.
 * <p>
 * <b>Bitvector inequalities</b> are {@link IBitvectorInequalityRelation}s. Bounds on the same expression are compared
 * as integer bounds in their signedness, e.g., {@code x <=u 7 and x <u 9} gives {@code x <=u 7}, and
 * {@code x != 3 and x <=u 3} gives {@code x <=u 2}. Bounds with different signedness and bounds whose non-constant
 * sides differ in their constant ({@code x + 1 <=u 5} and {@code x <=u 5}, unrelated because of wraparound) are not
 * compared. Inequalities without a constant are only compared if they have the same sides.
 * <p>
 * {@link PolyPoNeWithContext} additionally compares a new relation with the relations of a context, read-only.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class PolyPoNe {

	/**
	 * Result of comparing a new parameter with the parameters that are already stored. For disjunctions, the new
	 * parameter and the stored parameters are negated (see class documentation), hence the following always refers to
	 * the conjunction of the stored parameters.
	 *
	 * @param kind
	 *            never {@code null}
	 * @param replacement
	 *            the relation that can be stored instead of the new parameter. Non-null iff {@code kind} is
	 *            {@link Kind#FUSIBLE} or {@link Kind#FISSIONABLE}.
	 */
	protected record ParamVerdict(Kind kind, IPolynomialRelation replacement) {

		protected enum Kind {
			/**
			 * The new parameter is implied by the stored parameters and can be omitted.
			 */
			REDUNDANT,
			/**
			 * The new parameter contradicts the stored parameters. The result is the absorbing element of the junction.
			 */
			INCONSISTENT,
			/**
			 * The new parameter can be fused with a stored one: the {@link ParamVerdict#replacement()} is equivalent to
			 * the conjunction of both, e.g., {@code x >= 42} with stored {@code x <= 42} becomes {@code x = 42}. The
			 * stored one is implied by the replacement and can be removed. The replacement is stronger than the new
			 * parameter and may allow further fusions, hence it should be checked again.
			 */
			FUSIBLE,
			/**
			 * Fission, the inverse of fusion: the new parameter can be replaced by the weaker relation
			 * {@link ParamVerdict#replacement()} whose conjunction with a stored one is equivalent to the new
			 * parameter, e.g., {@code x > 42} with stored {@code x >= 42} becomes {@code x != 42}. The stored one has
			 * to be kept.
			 */
			FISSIONABLE,
			/**
			 * None of the above was detected. The new parameter has to be stored.
			 */
			MAYBE_USEFUL
		}

		protected ParamVerdict {
			Objects.requireNonNull(kind);
			if ((kind == Kind.FUSIBLE || kind == Kind.FISSIONABLE) != (replacement != null)) {
				throw new IllegalArgumentException("replacement must be non-null iff kind is FUSIBLE or FISSIONABLE");
			}
		}

		protected ParamVerdict(final Kind kind) {
			this(kind, null);
		}
	}

	/**
	 * Defines how {@link #checkPolyRel} treats the stored relations.
	 */
	protected enum CheckMode {
		/**
		 * Stored relations that are implied by the new relation and the partner of a fusion are removed. No fission,
		 * because fission needs the stored relation.
		 */
		STORE,
		/**
		 * The stored relations are only read, e.g., for the context of {@link PolyPoNeWithContext}.
		 */
		READ_ONLY,
		/**
		 * Like {@link #READ_ONLY}, but the result may also be {@link Kind#FISSIONABLE}.
		 */
		READ_ONLY_WITH_FISSION
	}

	/**
	 * Result of {@link #checkImplication}. Like {@link ParamVerdict}, this refers to the conjunction of the stored
	 * parameters.
	 */
	public enum ImplicationStatus {
		/**
		 * The stored parameters imply the term.
		 */
		IMPLIED,
		/**
		 * The stored parameters imply the negation of the term.
		 */
		CONTRADICTED,
		/**
		 * Neither was detected. This does not mean that there is no implication.
		 */
		UNKNOWN
	}

	protected final Script mScript;
	private final PolynomialRelationStore mPolyRelStore;
	private final Set<Term> mPositive;
	private final Set<Term> mNegative;

	private boolean mInconsistent = false;

	public PolyPoNe(final Script script) {
		mScript = script;
		mPolyRelStore = new PolynomialRelationStore();
		mPositive = new HashSet<>();
		mNegative = new HashSet<>();
	}

	/**
	 * Copy constructor. The copy and the original can be modified independently.
	 */
	protected PolyPoNe(final PolyPoNe other) {
		mScript = other.mScript;
		mPolyRelStore = new PolynomialRelationStore(other.mPolyRelStore);
		mPositive = new HashSet<>(other.mPositive);
		mNegative = new HashSet<>(other.mNegative);
		mInconsistent = other.mInconsistent;
	}

	/**
	 * Filtering copy constructor. The copy contains only the stored relations that satisfy {@code keepPolyRel} and the
	 * stored positive and negative parameters that satisfy {@code keepTerm}. The copy and the original can be modified
	 * independently. Dropping parameters cannot make consistent parameters inconsistent, hence the copy is consistent.
	 *
	 * @throws IllegalArgumentException
	 *             if {@code other} is inconsistent, because then the stored parameters do not describe the parameters
	 *             that were added
	 */
	protected PolyPoNe(final PolyPoNe other, final Predicate<IPolynomialRelation> keepPolyRel,
			final Predicate<Term> keepTerm) {
		if (other.mInconsistent) {
			throw new IllegalArgumentException("Cannot filter inconsistent parameters");
		}
		mScript = other.mScript;
		mPolyRelStore = new PolynomialRelationStore(other.mPolyRelStore, keepPolyRel);
		mPositive = other.mPositive.stream().filter(keepTerm).collect(Collectors.toCollection(HashSet::new));
		mNegative = other.mNegative.stream().filter(keepTerm).collect(Collectors.toCollection(HashSet::new));
		mInconsistent = false;
	}

	/**
	 * @return true iff the stored parameters are inconsistent, i.e., the conjunction is false (for a disjunction, whose
	 *         parameters are stored negated, the disjunction is true)
	 */
	public boolean isInconsistent() {
		return mInconsistent;
	}

	/**
	 * Adds {@code params}, negated if {@code negate} is true (for disjunctions). Stops as soon as the stored parameters
	 * become inconsistent.
	 */
	public void add(final Collection<Term> params, final boolean negate) {
		for (final Term param : params) {
			add(param, negate);
			if (mInconsistent) {
				return;
			}
		}
	}

	/**
	 * Adds {@code param}, negated if {@code negate} is true (for disjunctions). Must not be called if the stored
	 * parameters are already inconsistent.
	 */
	public final void add(final Term param, final boolean negate) {
		if (mInconsistent) {
			throw new AssertionError("must not add if already inconsistent");
		}
		if (addParam(param, negate)) {
			mInconsistent = true;
		}
	}

	/**
	 * Adds {@code param}, negated if {@code negate} is true.
	 *
	 * @return true iff the stored parameters became inconsistent
	 */
	protected boolean addParam(final Term param, final boolean negate) {
		// Integer inequalities are stored non-strict. For disjunctions we store the negated relation, hence we make
		// the relation strict before we negate it.
		final TransformInequality transform =
				negate ? TransformInequality.NONSTRICT2STRICT : TransformInequality.STRICT2NONSTRICT;
		final IPolynomialRelation polyRel = IPolynomialRelation.of(mScript, param, transform);
		if (polyRel != null) {
			final IPolynomialRelation addedRel = negate ? polyRel.negate() : polyRel;
			return addPolyRel(addedRel);
		} else {
			final Term addedNonPolyRel = negate ? SmtUtils.not(mScript, param) : param;
			return addNonPolynomial(addedNonPolyRel);
		}
	}

	/** @return the simplified conjunction of {@code params} (and of the parameters that are already stored) */
	public Term and(final List<Term> params) {
		add(params, false);
		return and();
	}

	/** @return the simplified disjunction of {@code params} (and of the parameters that are already stored) */
	public Term or(final List<Term> params) {
		add(params, true);
		return or();
	}

	/**
	 * Checks whether the stored parameters imply {@code term} or its negation. The stored parameters are not modified.
	 * Like {@link #add}, this is cheap and incomplete: it only compares {@code term} with the stored parameters.
	 */
	public ImplicationStatus checkImplication(final Term term) {
		if (mInconsistent) {
			return ImplicationStatus.IMPLIED;
		}
		// Callers often construct the term with SmtUtils, which may simplify it to a literal, e.g., `(= x x)` to true.
		if (SmtUtils.isTrueLiteral(term)) {
			return ImplicationStatus.IMPLIED;
		}
		if (SmtUtils.isFalseLiteral(term)) {
			return ImplicationStatus.CONTRADICTED;
		}
		final IPolynomialRelation polyRel = IPolynomialRelation.of(mScript, term, TransformInequality.STRICT2NONSTRICT);
		final ParamVerdict verdict;
		if (polyRel != null) {
			verdict = checkPolyRel(polyRel, CheckMode.READ_ONLY);
		} else {
			final Term neg = SmtUtils.unzipNot(term);
			verdict = neg != null ? checkNegative(neg) : checkPositive(term);
		}
		return switch (verdict.kind()) {
		case REDUNDANT -> ImplicationStatus.IMPLIED;
		case INCONSISTENT -> ImplicationStatus.CONTRADICTED;
		case FUSIBLE, FISSIONABLE, MAYBE_USEFUL -> ImplicationStatus.UNKNOWN;
		};
	}

	/**
	 * Compares a new relation with the stored relations. Depending on the {@link CheckMode}, the store is modified.
	 */
	protected final ParamVerdict checkPolyRel(final IPolynomialRelation newPolyRel, final CheckMode mode) {
		// Fusion is always preferred over fission, also if they are found for different representations, e.g. for
		// z <= 3 and the stored relations z <= 4 (fission to z != 4) and 3 - z <= 0 (fusion to z = 3, found via the
		// alternative representation). Hence a fission is only used if no representation gives another verdict.
		final ParamVerdict res1 = compareToExistingRepresentations(newPolyRel, mode);
		if (res1 != null && res1.kind() != Kind.FISSIONABLE) {
			return res1;
		}
		final IPolynomialRelation alternativeRepresentation = newPolyRel.constructAlternativeRepresentation();
		final ParamVerdict res2 = compareToExistingRepresentations(alternativeRepresentation, mode);
		if (res2 != null && res2.kind() != Kind.FISSIONABLE) {
			return res2;
		}
		if (res1 != null) {
			return res1;
		}
		if (res2 != null) {
			return res2;
		}
		return new ParamVerdict(Kind.MAYBE_USEFUL);
	}

	/**
	 * Compares {@code newPolyRel} with the stored relations under the same key. In {@link CheckMode#STORE} the stored
	 * relations that are implied by the new relation or by the fusion are removed. Returns {@code null} if nothing was
	 * detected, then {@link #checkPolyRel} tries the alternative representation.
	 */
	private ParamVerdict compareToExistingRepresentations(final IPolynomialRelation newPolyRel, final CheckMode mode) {
		final boolean removeExpliedPolyRels = mode == CheckMode.STORE;
		final boolean allowFission = mode == CheckMode.READ_ONLY_WITH_FISSION;
		final Set<IPolynomialRelation> existingPolyRels = mPolyRelStore.getRelationsWithSameKey(newPolyRel);
		final List<IPolynomialRelation> existingPolyRelsToRemove = new ArrayList<>();
		// If several stored relations allow a fusion or fission, each one alone gives a sound replacement. This happens
		// e.g. for x >= 4 and the stored relations x >= 3 (fission to x != 3) and x <= 4 (fusion to x = 4). We take
		// the first fusion, and a fission only if there is no fusion.
		IPolynomialRelation fusion = null;
		IPolynomialRelation fusionPartner = null;
		IPolynomialRelation fission = null;
		for (final IPolynomialRelation existingPolyRel : existingPolyRels) {
			final PolyRelComparisonResult comp =
					PolynomialRelationUtils.compareRepresentations(existingPolyRel, newPolyRel);
			switch (comp.entailmentStatus()) {
			case IMPLIES:
			case EQUIVALENT:
				return new ParamVerdict(Kind.REDUNDANT);
			case EXPLIES:
				if (removeExpliedPolyRels) {
					existingPolyRelsToRemove.add(existingPolyRel);
				} else if (allowFission && fission == null) {
					fission = tryFission(existingPolyRel, newPolyRel);
				}
				break;
			case INCONSISTENT:
				return new ParamVerdict(Kind.INCONSISTENT);
			case FUSIBLE:
				if (fusion == null) {
					fusion = comp.fusedRelation();
					fusionPartner = existingPolyRel;
				}
				break;
			case UNKNOWN:
				break;
			default:
				throw new AssertionError("unknown value " + comp);
			}
		}
		if (removeExpliedPolyRels) {
			// The fusion partner is implied by the fused relation, the other relations by the new relation.
			if (fusionPartner != null) {
				existingPolyRelsToRemove.add(fusionPartner);
			}
			for (final IPolynomialRelation existing : existingPolyRelsToRemove) {
				final boolean modified = mPolyRelStore.remove(existing);
				assert modified : "nothing removed";
			}
		}
		if (fusion != null) {
			return new ParamVerdict(Kind.FUSIBLE, fusion);
		}
		if (fission != null) {
			return new ParamVerdict(Kind.FISSIONABLE, fission);
		}
		return null;
	}

	/**
	 * Fission is the inverse of fusion. Let {@code existing} be a stored relation and {@code newRel} a new relation
	 * that implies {@code existing}. Returns a relation {@code Q} that is different from {@code newRel} such that
	 * {@code Q ∧ existing} is equivalent to {@code newRel}, or {@code null} if no such relation was found. Example: for
	 * {@code existing} {@code x >= 42} and {@code newRel} {@code x > 42} the result is {@code x != 42}.
	 * <p>
	 * The result is the weakest such relation, namely {@code existing → newRel}. We compute it as
	 * {@code ¬(¬newRel ∧ existing)}, where the conjunction has to be a fusion.
	 */
	private static IPolynomialRelation tryFission(final IPolynomialRelation existing,
			final IPolynomialRelation newRel) {
		final PolyRelComparisonResult comp = PolynomialRelationUtils.compareRepresentations(newRel.negate(), existing);
		if (comp.entailmentStatus() == EntailmentStatus.FUSIBLE) {
			return comp.fusedRelation().negate();
		}
		return null;
	}

	/**
	 * @return the stored relations (for disjunctions the negated parameters)
	 */
	protected final List<IPolynomialRelation> getStoredPolyRels() {
		return mPolyRelStore.getRelations();
	}

	/**
	 * @return the stored positive parameters, unmodifiable
	 */
	protected final Set<Term> getStoredPositive() {
		return Collections.unmodifiableSet(mPositive);
	}

	/**
	 * @return the stored negative parameters (without the negation), unmodifiable
	 */
	protected final Set<Term> getStoredNegative() {
		return Collections.unmodifiableSet(mNegative);
	}

	/**
	 * Adds a relation (for disjunctions already negated).
	 *
	 * @return true iff the stored parameters became inconsistent
	 */
	public boolean addPolyRel(final IPolynomialRelation polyRel) {
		if (mInconsistent) {
			throw new AssertionError("must not add if already inconsistent");
		}

		final ParamVerdict verdict = checkPolyRel(polyRel, CheckMode.STORE);
		return switch (verdict.kind()) {
		case MAYBE_USEFUL -> {
			mPolyRelStore.add(polyRel);
			yield false;
		}
		// The fusion partner has already been removed from the store. The fused relation may allow further fusions,
		// e.g. x <= 5 and a stored x != 5 give x <= 4, which can be fused with a stored x != 4. Hence we add it like a
		// new relation. This terminates because the store shrinks with every fusion. Note that this call is virtual:
		// in a PolyPoNeWithContext, the fused relation is also checked against the context again.
		case FUSIBLE -> addPolyRel(verdict.replacement());
		case REDUNDANT -> false;
		case INCONSISTENT -> true;
		case FISSIONABLE -> throw new AssertionError("no fission in mode " + CheckMode.STORE);
		};
	}

	/**
	 * Adds a parameter that is not an {@link IPolynomialRelation} (for disjunctions already negated).
	 *
	 * @return true iff the stored parameters became inconsistent
	 */
	protected final boolean addNonPolynomial(final Term nonPolynomial) {
		if (mInconsistent) {
			throw new AssertionError("must not add if already inconsistent");
		}
		final Term neg = SmtUtils.unzipNot(nonPolynomial);
		boolean result;
		if (neg != null) {
			result = addNegative(neg);
		} else {
			result = addPositive(nonPolynomial);
		}
		return result;
	}

	/**
	 * Compares the negative parameter {@code (not term)} with the stored ones. {@link PolyPoNeWithContext} overrides
	 * this to compare with its context first.
	 */
	protected ParamVerdict checkNegative(final Term term) {
		ParamVerdict result;
		if (mNegative.contains(term)) {
			assert (!mPositive.contains(term));
			result = new ParamVerdict(Kind.REDUNDANT);
		} else if (mPositive.contains(term)) {
			result = new ParamVerdict(Kind.INCONSISTENT);
		} else {
			result = new ParamVerdict(Kind.MAYBE_USEFUL);
		}
		return result;
	}

	private boolean addNegative(final Term term) {
		final ParamVerdict verdict = checkNegative(term);
		return switch (verdict.kind()) {
		case MAYBE_USEFUL -> {
			mNegative.add(term);
			yield false;
		}
		case REDUNDANT -> false;
		case INCONSISTENT -> true;
		case FUSIBLE, FISSIONABLE -> throw new AssertionError("non-polynomial parameters cannot be fused or split");
		};
	}

	/**
	 * Compares the positive parameter {@code term} with the stored ones. {@link PolyPoNeWithContext} overrides this to
	 * compare with its context first.
	 */
	protected ParamVerdict checkPositive(final Term term) {
		ParamVerdict result;
		if (mPositive.contains(term)) {
			assert (!mNegative.contains(term));
			result = new ParamVerdict(Kind.REDUNDANT);
		} else if (mNegative.contains(term)) {
			result = new ParamVerdict(Kind.INCONSISTENT);
		} else {
			result = new ParamVerdict(Kind.MAYBE_USEFUL);
		}
		return result;
	}

	private boolean addPositive(final Term term) {
		final ParamVerdict verdict = checkPositive(term);
		return switch (verdict.kind()) {
		case MAYBE_USEFUL -> {
			mPositive.add(term);
			yield false;
		}
		case REDUNDANT -> false;
		case INCONSISTENT -> true;
		case FUSIBLE, FISSIONABLE -> throw new AssertionError("non-polynomial parameters cannot be fused or split");
		};
	}

	/** @return the conjunction of the stored parameters */
	public final Term and() {
		if (mInconsistent) {
			return mScript.term("false");
		}
		final List<Term> params = new ArrayList<>();
		for (final IPolynomialRelation polyRel : mPolyRelStore.getRelations()) {
			params.add(polyRel.toTerm(mScript));
		}
		params.addAll(mPositive);
		for (final Term term : mNegative) {
			params.add(SmtUtils.not(mScript, term));
		}
		return SmtUtils.andWithExtendedLocalSimplification(mScript, true, params);
	}

	/** @return the disjunction of the stored parameters, which are stored negated (see {@link #add}) */
	public final Term or() {
		if (mInconsistent) {
			return mScript.term("true");
		}
		final List<Term> params = new ArrayList<>();
		for (final IPolynomialRelation polyRel : mPolyRelStore.getRelations()) {
			params.add(polyRel.negate().toTerm(mScript));
		}
		for (final Term term : mPositive) {
			params.add(SmtUtils.not(mScript, term));
		}
		params.addAll(mNegative);
		return SmtUtils.orWithExtendedLocalSimplification(mScript, true, params);
	}

	/**
	 * Stores {@link IPolynomialRelation}s such that the stored relations that are worth comparing with a given relation
	 * can be found quickly. Relations are grouped by {@link #key}.
	 */
	private static final class PolynomialRelationStore {
		private final HashRelation<Map<?, Rational>, IPolynomialRelation> mKey2Relations;

		PolynomialRelationStore() {
			mKey2Relations = new HashRelation<>();
		}

		PolynomialRelationStore(final PolynomialRelationStore other) {
			mKey2Relations = new HashRelation<>(other.mKey2Relations);
		}

		/**
		 * Copy that contains only the relations of {@code other} that satisfy {@code keep}.
		 */
		PolynomialRelationStore(final PolynomialRelationStore other, final Predicate<IPolynomialRelation> keep) {
			mKey2Relations = new HashRelation<>();
			for (final Entry<Map<?, Rational>, IPolynomialRelation> pair : other.mKey2Relations) {
				if (keep.test(pair.getValue())) {
					mKey2Relations.addPair(pair.getKey(), pair.getValue());
				}
			}
		}

		/**
		 * The variable part of the polynomial of {@code rel}, i.e., the variables with their coefficients but without
		 * the constant. For a {@link BitvectorInequalityWithConstant} this polynomial is the non-constant side, for a
		 * {@link BitvectorInequalityWithoutConstant} the side chosen by
		 * {@link BitvectorInequalityWithoutConstant#getKeySide()}.
		 */
		private static Map<?, Rational> key(final IPolynomialRelation rel) {
			final AbstractGeneralizedAffineTerm<?> polynomial = switch (rel) {
			case PolynomialRelation polynomialRel -> polynomialRel.getPolynomialTerm();
			case BitvectorInequalityWithConstant bvInequalityRel -> bvInequalityRel.getLhs();
			case BitvectorInequalityWithoutConstant bvInequalityRel -> bvInequalityRel.getKeySide();
			default -> throw new IllegalArgumentException("Unexpected value: " + rel);
			};
			return polynomial.getAbstractVariable2Coefficient();
		}

		void add(final IPolynomialRelation rel) {
			mKey2Relations.addPair(key(rel), rel);
		}

		boolean remove(final IPolynomialRelation rel) {
			return mKey2Relations.removePair(key(rel), rel);
		}

		/**
		 * @return all stored relations with the same {@link #key} as {@code rel}. This is a live view, hence the store
		 *         must not be modified while iterating over the result.
		 */
		Set<IPolynomialRelation> getRelationsWithSameKey(final IPolynomialRelation rel) {
			return mKey2Relations.getImage(key(rel));
		}

		List<IPolynomialRelation> getRelations() {
			final List<IPolynomialRelation> result = new ArrayList<>();
			for (final Entry<Map<?, Rational>, IPolynomialRelation> pair : mKey2Relations) {
				result.add(pair.getValue());
			}
			return result;
		}
	}

}
