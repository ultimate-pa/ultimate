package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.egraph;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.BinaryEqualityRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.BinaryNumericRelation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.binaryrelation.RelationSymbol;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.util.datastructures.DataStructureUtils;
import de.uni_freiburg.informatik.ultimate.util.datastructures.EqualityStatus;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ImmutableSet;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ScopedHashMap;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ScopedHashSet;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ScopedUnionFind;
import de.uni_freiburg.informatik.ultimate.util.datastructures.UnionFind;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

public class EGraph implements EGraphInterface {
	/**
	 * This option allows us to toggle whether we detect congruence relations.
	 */
	private static final boolean PROCESS_CONGRUENCE = true;
	private static final boolean ADD_ALL_TERMS = false;
	private static final boolean PROPOGATE_DISTINCTS_BY_UNION = true;
	private static final boolean PROCESS_BOOLEAN_EQUALITIES = false;
	private static final ImmutableSet<String> FUNCTIONS_FOR_CONGRUENCE = ImmutableSet.copyOf(Arrays.asList("select"));

	private final IUltimateServiceProvider mServices;
	private final ManagedScript mMgdScript;

	/**
	 * Internal {@link UnionFind} data structure to partition {@link Term}s into
	 * equivalence classes.
	 **/
	private final ScopedUnionFind<Term> mUnionFind;

	/**
	 * Keeps track of {@link Term}s we know to be distinct.
	 **/
	private final ScopedHashMap<ImmutableSet<Term>, ImmutableSet<Term>> mDistinctSets;

	private final SignatureTable mSignatureTable;

	private final ScopedHashMap<Term, LinkedList<ApplicationTerm>> mReprtoFunction;

	private final ScopedHashSet<ApplicationTerm> mTrackedApplicationTerms;

	/**
	 * Constructs a new empty egraph
	 **/
	public EGraph(final ManagedScript mgdScript, final IUltimateServiceProvider services) {
		mUnionFind = new ScopedUnionFind<>(new MinimalSizeElementComparator());
		mDistinctSets = new ScopedHashMap<>();
		mSignatureTable = new SignatureTable(mUnionFind);
		mReprtoFunction = new ScopedHashMap<>();
		mTrackedApplicationTerms = new ScopedHashSet<>();

		mMgdScript = mgdScript;
		mServices = services;

		mMgdScript.lock(this);
		final Term trueTerm = mMgdScript.term(this, "true");
		final Term falseTerm = mMgdScript.term(this, "false");
		mMgdScript.unlock(this);

		mUnionFind.findAndConstructEquivalenceClassIfNeeded(trueTerm);
		mUnionFind.findAndConstructEquivalenceClassIfNeeded(falseTerm);
		final HashSet<Term> trueSet = new HashSet<>();
		trueSet.add(trueTerm);
		final HashSet<Term> falseSet = new HashSet<>();
		falseSet.add(falseTerm);

		mDistinctSets.put(mUnionFind.getContainingSet(trueTerm), mUnionFind.getContainingSet(falseTerm));
		mDistinctSets.put(mUnionFind.getContainingSet(falseTerm), mUnionFind.getContainingSet(trueTerm));
	}

	/**
	 * Adds terms to the datastructure.
	 **/
	private void addTerm(final Term term) {
		if ((term instanceof ConstantTerm || term instanceof TermVariable)) {
			// we add terms that do not appear on either side of an equality/disequality
			// relation so that we do not need
			// to check for deep equality later on
			mUnionFind.findAndConstructEquivalenceClassIfNeeded(term);
			mReprtoFunction.putIfAbsent(mUnionFind.find(term), new LinkedList<>());
		} else if (term instanceof ApplicationTerm) {
			final ApplicationTerm appTerm = (ApplicationTerm) term;

			final Term representative = mUnionFind.find(appTerm);
			if (representative == null) {
				mUnionFind.makeEquivalenceClass(appTerm);
				mReprtoFunction.putIfAbsent(mUnionFind.find(term), new LinkedList<>());
				if (FUNCTIONS_FOR_CONGRUENCE.contains(appTerm.getFunction().getName())) {
					mTrackedApplicationTerms.add(appTerm);
					for (final Term arg : appTerm.getParameters()) {
						addTerm(arg);
						mReprtoFunction.get(mUnionFind.find(arg)).add(appTerm);
					}
					// mSignatureTable.enter(appTerm);
				}
			}

		} else {
			mUnionFind.findAndConstructEquivalenceClassIfNeeded(term);
			mReprtoFunction.putIfAbsent(mUnionFind.find(term), new LinkedList<>());
			// throw new UnsupportedOperationException("Unsupported term type");
		}

	}

	private void processBinaryEqualityRelation(final Term term) {
		final BinaryEqualityRelation binaryEqRelation = BinaryEqualityRelation.convert(term);
		if (binaryEqRelation != null) {
			final Term lhs = binaryEqRelation.getLhs();
			final Term rhs = binaryEqRelation.getRhs();

			addTerm(lhs);
			addTerm(rhs);

			if (binaryEqRelation.getRelationSymbol() == RelationSymbol.DISTINCT) {
				final ImmutableSet<Term> leftEset = mUnionFind.getContainingSet(lhs);
				final ImmutableSet<Term> rightEset = mUnionFind.getContainingSet(rhs);

				if (!(mDistinctSets.containsKey(leftEset))) {
					mDistinctSets.put(leftEset, rightEset);

				} else {
					mDistinctSets.put(leftEset, ImmutableSet.union(leftEset, rightEset));
				}
				if (!(mDistinctSets.containsKey(rightEset))) {
					mDistinctSets.put(rightEset, leftEset);

				} else {
					mDistinctSets.put(rightEset, ImmutableSet.union(leftEset, rightEset));
				}

			} else if (binaryEqRelation.getRelationSymbol() == RelationSymbol.EQ) {
				union(binaryEqRelation.getLhs(), binaryEqRelation.getRhs());
			} else {
				throw new AssertionError("unexpected relation symbol " + binaryEqRelation.getRelationSymbol());
			}
		}
	}

	private void processBinaryNumericRelation(final Term term) {
		final BinaryNumericRelation binaryNumRelation = BinaryNumericRelation.convert(term);
		if (binaryNumRelation != null) {
			final RelationSymbol relationSymbol = binaryNumRelation.getRelationSymbol();
			switch (relationSymbol) {
			case RelationSymbol.LESS:
			case RelationSymbol.GREATER:
			case RelationSymbol.BVULT:
			case RelationSymbol.BVUGT:
			case RelationSymbol.BVSLT:
			case RelationSymbol.BVSGT:
				final Term lhs = binaryNumRelation.getLhs();
				final Term rhs = binaryNumRelation.getRhs();

				addTerm(lhs);
				addTerm(rhs);

				final ImmutableSet<Term> leftEset = mUnionFind.getContainingSet(lhs);
				final ImmutableSet<Term> rightEset = mUnionFind.getContainingSet(rhs);

				if (!(mDistinctSets.containsKey(leftEset))) {
					mDistinctSets.put(leftEset, rightEset);

				} else {
					mDistinctSets.put(leftEset, ImmutableSet.union(leftEset, rightEset));
				}
				if (!(mDistinctSets.containsKey(rightEset))) {
					mDistinctSets.put(rightEset, leftEset);

				} else {
					mDistinctSets.put(rightEset, ImmutableSet.union(leftEset, rightEset));
				}
				break;
			default:
				break;
			}

		}
	}

	/**
	 * Creates an egraph-like datastructure from a formula which is assumed to be of
	 * the form of a list of conjuncts.
	 **/
	@Override
	public void addFormula(final Term formula) {
		final Term[] conjuncts = SmtUtils.getConjuncts(formula);
		mMgdScript.lock(this);
		final Term trueTerm = mMgdScript.term(this, "true");
		final Term falseTerm = mMgdScript.term(this, "false");
		mMgdScript.unlock(this);
		for (final Term term : conjuncts) {
			if (PROCESS_BOOLEAN_EQUALITIES) {
				addTerm(term);
				union(term, trueTerm);
				if (term instanceof ApplicationTerm) {
					final ApplicationTerm appTerm = (ApplicationTerm) term;

					if (appTerm.getFunction().getName().equals("not")) {
						addTerm(appTerm.getParameters()[0]);
						union(appTerm.getParameters()[0], falseTerm);
					}
				}
			}
			processBinaryEqualityRelation(term);
			processBinaryNumericRelation(term);
		}
		if (PROCESS_CONGRUENCE) {
			final Set<ApplicationTerm> appTerms = new HashSet<>();
			for (final String funName : FUNCTIONS_FOR_CONGRUENCE) {
				appTerms.addAll(SmtUtils.extractApplicationTerms(funName, formula, false));
			}

			for (final ApplicationTerm appTerm : appTerms) {
				addTerm(appTerm);
			}
			congruenceClosure();
		}
	}

	private void congruenceClosure() {
		final HashSet<ApplicationTerm> pending = new HashSet<>(mTrackedApplicationTerms);
		final ArrayList<Pair<ApplicationTerm, ApplicationTerm>> combine = new ArrayList<>();
		while (!pending.isEmpty()) {
			combine.clear();
			for (final ApplicationTerm appTerm : pending) {
				if (mSignatureTable.query(appTerm) == null) {
					mSignatureTable.enter(appTerm);
				} else {
					combine.add(new Pair(appTerm, mSignatureTable.query(appTerm)));
				}
			}
			pending.clear();
			for (final Pair<ApplicationTerm, ApplicationTerm> pair : combine) {
				final ApplicationTerm v = pair.getFirst();
				final ApplicationTerm w = pair.getSecond();
				final LinkedList<ApplicationTerm> listV = mReprtoFunction.get(mUnionFind.find(v));
				final LinkedList<ApplicationTerm> listW = mReprtoFunction.get(mUnionFind.find(w));
				if (mUnionFind.find(v) != mUnionFind.find(w)) {
					if (listV.size() < listW.size()) {
						for (final ApplicationTerm u : listV) {
							mSignatureTable.delete(u);
							pending.add(u);
						}
						union(v, w);
					} else {
						for (final ApplicationTerm u : listW) {
							mSignatureTable.delete(u);
							pending.add(u);
						}
						union(v, w);
					}
				}
			}
		}
	}

	/**
	 * Triple representing a union operation where E is the union of A and B.
	 **/
	private static record UnionOperation(ImmutableSet<Term> A, ImmutableSet<Term> B, ImmutableSet<Term> E) {
	}

	/**
	 * Method that maintains the distinct terms datastructure for a given union.
	 **/
	private void unionDistinctTerms(final ImmutableSet<Term> A, final ImmutableSet<Term> B,
			final ImmutableSet<Term> E) {
		final ImmutableSet<Term> ADistinct = mDistinctSets.getOrDefault(A, ImmutableSet.empty());
		final ImmutableSet<Term> BDistinct = mDistinctSets.getOrDefault(B, ImmutableSet.empty());

		ImmutableSet<Term> newDistinct = ImmutableSet.union(ADistinct, BDistinct);

		if (PROPOGATE_DISTINCTS_BY_UNION) {
			Set<Term> newDistinctUnioned = new HashSet<>();
			for (final Term term : newDistinct) {
				newDistinctUnioned = DataStructureUtils.union(newDistinctUnioned, mUnionFind.getContainingSet(term));
			}
			newDistinct = ImmutableSet.of(newDistinctUnioned);
		}
		mDistinctSets.remove(A);
		mDistinctSets.remove(B);
		mDistinctSets.put(E, newDistinct);
	}

	/**
	 * Union two terms and create A, B, and E sets for select and distinct handling
	 **/
	private boolean union(final Term a, final Term b) {
		final ImmutableSet<Term> A = mUnionFind.getContainingSet(a);
		final ImmutableSet<Term> B = mUnionFind.getContainingSet(b);

		final Term aRepr = mUnionFind.find(a);
		final Term bRepr = mUnionFind.find(b);

		final LinkedList<ApplicationTerm> aParents = mReprtoFunction.get(aRepr);
		final LinkedList<ApplicationTerm> bParents = mReprtoFunction.get(bRepr);

		final boolean unioned = mUnionFind.union(a, b);
		if (unioned) {
			final ImmutableSet<Term> E = mUnionFind.getContainingSet(a);
			unionDistinctTerms(A, B, E);
			mReprtoFunction.remove(aRepr);
			mReprtoFunction.remove(bRepr);
			aParents.addAll(bParents);
			mReprtoFunction.put(mUnionFind.find(a), new LinkedList<>(aParents));
		}
		return unioned;
	}

	/**
	 * Method that given a term, returns IMPLIED or UNKNOWN after checking if the
	 * given term is implied by the egraph
	 **/
	@Override
	public Implication isImplied(final Term term) {
		final BinaryEqualityRelation binaryEqRelation = BinaryEqualityRelation.convert(term);
		if (binaryEqRelation != null) {
			final Term lhs = binaryEqRelation.getLhs();
			final Term rhs = binaryEqRelation.getRhs();

			final RelationSymbol termRelationSymbol = binaryEqRelation.getRelationSymbol();
			final EqualityStatus relation = checkEqalityStatus(lhs, rhs);

			if ((relation == EqualityStatus.EQUAL && termRelationSymbol == RelationSymbol.EQ)
					|| (relation == EqualityStatus.NOT_EQUAL && termRelationSymbol == RelationSymbol.DISTINCT)) {
				return Implication.IMPLIED;
			} else {
				return Implication.UNKNOWN;
			}

		} else {
			return Implication.UNKNOWN;
			// throw new AssertionError("term is not a binary equality relation");
		}
	}

	/**
	 * Checks if both terms are in the same equivalence class
	 **/
	@Override
	public boolean areEquivalent(final Term a, final Term b) {
		if (mUnionFind.find(a) == null) {
			return false;
		}
		return mUnionFind.getContainingSet(a).equals(mUnionFind.getContainingSet(b));
	}

	private EqualityStatus distinctLiteral(final Term a, final Term b) {
		Term reprA = mUnionFind.find(a);
		Term reprB = mUnionFind.find(b);
		if (reprA == null) {
			reprA = a;
		}
		if (reprB == null) {
			reprB = b;
		}
		if (reprA instanceof ConstantTerm && reprB instanceof ConstantTerm) {
			final ConstantTerm constA = (ConstantTerm) reprA;
			final ConstantTerm constB = (ConstantTerm) reprB;
			// Note: hack
			if (constA.toString().equals(constB.toString())) {
				return EqualityStatus.EQUAL;
			} else {
				return EqualityStatus.NOT_EQUAL;
			}
		}
		return EqualityStatus.UNKNOWN;
	}

	/**
	 * Checks if two terms are known to be distinct.
	 **/
	@Override
	public boolean areDistinct(final Term a, final Term b) {
		final EqualityStatus literalStatus = distinctLiteral(a, b);
		if (literalStatus == EqualityStatus.NOT_EQUAL) {
			return true;
		} else if (literalStatus == EqualityStatus.EQUAL) {
			return false;
		}
		if (!(mDistinctSets.containsKey(mUnionFind.getContainingSet(a)))
				|| !(mDistinctSets.containsKey(mUnionFind.getContainingSet(b)))) {
			return false;
		}
		return mDistinctSets.get(mUnionFind.getContainingSet(a)).contains(b)
				|| mDistinctSets.get(mUnionFind.getContainingSet(b)).contains(a);

	}

	@Override
	public EqualityStatus checkEqalityStatus(final Term a, final Term b) {
		if (areEquivalent(a, b)) {
			return EqualityStatus.EQUAL;
		} else if (areDistinct(a, b)) {
			return EqualityStatus.NOT_EQUAL;
		} else {
			return EqualityStatus.UNKNOWN;
		}
	}

	/**
	 * Returns a map from each term to its representative.
	 **/
	@Override
	public HashMap<Term, Term> getRepresentativeMap() {
		final HashMap<Term, Term> representativeMap = new HashMap();
		for (final Term term : mUnionFind.getAllElements()) {
			assert mUnionFind.find(term) != null;
			representativeMap.put(term, mUnionFind.find(term));
		}
		return representativeMap;
	}

	public void beginScope() {

		mUnionFind.beginScope();
		mDistinctSets.beginScope();
		mReprtoFunction.beginScope();
		mTrackedApplicationTerms.beginScope();
		mSignatureTable.beginScope();

	}

	public void endScope() {
		mUnionFind.endScope();
		mDistinctSets.endScope();
		mReprtoFunction.endScope();
		mTrackedApplicationTerms.endScope();
		mSignatureTable.endScope();
	}

}