package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.egraph;

import java.util.HashMap;
import java.util.Stack;

import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.util.datastructures.EqualityStatus;

public class NaiveEGraphStack implements EGraphInterface {

	Stack<EGraph> mEGraphStack;

	public NaiveEGraphStack(final ManagedScript mgdScript, final IUltimateServiceProvider services) {
		mEGraphStack = new Stack<>();
		mEGraphStack.push(new EGraph(mgdScript, services));
	}

	public void pushStackFrame() {
		mEGraphStack.push(mEGraphStack.peek().clone());
	}

	public void popStackFrame() {
		assert mEGraphStack.size() > 1;
		mEGraphStack.pop();
	}

	@Override
	public void addFormula(final Term formula) {
		mEGraphStack.peek().addFormula(formula);

	}

	@Override
	public Implication isImplied(final Term term) {
		return mEGraphStack.peek().isImplied(term);
	}

	@Override
	public boolean areEquivalent(final Term a, final Term b) {
		return mEGraphStack.peek().areEquivalent(a, b);
	}

	@Override
	public boolean areDistinct(final Term a, final Term b) {
		return mEGraphStack.peek().areDistinct(a, b);
	}

	@Override
	public EqualityStatus checkEqalityStatus(final Term a, final Term b) {
		return mEGraphStack.peek().checkEqalityStatus(a, b);
	}

	@Override
	public HashMap<Term, Term> getRepresentativeMap() {
		return mEGraphStack.peek().getRepresentativeMap();
	}

}
