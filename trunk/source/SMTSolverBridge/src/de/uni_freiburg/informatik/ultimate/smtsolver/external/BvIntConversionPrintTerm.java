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

import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.PrintTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Prints terms like {@link PrintTerm}, but writes the conversions between bit-vectors and integers, {@code bv2nat} and
 * {@code (_ nat2bv n)}, under the names of one solver. Like {@link PrintTerm}, it is not recursive, and it costs one
 * check per subterm.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class BvIntConversionPrintTerm extends PrintTerm {

	private final BvIntConversionDialect mDialect;
	private final String mSolver;

	/**
	 * @param dialect
	 *            the names the solver uses, or null if the solver is not known yet: then printing a conversion is an
	 *            error, since the solver should have been identified before
	 * @param solver
	 *            the solver, for error messages
	 */
	public BvIntConversionPrintTerm(final BvIntConversionDialect dialect, final String solver) {
		mDialect = dialect;
		mSolver = solver;
	}

	@Override
	protected void walkTerm(final Term term) {
		if (!BvIntConversionDetector.isConversion(term)) {
			super.walkTerm(term);
			return;
		}
		if (mDialect == null) {
			throw new IllegalStateException(mSolver + ": " + term.toStringDirect()
					+ " was to be printed before the solver's names of bv2nat and nat2bv were known");
		}
		final ApplicationTerm app = (ApplicationTerm) term;
		final FunctionSymbol fun = app.getFunction();
		final String function;
		if (fun.getName().equals(BvIntConversionDialect.BV2NAT)) {
			function = mDialect.getBv2NatName();
		} else {
			function = "(_ " + mDialect.getNat2BvName() + " " + fun.getIndices()[0] + ")";
		}
		// as ApplicationTerm.toStringHelper, with another name of the function
		final Term[] args = app.getParameters();
		mTodo.addLast(")");
		for (int i = args.length - 1; i >= 0; i--) {
			mTodo.addLast(args[i]);
			mTodo.addLast(" ");
		}
		mTodo.addLast(function);
		mTodo.addLast("(");
	}
}
