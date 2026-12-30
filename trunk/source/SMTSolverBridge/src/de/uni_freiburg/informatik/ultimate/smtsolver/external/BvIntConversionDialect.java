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

import java.math.BigInteger;
import java.util.Locale;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.Theory;

/**
 * The names under which an SMT solver knows the conversions between bit-vectors and integers.
 * <p>
 * Ultimate's {@link Theory} calls them {@code bv2nat} (unsigned value of a bit-vector) and {@code (_ nat2bv n)} (an
 * integer modulo 2^n as a bit-vector of width n). The solvers agree on the meaning but not on the names: Z3 and cvc5
 * expect {@code (_ int2bv n)}, MathSAT expects {@code ubv_to_int} and {@code (_ to_bv n)}, and SMT-LIB 2.7 calls them
 * {@code ubv_to_int} and {@code (_ int_to_bv n)}. Z3 and cvc5 answer with the SMT-LIB 2.7 names, whatever they were
 * sent.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public enum BvIntConversionDialect {
	/**
	 * The names of Ultimate's {@link Theory}, which SMTInterpol uses.
	 */
	SMTINTERPOL(BvIntConversionDialect.BV2NAT, BvIntConversionDialect.NAT2BV),
	/**
	 * Z3, CVC4 and cvc5: every version of them knows these names, while the SMT-LIB 2.7 names exist only in recent
	 * versions.
	 */
	Z3_CVC(BvIntConversionDialect.BV2NAT, "int2bv"),
	/**
	 * MathSAT 5.
	 */
	MATHSAT(BvIntConversionDialect.UBV_TO_INT, "to_bv");

	/**
	 * Ultimate's name of the conversion from a bit-vector to its unsigned integer value.
	 */
	public static final String BV2NAT = "bv2nat";
	/**
	 * Ultimate's name of the conversion from an integer to a bit-vector, indexed by the width.
	 */
	public static final String NAT2BV = "nat2bv";

	private static final String UBV_TO_INT = "ubv_to_int";
	private static final String SBV_TO_INT = "sbv_to_int";

	/**
	 * Every name a solver may use for {@code bv2nat}.
	 */
	private static final Set<String> BV2NAT_NAMES = Set.of(BV2NAT, UBV_TO_INT);
	/**
	 * Every name a solver may use for {@code (_ nat2bv n)}.
	 */
	private static final Set<String> NAT2BV_NAMES = Set.of(NAT2BV, "int2bv", "int_to_bv", "to_bv");

	private final String mBv2Nat;
	private final String mNat2Bv;

	BvIntConversionDialect(final String bv2nat, final String nat2bv) {
		mBv2Nat = bv2nat;
		mNat2Bv = nat2bv;
	}

	/**
	 * @return this solver's name of {@code bv2nat}
	 */
	public String getBv2NatName() {
		return mBv2Nat;
	}

	/**
	 * @return this solver's name of {@code nat2bv}, without the index
	 */
	public String getNat2BvName() {
		return mNat2Bv;
	}

	/**
	 * @param name
	 *            the solver's answer to {@code (get-info :name)}
	 * @param solver
	 *            the solver, for the error message
	 * @return the names of the conversions that the solver understands
	 * @throws SMTLIBException
	 *             if the solver is not known to understand the conversions between bit-vectors and integers
	 */
	public static BvIntConversionDialect fromSolverName(final String name, final String solver) {
		final String lower = name.toLowerCase(Locale.ROOT);
		if (lower.equals("smtinterpol")) {
			return SMTINTERPOL;
		}
		if (lower.equals("z3") || lower.startsWith("cvc4") || lower.startsWith("cvc5")) {
			return Z3_CVC;
		}
		if (lower.startsWith("mathsat")) {
			return MATHSAT;
		}
		throw new SMTLIBException(unsupportedMessage(solver, "is called '" + name + "' and"));
	}

	/**
	 * @return the message that {@code solver} cannot do the conversions between bit-vectors and integers
	 */
	static String unsupportedMessage(final String solver, final String why) {
		return solver + " " + why + " is not known to support the conversions between bit-vectors and integers ("
				+ BV2NAT + ", " + NAT2BV + "); they are supported for Z3, cvc5, CVC4, MathSAT and SMTInterpol";
	}

	/**
	 * Builds the term a solver means by a conversion between bit-vectors and integers, in any solver's spelling. The
	 * parser of solver responses calls this before it looks the function up in the theory.
	 *
	 * @param script
	 *            the script whose theory the term is built in
	 * @param name
	 *            the name of the function, without indices
	 * @param indices
	 *            the indices of the function, or null
	 * @param resultSort
	 *            the sort given by {@code as}, or null
	 * @param params
	 *            the arguments
	 * @return the term in Ultimate's names, or null if this is not a conversion between bit-vectors and integers: then
	 *         the caller has to look the function up as usual
	 */
	public static Term toUltimateTerm(final Script script, final String name, final String[] indices,
			final Sort resultSort, final Term[] params) {
		if (resultSort != null || params.length != 1) {
			return null;
		}
		final Theory theory = script.getTheory();
		if (theory == null || !theory.getLogic().isBitVector() || theory.getDeclaredFunctions().containsKey(name)) {
			// a function the user declared under this name is not the conversion
			return null;
		}
		final Term param = params[0];
		final Sort sort = param.getSort().getRealSort();
		if (indices == null && sort.isBitVecSort()) {
			if (BV2NAT_NAMES.contains(name)) {
				return script.term(BV2NAT, param);
			}
			if (SBV_TO_INT.equals(name)) {
				return signedValue(script, param, sort);
			}
		} else if (indices != null && indices.length == 1 && sort.getName().equals("Int")
				&& NAT2BV_NAMES.contains(name)) {
			return script.term(NAT2BV, indices, null, param);
		}
		return null;
	}

	/**
	 * @return the signed value of {@code bitvector} of width n: {@code (- (bv2nat x) (* 2^n (bv2nat ((_ extract n-1
	 *         n-1) x))))}, which needs no bit-vector constant
	 */
	private static Term signedValue(final Script script, final Term bitvector, final Sort sort) {
		final int width = Integer.parseInt(sort.getIndices()[0]);
		final String signBit = Integer.toString(width - 1);
		final Term sign = script.term(BV2NAT,
				script.term("extract", new String[] { signBit, signBit }, null, bitvector));
		return script.term("-", script.term(BV2NAT, bitvector),
				script.term("*", script.numeral(BigInteger.ONE.shiftLeft(width)), sign));
	}
}
