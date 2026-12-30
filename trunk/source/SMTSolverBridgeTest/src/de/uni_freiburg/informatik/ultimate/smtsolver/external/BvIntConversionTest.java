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
import java.util.Map;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBConstants;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests that the conversions between bit-vectors and integers are understood in the spelling of every solver.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class BvIntConversionTest {

	private Script mScript;
	private Term mX;
	private Term mI;

	@Before
	public void setUp() {
		mScript = new NoopScript();
		declare(mScript);
		mX = mScript.term("x");
		mI = mScript.term("i");
	}

	private static void declare(final Script script) {
		script.setLogic(Logics.ALL);
		script.declareFun("x", Script.EMPTY_SORT_ARRAY, bv8(script));
		script.declareFun("i", Script.EMPTY_SORT_ARRAY, script.sort("Int"));
	}

	private static Sort bv8(final Script script) {
		return script.sort("BitVec", new String[] { "8" });
	}

	private Term parse(final String term) {
		return TermParseUtils.parseTerm(mScript, term);
	}

	private Term bv2nat(final Term bitvector) {
		return mScript.term(BvIntConversionDialect.BV2NAT, bitvector);
	}

	private Term nat2bv8(final Term integer) {
		return mScript.term(BvIntConversionDialect.NAT2BV, new String[] { "8" }, null, integer);
	}

	@Test
	public void readBv2NatInEverySpelling() {
		Assert.assertEquals(bv2nat(mX), parse("(bv2nat x)"));
		Assert.assertEquals(bv2nat(mX), parse("(ubv_to_int x)"));
	}

	@Test
	public void readNat2BvInEverySpelling() {
		Assert.assertEquals(nat2bv8(mI), parse("((_ nat2bv 8) i)"));
		Assert.assertEquals(nat2bv8(mI), parse("((_ int2bv 8) i)"));
		Assert.assertEquals(nat2bv8(mI), parse("((_ int_to_bv 8) i)"));
		Assert.assertEquals(nat2bv8(mI), parse("((_ to_bv 8) i)"));
	}

	@Test
	public void readNested() {
		Assert.assertEquals(nat2bv8(mScript.term("+", bv2nat(mX), mI)),
				parse("((_ int_to_bv 8) (+ (ubv_to_int x) i))"));
	}

	@Test
	public void readSignedValue() {
		Assert.assertEquals(parse("(- (bv2nat x) (* 256 (bv2nat ((_ extract 7 7) x))))"),
				parse("(sbv_to_int x)"));
	}

	@Test(expected = SMTLIBException.class)
	public void rejectIntegerArgumentOfBv2Nat() {
		parse("(ubv_to_int i)");
	}

	@Test(expected = SMTLIBException.class)
	public void rejectBitVectorArgumentOfNat2Bv() {
		parse("((_ int_to_bv 8) x)");
	}

	@Test(expected = SMTLIBException.class)
	public void rejectNat2BvWithoutIndex() {
		parse("(int_to_bv i)");
	}

	@Test
	public void keepDeclaredFunctionOfTheSameName() {
		mScript.declareFun("ubv_to_int", new Sort[] { bv8(mScript) }, mScript.sort("Int"));
		final Term parsed = parse("(ubv_to_int x)");
		Assert.assertEquals("ubv_to_int", ((ApplicationTerm) parsed).getFunction().getName());
		Assert.assertFalse(((ApplicationTerm) parsed).getFunction().isIntern());
	}

	/**
	 * Z3 answers {@code (get-value ((bv2nat x)))} with {@code ((ubv_to_int x) 5)}.
	 */
	@Test
	public void getValueOfBv2NatFromZ3() {
		final Script z3 = UltimateMocks.createZ3Script();
		try {
			declare(z3);
			z3.setOption(SMTLIBConstants.PRODUCE_MODELS, true);
			final Term x = z3.term("x");
			z3.assertTerm(z3.term("=", x, z3.hexadecimal("#x05")));
			Assert.assertEquals(LBool.SAT, z3.checkSat());
			final Term value = z3.term(BvIntConversionDialect.BV2NAT, x);
			final Map<Term, Term> values = z3.getValue(new Term[] { value });
			Assert.assertEquals(z3.numeral(BigInteger.valueOf(5)), values.get(value));
		} finally {
			z3.exit();
		}
	}

	/**
	 * The term that {@code sbv_to_int} is read as has the signed value: -1 for {@code #xff}.
	 */
	@Test
	public void signedValueWithZ3() {
		final Script z3 = UltimateMocks.createZ3Script();
		try {
			declare(z3);
			z3.setOption(SMTLIBConstants.PRODUCE_MODELS, true);
			z3.assertTerm(z3.term("=", z3.term("x"), z3.hexadecimal("#xff")));
			Assert.assertEquals(LBool.SAT, z3.checkSat());
			final Term signed = TermParseUtils.parseTerm(z3, "(sbv_to_int x)");
			final Map<Term, Term> values = z3.getValue(new Term[] { signed });
			Assert.assertEquals(z3.numeral(BigInteger.valueOf(-1)), values.get(signed));
		} finally {
			z3.exit();
		}
	}

	/**
	 * Z3 answers {@code (simplify (= i (bv2nat x)))} with {@code (= i (ubv_to_int x))}.
	 */
	@Test
	public void simplifyBv2NatWithZ3() {
		final Script z3 = UltimateMocks.createZ3Script();
		try {
			declare(z3);
			final Term equality = z3.term("=", z3.term("i"), z3.term(BvIntConversionDialect.BV2NAT, z3.term("x")));
			Assert.assertEquals(equality, z3.simplify(equality));
		} finally {
			z3.exit();
		}
	}
}
