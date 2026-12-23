/*
 * Copyright (C) 2026 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtilsTest Library.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtilsTest Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtilsTest Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtilsTest Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.modelcheckerutils.smt;

import java.io.IOException;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.TermCongruenceRelation;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;
import de.uni_freiburg.informatik.ultimate.util.datastructures.EqualityStatus;

/**
 * Tests for {@link TermCongruenceRelation}.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class TermCongruenceRelationTest {
	private static final String SOLVER_COMMAND = "z3 SMTLIB2_COMPLIANT=true -memory:2024 -smt2 -in";

	private Script mScript;
	private TermCongruenceRelation mRelation;

	@Before
	public void setUp() throws IOException {
		mScript = UltimateMocks.createSolver(SOLVER_COMMAND, LogLevel.INFO);
		mScript.setLogic(Logics.ALL);
		new FunDecl(SmtSortUtils::getIntSort, "i", "j", "k", "x", "y").declareFuns(mScript);
		new FunDecl(QuantifierEliminationTest::getArrayIntIntSort, "a", "b").declareFuns(mScript);
		new FunDecl(TermCongruenceRelationTest::getArrayIntArrayIntIntSort, "c").declareFuns(mScript);
		mRelation = new TermCongruenceRelation();
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	private static de.uni_freiburg.informatik.ultimate.logic.Sort getArrayIntArrayIntIntSort(final Script script) {
		return SmtSortUtils.getArraySort(script, SmtSortUtils.getIntSort(script),
				QuantifierEliminationTest.getArrayIntIntSort(script));
	}

	private Term t(final String term) {
		return TermParseUtils.parseTerm(mScript, term);
	}

	private void add(final String... terms) {
		for (final String term : terms) {
			mRelation.addElement(t(term));
		}
	}

	private void equal(final String term1, final String term2) {
		mRelation.reportEquality(t(term1), t(term2));
	}

	private EqualityStatus status(final String term1, final String term2) {
		return mRelation.getEqualityStatus(t(term1), t(term2));
	}

	@Test
	public void selectsAddedAfterIndexEquality() {
		add("i", "j");
		equal("i", "j");
		add("(select a i)", "(select a j)");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select a i)", "(select a j)"));
	}

	@Test
	public void selectsAddedBeforeIndexEquality() {
		add("(select a i)", "(select a j)");
		Assert.assertEquals(EqualityStatus.UNKNOWN, status("(select a i)", "(select a j)"));
		equal("i", "j");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select a i)", "(select a j)"));
	}

	@Test
	public void arrayEquality() {
		add("(select a i)", "(select b i)");
		equal("a", "b");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select a i)", "(select b i)"));
	}

	@Test
	public void differentArraysStayUnknown() {
		add("(select a i)", "(select b j)");
		equal("i", "j");
		Assert.assertEquals(EqualityStatus.UNKNOWN, status("(select a i)", "(select b j)"));
	}

	@Test
	public void multiDimensional() {
		add("(select (select c i) k)", "(select (select c j) k)");
		equal("i", "j");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select (select c i) k)", "(select (select c j) k)"));
	}

	@Test
	public void selectInIndex() {
		add("(select a (select b x))", "(select a (select b y))");
		equal("x", "y");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select b x)", "(select b y)"));
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select a (select b x))", "(select a (select b y))"));
	}

	@Test
	public void transitiveIndexEquality() {
		add("(select a i)", "(select a k)", "j");
		equal("i", "j");
		Assert.assertEquals(EqualityStatus.UNKNOWN, status("(select a i)", "(select a k)"));
		equal("j", "k");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(select a i)", "(select a k)"));
	}

	@Test
	public void congruenceContradictsDisequality() {
		add("(select a i)", "(select a j)");
		mRelation.reportDisequality(t("(select a i)"), t("(select a j)"));
		equal("i", "j");
		Assert.assertTrue(mRelation.isInconsistent());
	}

	@Test
	public void arithmeticFunction() {
		add("(+ i 1)", "(+ j 1)", "(* 2 (+ i 1))", "(* 2 (+ j 1))");
		equal("i", "j");
		Assert.assertEquals(EqualityStatus.EQUAL, status("(+ i 1)", "(+ j 1)"));
		Assert.assertEquals(EqualityStatus.EQUAL, status("(* 2 (+ i 1))", "(* 2 (+ j 1))"));
	}

	@Test
	public void differentFunctionSymbolsStayUnknown() {
		add("(+ i 1)", "(* i 1)");
		Assert.assertEquals(EqualityStatus.UNKNOWN, status("(+ i 1)", "(* i 1)"));
	}

	@Test
	public void representativeOfCongruentElement() {
		add("(select a i)", "j", "k");
		equal("(select a i)", "k");
		equal("i", "j");
		final Term rep = mRelation.getRepresentativeOfCongruentElement(
				((ApplicationTerm) t("(select a j)")).getFunction(), new Term[] { t("a"), t("j") });
		Assert.assertEquals(mRelation.getRepresentative(t("k")), rep);
		Assert.assertNull(mRelation.getRepresentativeOfCongruentElement(
				((ApplicationTerm) t("(select b j)")).getFunction(), new Term[] { t("b"), t("j") }));
	}

	@Test
	public void distinctLiteralsAreDisequal() {
		add("i", "j", "3", "4");
		equal("i", "3");
		equal("j", "4");
		Assert.assertEquals(EqualityStatus.NOT_EQUAL, status("i", "j"));
		Assert.assertEquals(t("3"), mRelation.getLiteral(t("i")));
	}

	@Test
	public void mergingDistinctLiteralsIsInconsistent() {
		add("i", "3", "4");
		equal("i", "3");
		equal("i", "4");
		Assert.assertTrue(mRelation.isInconsistent());
	}

	@Test
	public void distinctLiteralsViaCongruence() {
		add("(select a i)", "(select a j)", "3", "4");
		equal("(select a i)", "3");
		equal("(select a j)", "4");
		equal("i", "j");
		Assert.assertTrue(mRelation.isInconsistent());
	}

	@Test
	public void numberOfCongruenceMerges() {
		add("(select a i)", "(select a j)", "(select b i)", "(select b j)");
		equal("i", "j");
		Assert.assertEquals(2, mRelation.getNumberOfCongruenceMerges());
		Assert.assertEquals(3, mRelation.getNumberOfMerges());
	}
}
