/*
 * Copyright (C) 2017 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2017 University of Freiburg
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
import org.junit.AfterClass;
import org.junit.Before;
import org.junit.BeforeClass;
import org.junit.Test;
import org.junit.experimental.categories.Category;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.StatisticsScript;
import de.uni_freiburg.informatik.ultimate.logic.LoggingScript;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.test.junitextension.categories.NoRegression;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
// These tests are are used for benchmarking and should not run as regression tests.
@Category(NoRegression.class)
public class SimplificationOpportunities20261130MemsafetyBitvector {

	/**
	 * Warning: each test will overwrite the SMT script of the preceding test.
	 */
	private static final boolean WRITE_SMT_SCRIPTS_TO_FILE = false;
	private static final boolean WRITE_BENCHMARK_RESULTS_TO_WORKING_DIRECTORY = false;
	private static final long TEST_TIMEOUT_MILLISECONDS = 60_000;
	private static final LogLevel LOG_LEVEL = LogLevel.INFO;
	// private static final String SOLVER_COMMAND = "cvc4 --incremental --lang smt";
	private static final String SOLVER_COMMAND = "z3 SMTLIB2_COMPLIANT=true -t:12000 -memory:2024 -smt2 -in";
	// private static final String SOLVER_COMMAND = "INTERNAL_SMTINTERPOL:10000";

	private static final SimplificationTechnique SIMPLIFICATION_TECHNIQUE = SimplificationTechnique.SIMPLIFY_DDA2;

	private IUltimateServiceProvider mServices;
	private Script mScript;
	private ManagedScript mMgdScript;
	private ILogger mLogger;
	private static QuantifierEliminationTestCsvWriter mCsvWriter;

	@BeforeClass
	public static void beforeAllTests() {
		mCsvWriter = new QuantifierEliminationTestCsvWriter(
				SimplificationOpportunities20261130MemsafetyBitvector.class.getSimpleName());
	}

	@AfterClass
	public static void afterAllTests() {
		if (WRITE_BENCHMARK_RESULTS_TO_WORKING_DIRECTORY) {
			try {
				mCsvWriter.writeCsv();
			} catch (final IOException e) {
				throw new AssertionError(e);
			}
		}
	}

	@Before
	public void setUp() throws IOException {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LOG_LEVEL);
		mServices.getProgressMonitorService().setDeadline(System.currentTimeMillis() + TEST_TIMEOUT_MILLISECONDS);
		mLogger = mServices.getLoggingService().getLogger("lol");

		final Script solverInstance = new HistoryRecordingScript(UltimateMocks.createSolver(SOLVER_COMMAND, LOG_LEVEL));
		if (WRITE_SMT_SCRIPTS_TO_FILE) {
			mScript = new LoggingScript(solverInstance, "SimplificationTest.smt2", true);
		} else {
			mScript = solverInstance;
		}
		mScript = new StatisticsScript(mScript);

		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
	}

	@After
	public void tearDown() {
		mScript.exit();
		mCsvWriter.reportTestFinished();
	}

	// @formatter:off
	
	@Test
	public void SimplificationOpportunity_101f0ef8_8c91c352_Treesizes_23_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_l2_insert_~list#1.base_BEFORE_CALL_5| (_ BitVec 64)) (v_safe_malloc_~p~0.base_101 (_ BitVec 64))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| v_safe_malloc_~p~0.base_101 (_ bv1 1)) |v_ULTIMATE.start_l2_insert_~list#1.base_BEFORE_CALL_5|))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_l2_insert_~list#1.base_BEFORE_CALL_5|)))) (= (_ bv0 64) v_safe_malloc_~p~0.base_101)))";
		final String expectedResultAsString = "(forall ((|v_ULTIMATE.start_l2_insert_~list#1.base_BEFORE_CALL_5| (_ BitVec 64))) (or (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_l2_insert_~list#1.base_BEFORE_CALL_5|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_l2_insert_~list#1.base_BEFORE_CALL_5|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_106de5f0_3060fe0b_Treesizes_76_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ BitVec 64)) (|ULTIMATE.start_goodB2G_~data~1#1.base| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ bv0 64))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14| (_ bv1 1)) |ULTIMATE.start_goodB2G_~data~1#1.base| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14|))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~data~1#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_goodB2G_~data~1#1.base|)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~data~1#1.base| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14| (_ bv0 1))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9|))))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_old_#valid#1| |#valid|) (exists ((|v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ BitVec 64))) (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1))) (not (= |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9| (_ bv0 64))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~data_0~0#1.base_9|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_10a19e76_5c6922de_Treesizes_25_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "safe_calloc_#t~malloc4.base"),
		};
		final String formulaAsString = "(and (exists ((|v_safe_calloc_#t~malloc4.base_BEFORE_CALL_2| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_2|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_2|))))) (not (= (_ bv0 64) |safe_calloc_#t~malloc4.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |safe_calloc_#t~malloc4.base|))))";
		final String expectedResultAsString = "(and (not (= (_ bv0 64) |safe_calloc_#t~malloc4.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |safe_calloc_#t~malloc4.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_10b0ff00_f4aafa5c_Treesizes_33_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetArea~0#1.offset", "ULTIMATE.start_main_~nondetArea~0#1.base"),
		};
		final String formulaAsString = "(and (or (bvule |ULTIMATE.start_main_~nondetArea~0#1.offset| (bvadd (_ bv1 64) |ULTIMATE.start_main_~nondetArea~0#1.offset|)) (forall ((v_safe_malloc_~p~0.base_27 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_27))))) (forall ((v_safe_malloc_~p~0.base_27 (_ BitVec 64))) (or (forall ((v_ArrVal_145 (_ BitVec 64))) (bvule (bvadd (_ bv1 64) |ULTIMATE.start_main_~nondetArea~0#1.offset|) (select (store |#length| v_safe_malloc_~p~0.base_27 v_ArrVal_145) |ULTIMATE.start_main_~nondetArea~0#1.base|))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_27))))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (_ bv1 64) |ULTIMATE.start_main_~nondetArea~0#1.offset|))) (and (forall ((v_safe_malloc_~p~0.base_23 (_ BitVec 64))) (or (forall ((v_ArrVal_133 (_ BitVec 64))) (bvule .cse0 (select (store |#length| v_safe_malloc_~p~0.base_23 v_ArrVal_133) |ULTIMATE.start_main_~nondetArea~0#1.base|))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_23))))) (or (forall ((v_safe_malloc_~p~0.base_23 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_23)))) (bvule |ULTIMATE.start_main_~nondetArea~0#1.offset| .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_10d67c39_5bea90d_Treesizes_37_21() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_call_cmp_antisymmetry_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_5|) (_ bv18446744073709551615 64)) (_ bv199 64)) (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_5|) (_ bv18446744073709551615 64)) (_ bv0 64)))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (bvugt (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv0 64)) (bvult (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv199 64)))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)))) (and (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (bvugt .cse0 (_ bv0 64)) (bvult .cse0 (_ bv199 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1100e22b_c811cc6c_Treesizes_31_18() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1", "ULTIMATE.start_sll_circular_create_~data#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_circular_create_~last~0#1.offset", "ULTIMATE.start_sll_circular_create_~last~0#1.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.base|)) (exists ((|ULTIMATE.start_sll_circular_create_~new_head~0#1.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~last~0#1.base|))) (= |ULTIMATE.start_sll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|))";
		final String expectedResultAsString = "(and (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~last~0#1.base|))) (= |ULTIMATE.start_sll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_115e90a9_c3d028a4_Treesizes_32_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2G1_~data~0#1.base_57| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G2_~data~1#1.base_45| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_45|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_45|)) (= (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_45| (_ bv0 1)) |#valid|)))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2G1_~data~0#1.base_57| (_ BitVec 64))) (and (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_57|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_11b2ce60_3d685ac9_Treesizes_7_6() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.base"),
		};
		final String formulaAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#s~0#1.base|)))";
		final String expectedResultAsString = "(not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~#s~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_11ccaaaa_e13cc505_Treesizes_136_44() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~j~0#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~#slot~0.base", "~#slot~0.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.base"),
		};
		final String formulaAsString = "(or (and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~j~0#1|)))))) (exists ((|ULTIMATE.start_main_~k~0#1| (_ BitVec 32))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~k~0#1|)))))))) (= (_ bv0 1) (bvadd (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~j~0#1|))))) (_ bv1 1)))) (and (exists ((|ULTIMATE.start_main_~k~0#1| (_ BitVec 32))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~k~0#1|)))))))) (= (_ bv0 1) (bvadd (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~j~0#1|))))) (_ bv1 1))) (exists ((|ULTIMATE.start_new_~p~1#1.base| (_ BitVec 64))) (and (not (= |ULTIMATE.start_new_~p~1#1.base| (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_new_~p~1#1.base|)))))) (and (exists ((|ULTIMATE.start_new_~p~1#1.base| (_ BitVec 64))) (and (not (= |ULTIMATE.start_new_~p~1#1.base| (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_new_~p~1#1.base|))))) (exists ((|ULTIMATE.start_main_~k~0#1| (_ BitVec 32))) (and (= (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~j~0#1|)) (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~k~0#1|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~k~0#1|)))))))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#1.base| |~#slot~0.base|) (bvadd |~#slot~0.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~j~0#1|)))))) (and (= (_ bv0 1) (bvadd (select |#valid| .cse0) (_ bv1 1))) (or (not (= (_ bv0 64) .cse0)) (exists ((|ULTIMATE.start_new_~p~1#1.base| (_ BitVec 64))) (and (not (= |ULTIMATE.start_new_~p~1#1.base| (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_new_~p~1#1.base|))))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1224e5a_5afa61b5_Treesizes_4_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "strlen_rec_#t~mem2"),
		};
		final String formulaAsString = "(= (_ bv0 32) ((_ sign_extend 24) |strlen_rec_#t~mem2|))";
		final String expectedResultAsString = "(= (_ bv0 8) |strlen_rec_#t~mem2|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_122f91dd_7e481418_Treesizes_30_30() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset", "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base"),
		};
		final String formulaAsString = "(and (forall ((|ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1| (_ BitVec 32))) (or (bvule (bvadd |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset| ((_ zero_extend 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1|)) (bvadd (_ bv1 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset| ((_ zero_extend 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1|))) (bvule |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1|))) (forall ((v_prenex_2 (_ BitVec 32))) (or (bvule (bvadd ((_ zero_extend 32) v_prenex_2) (_ bv1 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset|) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|)) (bvule |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1| v_prenex_2))))";
		final String expectedResultAsString = "(and (forall ((|ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1| (_ BitVec 32))) (or (let ((.cse0 ((_ zero_extend 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1|))) (bvule (bvadd |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset| .cse0) (bvadd (_ bv1 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset| .cse0))) (bvule |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~1#1|))) (forall ((v_prenex_1 (_ BitVec 32))) (or (bvule (bvadd (_ bv1 64) ((_ zero_extend 32) v_prenex_1) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset|) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|)) (bvule |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1| v_prenex_1))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_129c8f9b_21b54f1b_Treesizes_95_43() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base", "ULTIMATE.start_dll_update_at_#t~mem10#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_update_at_#t~mem10#1.base|) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (= (_ bv20 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (forall ((v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv4 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_update_at_#t~mem10#1.base| v_ArrVal_1542) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))) (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_update_at_#t~mem10#1.base| v_ArrVal_1542) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (forall ((v_ArrVal_1543 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_update_at_#t~mem10#1.base| v_ArrVal_1542) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_update_at_#t~mem10#1.base| v_ArrVal_1543) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (= .cse0 |ULTIMATE.start_dll_update_at_#t~mem10#1.base|) (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= (_ bv20 64) (select |#length| .cse0)) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_12de4500_2d141983_Treesizes_88_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_create_~dll~0#1.base", "ULTIMATE.start_create_~now~0#1.offset", "ULTIMATE.start_create_~now~0#1.base", "ULTIMATE.start_create_~dll~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv4 64))) (= |ULTIMATE.start_create_~now~0#1.base| |ULTIMATE.start_create_~dll~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv12 64))) (= (_ bv0 64) |ULTIMATE.start_create_~now~0#1.offset|) (forall ((v_ArrVal_438 (_ BitVec 64)) (v_DerPreprocessor_2 (_ BitVec 64))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~now~0#1.base| (store (store (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~now~0#1.base|) |ULTIMATE.start_create_~now~0#1.offset| v_DerPreprocessor_2) (bvadd (_ bv20 64) |ULTIMATE.start_create_~now~0#1.offset|) v_ArrVal_438)) |ULTIMATE.start_create_~dll~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_create_~dll~0#1.offset|)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv4 64))) (forall ((v_ArrVal_439 (Array (_ BitVec 64) (_ BitVec 64)))) (or (not (= v_ArrVal_439 (store (store (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~now~0#1.base|) |ULTIMATE.start_create_~now~0#1.offset| (select v_ArrVal_439 |ULTIMATE.start_create_~now~0#1.offset|)) (bvadd (_ bv20 64) |ULTIMATE.start_create_~now~0#1.offset|) (select v_ArrVal_439 (bvadd (_ bv20 64) |ULTIMATE.start_create_~now~0#1.offset|))))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~now~0#1.base| v_ArrVal_439) |ULTIMATE.start_create_~dll~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_create_~dll~0#1.offset|))))) (= (_ bv0 64) |ULTIMATE.start_create_~dll~0#1.offset|))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv4 64))) (= |ULTIMATE.start_create_~now~0#1.base| |ULTIMATE.start_create_~dll~0#1.base|) (= (_ bv0 64) (select .cse0 (_ bv12 64))) (= (_ bv0 64) |ULTIMATE.start_create_~now~0#1.offset|) (= (_ bv0 64) (select .cse0 (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_create_~dll~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_12de4500_365eeafb_Treesizes_80_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_create_~dll~0#1.base", "ULTIMATE.start_create_~now~0#1.offset", "ULTIMATE.start_create_~now~0#1.base", "ULTIMATE.start_create_~dll~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv4 64))) (= |ULTIMATE.start_create_~now~0#1.base| |ULTIMATE.start_create_~dll~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv12 64))) (forall ((v_ArrVal_438 (_ BitVec 64))) (= (select (select (store |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~now~0#1.base| (store (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~now~0#1.base|) (bvadd (_ bv20 64) |ULTIMATE.start_create_~now~0#1.offset|) v_ArrVal_438)) |ULTIMATE.start_create_~dll~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_create_~dll~0#1.offset|)) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_create_~now~0#1.offset|) (forall ((v_ArrVal_439 (Array (_ BitVec 64) (_ BitVec 64)))) (or (not (= v_ArrVal_439 (store (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~now~0#1.base|) (bvadd (_ bv20 64) |ULTIMATE.start_create_~now~0#1.offset|) (select v_ArrVal_439 (bvadd (_ bv20 64) |ULTIMATE.start_create_~now~0#1.offset|))))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~now~0#1.base| v_ArrVal_439) |ULTIMATE.start_create_~dll~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_create_~dll~0#1.offset|))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_create_~dll~0#1.offset|))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~dll~0#1.base|) (_ bv4 64))) (= |ULTIMATE.start_create_~now~0#1.base| |ULTIMATE.start_create_~dll~0#1.base|) (= (_ bv0 64) (select .cse0 (_ bv12 64))) (= (_ bv0 64) |ULTIMATE.start_create_~now~0#1.offset|) (= (_ bv0 64) (select .cse0 (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_create_~dll~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_135091f_2d3a8538_Treesizes_112_36() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (forall ((v_ArrVal_1543 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))) (select |#length| (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1543) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))))) (forall ((v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv4 64) (select (select (store |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))) (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64)))))) (= (_ bv20 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= (_ bv20 64) (select |#length| .cse0)) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_138c2a95_6e60f126_Treesizes_97_88() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_test_fun_#t~malloc4#1.base", "ULTIMATE.start_test_fun_#t~malloc5#1.base", "ULTIMATE.start_test_fun_#t~malloc2#1.base", "ULTIMATE.start_test_fun_#t~malloc3#1.base"),
		};
		final String formulaAsString = "(and (or (and (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|) (exists ((v_ArrVal_255 (_ BitVec 1))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_255) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (= (_ bv0 1) (select .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (let ((.cse2 (store .cse0 |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1))) (.cse1 (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (or (and (= (store (store (store .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse1) |#valid|) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select .cse2 |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (and (= (store .cse2 |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse1) |#valid|) (exists ((v_ArrVal_255 (_ BitVec 1))) (= (_ bv0 1) (select (store (store .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_255) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_13d09ae1_5f94cfa6_Treesizes_36_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_call_cmp_antisymmetry_~i~1#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base"),
		};
		final String formulaAsString = "(and (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv0 64)) (= (bvadd (_ bv1 64) |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1|) (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv199 64)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_36| (_ BitVec 64))) (and (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_36|) (_ bv18446744073709551615 64)) (_ bv0 64)) (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_36|) (_ bv18446744073709551615 64)) (_ bv199 64)))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~1#1|))";
		final String expectedResultAsString = "(and (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv0 64)) (= (bvadd (_ bv1 64) |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1|) (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv199 64)) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~1#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1429edd1_8cd2eb4d_Treesizes_58_52() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrcat_~s~0#1.offset", "ULTIMATE.start_cstrcat_~s~0#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~length2~0#1_23| (_ BitVec 32)) (|v_ULTIMATE.start_main_~length3~0#1_16| (_ BitVec 32))) (and (= ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_23| (_ bv4294967295 32))) (bvadd (_ bv2 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|)) (not (bvslt (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_16|) |v_ULTIMATE.start_main_~length2~0#1_23|) (_ bv1 32))) (not (= ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_23| (_ bv4294967295 32))) ((_ sign_extend 32) (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_16|) |v_ULTIMATE.start_main_~length2~0#1_23|)))) (= (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|) ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_23|)) (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_23| (_ bv2 32))) (not (= (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) ((_ sign_extend 32) (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_16|) |v_ULTIMATE.start_main_~length2~0#1_23|)))) (not (bvslt |v_ULTIMATE.start_main_~length3~0#1_16| (_ bv1 32))))) (bvule |ULTIMATE.start_cstrcat_~s~0#1.offset| (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|)))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~length2~0#1_23| (_ BitVec 32)) (|v_ULTIMATE.start_main_~length3~0#1_16| (_ BitVec 32))) (let ((.cse1 (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_16|) |v_ULTIMATE.start_main_~length2~0#1_23|))) (let ((.cse0 ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_23| (_ bv4294967295 32)))) (.cse2 ((_ sign_extend 32) .cse1))) (and (= .cse0 (bvadd (_ bv2 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|)) (not (bvslt .cse1 (_ bv1 32))) (not (= .cse0 .cse2)) (= (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|) ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_23|)) (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_23| (_ bv2 32))) (not (= (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) .cse2)) (not (bvslt |v_ULTIMATE.start_main_~length3~0#1_16| (_ bv1 32)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1453667f_e2a28769_Treesizes_16_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_7| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_7|)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6| (_ bv0 32))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_147de41c_4b9903fd_Treesizes_17_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_create_#t~ret5#1.base_34| (_ BitVec 64))) (or (= (_ bv0 64) |v_ULTIMATE.start_create_#t~ret5#1.base_34|) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_create_#t~ret5#1.base_34|))) (= |ULTIMATE.start_main_old_#valid#1| (store |#valid| |v_ULTIMATE.start_create_#t~ret5#1.base_34| (_ bv0 1)))))";
		final String expectedResultAsString = "(forall ((|v_ULTIMATE.start_create_#t~ret5#1.base_30| (_ BitVec 64))) (or (= (store |#valid| |v_ULTIMATE.start_create_#t~ret5#1.base_30| (_ bv0 1)) |ULTIMATE.start_main_old_#valid#1|) (= (_ bv0 64) |v_ULTIMATE.start_create_#t~ret5#1.base_30|) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_create_#t~ret5#1.base_30|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1498af43_5708e4a0_Treesizes_28_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_dll_circular_create_~data#1", "ULTIMATE.start_main_~data_init~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~last~0#1.base|)) (exists ((|ULTIMATE.start_dll_circular_create_~head~0#1.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))))))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~last~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_14c1b130_16c9c413_Treesizes_38_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrncat_~s~0#1.base", "ULTIMATE.start_cstrncat_~s~0#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_cstrncat_~s~0#1.offset|) (bvule (_ bv1 64) (select |#length| |ULTIMATE.start_cstrncat_~s~0#1.base|)) (exists ((|v_ULTIMATE.start_main_~length1~0#1_15| (_ BitVec 32))) (and (not (bvslt (_ bv0 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_15| (_ bv4294967294 32)))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_15|) (select |#length| |ULTIMATE.start_cstrncat_~s~0#1.base|)) (bvule ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_15| (_ bv4294967294 32))) (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_15| (_ bv4294967294 32))))) (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_15| (_ bv1 32))))))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_cstrncat_~s~0#1.offset|) (exists ((|v_ULTIMATE.start_main_~length1~0#1_15| (_ BitVec 32))) (let ((.cse0 (bvadd |v_ULTIMATE.start_main_~length1~0#1_15| (_ bv4294967294 32)))) (and (not (bvslt (_ bv0 32) .cse0)) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_15|) (select |#length| |ULTIMATE.start_cstrncat_~s~0#1.base|)) (let ((.cse1 ((_ sign_extend 32) .cse0))) (bvule .cse1 (bvadd (_ bv1 64) .cse1))) (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_15| (_ bv1 32)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_152d5ceb_329e8fbb_Treesizes_12_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetString2~0#1.base", "ULTIMATE.start_main_~nondetString1~0#1.offset", "ULTIMATE.start_main_~nondetString1~0#1.base"),
		};
		final String formulaAsString = "(forall ((v_ArrVal_359 (Array (_ BitVec 64) (_ BitVec 32)))) (= (_ bv0 8) ((_ extract 7 0) (select (select (store |#memory_int#0| |ULTIMATE.start_main_~nondetString2~0#1.base| v_ArrVal_359) |ULTIMATE.start_main_~nondetString1~0#1.base|) |ULTIMATE.start_main_~nondetString1~0#1.offset|))))";
		final String expectedResultAsString = "(forall ((v_ArrVal_347 (Array (_ BitVec 64) (_ BitVec 32)))) (= (_ bv0 8) ((_ extract 7 0) (select (select (store |#memory_int#0| |ULTIMATE.start_main_~nondetString2~0#1.base| v_ArrVal_347) |ULTIMATE.start_main_~nondetString1~0#1.base|) |ULTIMATE.start_main_~nondetString1~0#1.offset|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_157aeb4b_1a30628_Treesizes_15_9() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#hdr~0#1.base", "ULTIMATE.start_main_~#hdr~0#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#hdr~0#1.offset|) (= (_ bv36 64) (select |#length| |ULTIMATE.start_main_~#hdr~0#1.base|)) (exists ((|v_ULTIMATE.start_main_~#hdr~0#1.base_BEFORE_CALL_7| (_ BitVec 64))) (= (_ bv36 64) (select |#length| |v_ULTIMATE.start_main_~#hdr~0#1.base_BEFORE_CALL_7|))))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#hdr~0#1.offset|) (= (_ bv36 64) (select |#length| |ULTIMATE.start_main_~#hdr~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_15da2e07_c2940c06_Treesizes_25_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_probe_19_~a#1.base", "ULTIMATE.start_f19_~a#1.base", "ULTIMATE.start_f19_~a#1.offset", "ULTIMATE.start_probe_19_~a#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_probe_19_~a#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_probe_19_~a#1.offset|) (= (_ bv0 64) |ULTIMATE.start_f19_~a#1.offset|) (= |ULTIMATE.start_f19_~a#1.base| |ULTIMATE.start_probe_19_~a#1.base|) (exists ((|v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_6| (_ BitVec 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_6|) (_ bv8 64)))))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_probe_19_~a#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_probe_19_~a#1.offset|) (= (_ bv0 64) |ULTIMATE.start_f19_~a#1.offset|) (= |ULTIMATE.start_f19_~a#1.base| |ULTIMATE.start_probe_19_~a#1.base|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_16536c21_a9fc0e32_Treesizes_52_52() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~2#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#b~0#1.offset", "ULTIMATE.start_main_~#b~0#1.base"),
		};
		final String formulaAsString = "(and (or (bvule (bvadd (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~i~2#1| (_ bv1 32)))) |ULTIMATE.start_main_~#b~0#1.offset|) (bvadd (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~i~2#1| (_ bv1 32)))) (_ bv4 64) |ULTIMATE.start_main_~#b~0#1.offset|)) (forall ((|v_ULTIMATE.start_foo_~#a~0#1.base_42| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_foo_~#a~0#1.base_42|))))) (forall ((|v_ULTIMATE.start_foo_~#a~0#1.base_42| (_ BitVec 64))) (or (forall ((v_ArrVal_160 (_ BitVec 64))) (bvule (bvadd (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~i~2#1| (_ bv1 32)))) (_ bv4 64) |ULTIMATE.start_main_~#b~0#1.offset|) (select (store |#length| |v_ULTIMATE.start_foo_~#a~0#1.base_42| v_ArrVal_160) |ULTIMATE.start_main_~#b~0#1.base|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_foo_~#a~0#1.base_42|))))))";
		final String expectedResultAsString = "(let ((.cse1 (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~i~2#1| (_ bv1 32)))))) (let ((.cse0 (bvadd .cse1 (_ bv4 64) |ULTIMATE.start_main_~#b~0#1.offset|))) (and (forall ((|v_ULTIMATE.start_foo_~#a~0#1.base_40| (_ BitVec 64))) (or (forall ((v_ArrVal_161 (_ BitVec 64))) (bvule .cse0 (select (store |#length| |v_ULTIMATE.start_foo_~#a~0#1.base_40| v_ArrVal_161) |ULTIMATE.start_main_~#b~0#1.base|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_foo_~#a~0#1.base_40|))))) (or (forall ((|v_ULTIMATE.start_foo_~#a~0#1.base_40| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_foo_~#a~0#1.base_40|)))) (bvule (bvadd .cse1 |ULTIMATE.start_main_~#b~0#1.offset|) .cse0)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1910beda_489a386a_Treesizes_34_34() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "node_create_~temp~0#1.offset", "node_create_~temp~0#1.base", "#StackHeapBarrier"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |node_create_~temp~0#1.offset|) (or (= |#valid| (store |old(#valid)| |node_create_~temp~0#1.base| (select |#valid| |node_create_~temp~0#1.base|))) (= (_ bv0 64) |node_create_~temp~0#1.base|)) (not (= (_ bv0 64) (bvadd (_ bv1 64) |#StackHeapBarrier|))) (exists ((|v_node_create_~temp~0#1.base_21| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_node_create_~temp~0#1.base_21|)) (bvult |v_node_create_~temp~0#1.base_21| |#StackHeapBarrier|))) (bvult |node_create_~temp~0#1.base| |#StackHeapBarrier|))";
		final String expectedResultAsString = "(and (exists ((|v_node_create_~temp~0#1.base_19| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_node_create_~temp~0#1.base_19|)) (bvult |v_node_create_~temp~0#1.base_19| |#StackHeapBarrier|))) (= (_ bv0 64) |node_create_~temp~0#1.offset|) (or (= |#valid| (store |old(#valid)| |node_create_~temp~0#1.base| (select |#valid| |node_create_~temp~0#1.base|))) (= (_ bv0 64) |node_create_~temp~0#1.base|)) (not (= (_ bv0 64) (bvadd (_ bv1 64) |#StackHeapBarrier|))) (bvult |node_create_~temp~0#1.base| |#StackHeapBarrier|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_19e3c0f8_9bcf2314_Treesizes_24_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#buffer~1#1.base_18| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#buffer~1#1.base_18|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#buffer~1#1.base_18| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14| (_ BitVec 64))) (and (= (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#buffer_0~0#1.base_14|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1a4d4fa7_2b5ed2d8_Treesizes_34_18() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~x~0#1.base", "ULTIMATE.start_main_~x~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~x~0#1.offset|) (exists ((|v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_4| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_4|) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_4|) (_ bv8 64))))) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (_ bv8 64)) (_ bv0 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~x~0#1.offset|) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (_ bv8 64)) (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1ae2a2f1_bb07f28_Treesizes_88_88() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~k~0#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~#slot~0.base", "~#slot~0.offset"),
		};
		final String formulaAsString = "(and (or (bvule (bvadd (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv4 32)))) |~#slot~0.offset|) (bvadd (_ bv8 64) (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv4 32)))) |~#slot~0.offset|)) (forall ((v_ArrVal_1030 (_ BitVec 64)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_62| (_ BitVec 64))) (or (not (bvule (bvadd (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv3 32)))) (_ bv8 64) |~#slot~0.offset|) (select (store |#length| |v_ULTIMATE.start_safe_malloc_#res#1.base_62| v_ArrVal_1030) |~#slot~0.base|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_62|)))))) (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_62| (_ BitVec 64))) (or (forall ((v_ArrVal_1030 (_ BitVec 64))) (or (not (bvule (bvadd (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv3 32)))) (_ bv8 64) |~#slot~0.offset|) (select (store |#length| |v_ULTIMATE.start_safe_malloc_#res#1.base_62| v_ArrVal_1030) |~#slot~0.base|))) (bvule (bvadd (_ bv8 64) (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv4 32)))) |~#slot~0.offset|) (select (store |#length| |v_ULTIMATE.start_safe_malloc_#res#1.base_62| v_ArrVal_1030) |~#slot~0.base|)))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_62|))))))";
		final String expectedResultAsString = "(let ((.cse0 (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv4 32)))))) (let ((.cse1 (bvadd (_ bv8 64) .cse0 |~#slot~0.offset|)) (.cse2 (bvadd (bvmul (_ bv8 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~k~0#1| (_ bv3 32)))) (_ bv8 64) |~#slot~0.offset|))) (and (or (bvule (bvadd .cse0 |~#slot~0.offset|) .cse1) (forall ((v_ArrVal_1036 (_ BitVec 64)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_56| (_ BitVec 64))) (or (not (bvule .cse2 (select (store |#length| |v_ULTIMATE.start_safe_malloc_#res#1.base_56| v_ArrVal_1036) |~#slot~0.base|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_56|)))))) (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_56| (_ BitVec 64))) (or (forall ((v_ArrVal_1036 (_ BitVec 64))) (let ((.cse3 (select (store |#length| |v_ULTIMATE.start_safe_malloc_#res#1.base_56| v_ArrVal_1036) |~#slot~0.base|))) (or (bvule .cse1 .cse3) (not (bvule .cse2 .cse3))))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_56|))))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1ae6afe3_bff3830_Treesizes_15_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~end~0#1.base"),
		};
		final String formulaAsString = "(forall ((v_safe_malloc_~p~0.base_35 (_ BitVec 64))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| v_safe_malloc_~p~0.base_35 (_ bv1 1)) |ULTIMATE.start_main_~end~0#1.base|))) (= (_ bv0 64) v_safe_malloc_~p~0.base_35)))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~end~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1b0c6f1b_c767a876_Treesizes_46_46() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~3#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~argv~0#1.base", "ULTIMATE.start_main_~argv~0#1.offset"),
		};
		final String formulaAsString = "(and (or (forall ((v_safe_malloc_~p~0.base_63 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_63)))) (bvule (bvadd |ULTIMATE.start_main_~argv~0#1.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~i~3#1|))) (bvadd (_ bv8 64) |ULTIMATE.start_main_~argv~0#1.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~i~3#1|))))) (forall ((v_safe_malloc_~p~0.base_63 (_ BitVec 64))) (or (forall ((v_ArrVal_1073 (_ BitVec 64))) (bvule (bvadd (_ bv8 64) |ULTIMATE.start_main_~argv~0#1.offset| (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~i~3#1|))) (select (store |#length| v_safe_malloc_~p~0.base_63 v_ArrVal_1073) |ULTIMATE.start_main_~argv~0#1.base|))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_63))))))";
		final String expectedResultAsString = "(let ((.cse1 (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_main_~i~3#1|)))) (let ((.cse0 (bvadd (_ bv8 64) |ULTIMATE.start_main_~argv~0#1.offset| .cse1))) (and (forall ((v_safe_malloc_~p~0.base_58 (_ BitVec 64))) (or (forall ((v_ArrVal_986 (_ BitVec 64))) (bvule .cse0 (select (store |#length| v_safe_malloc_~p~0.base_58 v_ArrVal_986) |ULTIMATE.start_main_~argv~0#1.base|))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_58))))) (or (bvule (bvadd |ULTIMATE.start_main_~argv~0#1.offset| .cse1) .cse0) (forall ((v_safe_malloc_~p~0.base_58 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_58))))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1b1fc58_8eaa812e_Treesizes_31_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_append_~pointerToList#1.base", "ULTIMATE.start_append_~pointerToList#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_append_~pointerToList#1.base|) |ULTIMATE.start_append_~pointerToList#1.offset|)) (exists ((|v_ULTIMATE.start_append_~pointerToList#1.base_BEFORE_CALL_3| (_ BitVec 64)) (|v_ULTIMATE.start_append_~pointerToList#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_append_~pointerToList#1.base_BEFORE_CALL_3|) |v_ULTIMATE.start_append_~pointerToList#1.offset_BEFORE_CALL_2|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_append_~pointerToList#1.base_BEFORE_CALL_3|) |v_ULTIMATE.start_append_~pointerToList#1.offset_BEFORE_CALL_2|)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_append_~pointerToList#1.base|) |ULTIMATE.start_append_~pointerToList#1.offset|)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_append_~pointerToList#1.base|) |ULTIMATE.start_append_~pointerToList#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_append_~pointerToList#1.base|) |ULTIMATE.start_append_~pointerToList#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1bc2557e_d0342aab_Treesizes_74_63() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_new_~p~1#1.base"),
		};
		final String formulaAsString = "(and (or (forall ((|~#c~0.base| (_ BitVec 64))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))))) (forall ((v_arrayElimCell_30 (_ BitVec 64)) (v_ArrVal_1199 (_ BitVec 1)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| v_ArrVal_1199) |ULTIMATE.start_new_~p~1#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| v_ArrVal_1199) v_arrayElimCell_30)))))) (forall ((|~#c~0.base| (_ BitVec 64))) (or (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (forall ((v_ArrVal_1199 (_ BitVec 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| v_ArrVal_1199) |ULTIMATE.start_new_~p~1#1.base|)))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|)))))))";
		final String expectedResultAsString = "(or (and (forall ((v_arrayElimCell_30 (_ BitVec 64)) (v_ArrVal_1199 (_ BitVec 1)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (let ((.cse0 (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| v_ArrVal_1199))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|) (= (_ bv0 1) (bvadd (_ bv1 1) (select .cse0 |ULTIMATE.start_new_~p~1#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select .cse0 v_arrayElimCell_30)))))) (forall ((v_ArrVal_1199 (_ BitVec 1)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| v_ArrVal_1199) |ULTIMATE.start_new_~p~1#1.base|)))))) (forall ((|~#c~0.base| (_ BitVec 64))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1bd646f_b5a87543_Treesizes_24_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_#t~mem6#1.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_#t~mem6#1.base|)) (forall ((v_ArrVal_420 (Array (_ BitVec 64) (_ BitVec 32)))) (not (= (select (select (store |#memory_int#2| |ULTIMATE.start_main_#t~mem6#1.base| v_ArrVal_420) |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|) (_ bv3 32)))) (= (select (select |#memory_int#2| |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|) (_ bv1 32)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_#t~mem6#1.base|)) (= (select (select |#memory_int#2| |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|) (_ bv1 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1bf5e94f_c45c3140_Treesizes_23_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~list~0#1.offset", "ULTIMATE.start_main_~end~0#1.base", "ULTIMATE.start_main_~list~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~end~0#1.base|)) (= (_ bv1 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (exists ((|v_ULTIMATE.start_main_~end~0#1.base_BEFORE_CALL_11| (_ BitVec 64))) (= (_ bv1 32) (select (select |#memory_int#2| |v_ULTIMATE.start_main_~end~0#1.base_BEFORE_CALL_11|) (_ bv8 64)))) (= (_ bv0 64) |ULTIMATE.start_main_~list~0#1.offset|))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~end~0#1.base|)) (= (_ bv1 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~list~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1bfb7622_23e7d076_Treesizes_23_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base"),
		};
		final String formulaAsString = "(and (forall ((v_ArrVal_334 (Array (_ BitVec 64) (_ BitVec 32)))) (= (_ bv1 32) (select (select (store |#memory_int#2| |ULTIMATE.start_main_~p~0#1.base| v_ArrVal_334) |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|))) (= (select (select |#memory_int#2| |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|) (_ bv1 32)) (not (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|)))";
		final String expectedResultAsString = "(and (= (select (select |#memory_int#2| |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|) (_ bv1 32)) (not (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1c238f55_7d6e5c50_Treesizes_26_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_probe_19_~a#1.base", "ULTIMATE.start_f19_~a#1.base", "ULTIMATE.start_f19_~a#1.offset", "ULTIMATE.start_probe_19_~a#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_probe_19_~a#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_probe_19_~a#1.offset|))) (exists ((|v_ULTIMATE.start_f19_~a#1.offset_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_5| (_ BitVec 64))) (= (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_5|) (bvadd (_ bv8 64) |v_ULTIMATE.start_f19_~a#1.offset_BEFORE_CALL_2|)) (_ bv0 64))) (= |ULTIMATE.start_f19_~a#1.base| |ULTIMATE.start_probe_19_~a#1.base|) (= |ULTIMATE.start_f19_~a#1.offset| |ULTIMATE.start_probe_19_~a#1.offset|))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_probe_19_~a#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_probe_19_~a#1.offset|))) (= |ULTIMATE.start_f19_~a#1.base| |ULTIMATE.start_probe_19_~a#1.base|) (= |ULTIMATE.start_f19_~a#1.offset| |ULTIMATE.start_probe_19_~a#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1c30f8d3_57363375_Treesizes_30_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_getRandomString_~stringSize~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_getRandomString_~randomString~1#1.base", "ULTIMATE.start_getRandomString_~randomString~1#1.offset"),
		};
		final String formulaAsString = "(and (not (bvslt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv0 32))) (= (_ bv0 64) |ULTIMATE.start_getRandomString_~randomString~1#1.offset|) (not (bvslt (_ bv0 32) |ULTIMATE.start_getRandomString_~stringSize~0#1|)) (exists ((|v_safe_calloc_#t~malloc4.base_BEFORE_CALL_3| (_ BitVec 64)) (|v_safe_calloc_#in~size_BEFORE_CALL_2| (_ BitVec 32)) (|v_safe_calloc_#in~num_BEFORE_CALL_2| (_ BitVec 32))) (= (select |#length| |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_3|) (bvmul ((_ zero_extend 32) |v_safe_calloc_#in~size_BEFORE_CALL_2|) ((_ zero_extend 32) |v_safe_calloc_#in~num_BEFORE_CALL_2|)))) (= ((_ zero_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_getRandomString_~stringSize~0#1|)) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|)))";
		final String expectedResultAsString = "(and (not (bvslt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv0 32))) (= (_ bv0 64) |ULTIMATE.start_getRandomString_~randomString~1#1.offset|) (not (bvslt (_ bv0 32) |ULTIMATE.start_getRandomString_~stringSize~0#1|)) (= ((_ zero_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_getRandomString_~stringSize~0#1|)) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1c82cbe6_1cbfe1f3_Treesizes_28_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodG2B2_#t~malloc77#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1)) |v_ULTIMATE.start_goodG2B2_#t~malloc77#1.base_8|)) (= (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1)) |v_ULTIMATE.start_goodG2B2_#t~malloc77#1.base_8| (_ bv0 1)) |#valid|) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ BitVec 64))) (and (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1c82cbe6_1ebbc43c_Treesizes_46_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodG2B1_#t~malloc76#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G2_~data~1#1.base_36| (_ BitVec 64))) (and (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_36| (_ bv0 1)) |v_ULTIMATE.start_goodG2B1_#t~malloc76#1.base_8| (_ bv0 1))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_36|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_36| (_ bv0 1)) |v_ULTIMATE.start_goodG2B1_#t~malloc76#1.base_8|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_36|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ BitVec 64))) (and (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51| (_ bv0 1))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_51|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1cb0f6a3_21276061_Treesizes_37_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#l~0#1.offset", "ULTIMATE.start_main_~new~0#1.offset", "ULTIMATE.start_main_~new~0#1.base", "ULTIMATE.start_main_~#l~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (or (= |ULTIMATE.start_main_~#l~0#1.base| |ULTIMATE.start_main_~new~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64)))) (exists ((|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|))) (= (_ bv0 64) |ULTIMATE.start_main_~#l~0#1.offset|) (or (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64))) (= |ULTIMATE.start_main_~#l~0#1.base| |ULTIMATE.start_main_~new~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.offset|))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64))) (exists ((|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_main_~#l~0#1.offset|) (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1d3e233_2543fca8_Treesizes_45_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_call_cmp_antisymmetry_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (bvult (_ bv2 64) (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64))) (bvult (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv199 64)) (= (_ bv2 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (bvult (_ bv2 64) (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22|) (_ bv18446744073709551615 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22|)) (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22|) (_ bv18446744073709551615 64)) (_ bv199 64)))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)))) (and (not (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (bvult (_ bv2 64) .cse0) (bvult .cse0 (_ bv199 64)) (= (_ bv2 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1d57922a_62fc17c7_Treesizes_21_21() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~length1~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetString1~0#1.base"),
		};
		final String formulaAsString = "(and (or (forall ((|v_ULTIMATE.start_main_#t~ret217#1.base_44| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret217#1.base_44|)))) (= (_ bv0 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))))) (not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~nondetString1~0#1.base|))))";
		final String expectedResultAsString = "(and (or (forall ((|v_ULTIMATE.start_main_#t~ret217#1.base_41| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret217#1.base_41|)))) (= (_ bv0 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))))) (not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~nondetString1~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1d8da6be_f125ef62_Treesizes_13_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_4| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_4|))) (not (= (_ bv0 64) |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_4|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_3| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_3|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_3|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1db14985_f899ecfe_Treesizes_28_23() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrlen_~s~0#1.base", "ULTIMATE.start_cstrlen_~s~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_main_~length1~0#1| (_ BitVec 32))) (and (bvslt (_ bv3 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))) (= ((_ sign_extend 32) |ULTIMATE.start_main_~length1~0#1|) (select |#length| |ULTIMATE.start_cstrlen_~s~0#1.base|)) (not (bvslt (_ bv4 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32)))))) (bvule (_ bv4 64) (select |#length| |ULTIMATE.start_cstrlen_~s~0#1.base|)) (= (_ bv3 64) |ULTIMATE.start_cstrlen_~s~0#1.offset|))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_main_~length1~0#1| (_ BitVec 32))) (let ((.cse0 (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32)))) (and (bvslt (_ bv3 32) .cse0) (= ((_ sign_extend 32) |ULTIMATE.start_main_~length1~0#1|) (select |#length| |ULTIMATE.start_cstrlen_~s~0#1.base|)) (not (bvslt (_ bv4 32) .cse0))))) (= (_ bv3 64) |ULTIMATE.start_cstrlen_~s~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1de5e100_85362e3c_Treesizes_64_39() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~list~0#1.offset", "ULTIMATE.start_main_~list~0#1.base", "ULTIMATE.start_main_~list2~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5| (_ BitVec 64)) (|v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7|) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7|) (bvadd |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5| (_ bv8 64)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7|) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5|)))) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|))) (and (= (_ bv0 64) (select .cse0 |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 64) (select .cse0 (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1de7919e_8db76bd1_Treesizes_8_8() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_17| (_ BitVec 64))) (= (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_17|) (_ bv8 64)) (_ bv0 64)))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_16| (_ BitVec 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_f19_~a#1.base_BEFORE_CALL_16|) (_ bv8 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_1e22d074_eedb70e4_Treesizes_38_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2BSink_~#buffer~0#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10| (_ bv0 1)) |v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18| (_ bv0 1)) |v_ULTIMATE.start_goodG2BSink_~#buffer~0#1.base_17|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10| (_ bv0 1)) |v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10| (_ bv0 1)) |v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18| (_ bv0 1)) |v_ULTIMATE.start_goodG2BSink_~#buffer~0#1.base_17| (_ bv0 1)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10| (_ BitVec 64))) (let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10| (_ bv0 1)))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_10|)) (= |#valid| (store .cse0 |v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18| (_ bv0 1))) (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_goodB2GSink_~#buffer~1#1.base_18|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_20375575_166dc920_Treesizes_38_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~3#1.base_12| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_12|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_12| (_ bv0 1)))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9|)) (= (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_12| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_9| (_ bv0 1)) |#valid|))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2173d140_eea6a6bd_Treesizes_6_6() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_#t~mem41#1.base_BEFORE_CALL_2| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |v_ULTIMATE.start_main_#t~mem41#1.base_BEFORE_CALL_2|)))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_#t~malloc39#1.base_BEFORE_CALL_3| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |v_ULTIMATE.start_main_#t~malloc39#1.base_BEFORE_CALL_3|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_21caea45_8dad7f76_Treesizes_63_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset", "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_6| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_5| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_6|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_5|)) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_6|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_5|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_6|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_5|)) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_6|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_5|))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (.cse1 (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| .cse0) .cse1)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| .cse0) .cse1))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2203749a_9178d77a_Treesizes_118_63() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (forall ((v_ArrVal_782 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_782) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (_ bv1 1))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (select |#valid| .cse0) (_ bv1 1))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2203749a_ca414df0_Treesizes_105_63() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (_ bv1 1))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (select |#valid| .cse0) (_ bv1 1))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_22335c9b_fb553f76_Treesizes_44_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#head~1#1.base"),
		};
		final String formulaAsString = "(and (forall ((v_ArrVal_312 (_ BitVec 1)) (|v_ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_sll_create_~new_head~0#1.base_19| (_ BitVec 64))) (or (= |v_ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base_17| (_ bv0 64)) (not (= (_ bv0 1) (select (store |#valid| |v_ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_sll_create_~new_head~0#1.base_19|))) (= (_ bv0 64) |v_ULTIMATE.start_sll_create_~new_head~0#1.base_19|) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |#valid| |v_ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_sll_create_~new_head~0#1.base_19| v_ArrVal_312) |ULTIMATE.start_main_~#head~1#1.base|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base_17|))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#head~1#1.base|))))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#head~1#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_22f3ab3d_bc0d8e30_Treesizes_53_46() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_lcp_~l~0#1", "ULTIMATE.start_lcp_~y#1", "ULTIMATE.start_lcp_~x#1", "ULTIMATE.start_lcp_~n#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_lcp_~a#1.offset", "ULTIMATE.start_lcp_~a#1.base"),
		};
		final String formulaAsString = "(and (bvslt |ULTIMATE.start_lcp_~y#1| |ULTIMATE.start_lcp_~n#1|) (= (_ bv0 64) |ULTIMATE.start_lcp_~a#1.offset|) (bvsge |ULTIMATE.start_lcp_~x#1| (_ bv0 32)) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32)))) (= (select |#length| |ULTIMATE.start_lcp_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_lcp_~n#1|) (_ bv4 64))) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_lcp_~x#1|))) (select |#length| |ULTIMATE.start_lcp_~a#1.base|)) (bvslt |ULTIMATE.start_lcp_~n#1| (_ bv1073741824 32)) (= (_ bv0 32) |ULTIMATE.start_lcp_~l~0#1|) (bvsge |ULTIMATE.start_lcp_~y#1| (_ bv0 32)))";
		final String expectedResultAsString = "(and (bvslt |ULTIMATE.start_lcp_~y#1| |ULTIMATE.start_lcp_~n#1|) (bvslt |ULTIMATE.start_lcp_~x#1| |ULTIMATE.start_lcp_~n#1|) (= (_ bv0 64) |ULTIMATE.start_lcp_~a#1.offset|) (bvsge |ULTIMATE.start_lcp_~x#1| (_ bv0 32)) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32)))) (= (select |#length| |ULTIMATE.start_lcp_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_lcp_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_lcp_~n#1| (_ bv1073741824 32)) (= (_ bv0 32) |ULTIMATE.start_lcp_~l~0#1|) (bvsge |ULTIMATE.start_lcp_~y#1| (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_23645065_c488570f_Treesizes_71_65() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#iov_array~0#1.base", "ULTIMATE.start_main_~#result~0#1.base", "ULTIMATE.start_main_~#iov~0#1.base"),
		};
		final String formulaAsString = "(and (or (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#iov~0#1.base| (select |#valid| |ULTIMATE.start_main_~#iov~0#1.base|))) (exists ((v_ArrVal_95 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#result~0#1.base| v_ArrVal_95) |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#iov~0#1.base|)) (= (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#iov_array~0#1.base|) (_ bv0 1))))) (and (= (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#iov_array~0#1.base|) (_ bv0 1)) (not (= |ULTIMATE.start_main_~#iov~0#1.base| |ULTIMATE.start_main_~#result~0#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#iov~0#1.base|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#result~0#1.base| (select |#valid| |ULTIMATE.start_main_~#result~0#1.base|)) |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#iov~0#1.base| (select |#valid| |ULTIMATE.start_main_~#iov~0#1.base|))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#result~0#1.base|)))";
		final String expectedResultAsString = "(and (= (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#iov_array~0#1.base|) (_ bv0 1)) (let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1))) (.cse1 (select |#valid| |ULTIMATE.start_main_~#iov~0#1.base|))) (or (and (not (= |ULTIMATE.start_main_~#iov~0#1.base| |ULTIMATE.start_main_~#result~0#1.base|)) (= (_ bv0 1) (select .cse0 |ULTIMATE.start_main_~#iov~0#1.base|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#result~0#1.base| (select |#valid| |ULTIMATE.start_main_~#result~0#1.base|)) |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#iov~0#1.base| .cse1))) (and (= |#valid| (store .cse0 |ULTIMATE.start_main_~#iov~0#1.base| .cse1)) (exists ((v_ArrVal_95 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#result~0#1.base| v_ArrVal_95) |ULTIMATE.start_main_~#iov_array~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#iov~0#1.base|)))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#result~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_23be2643_d63a3e66_Treesizes_127_34() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ BitVec 64))) (and (exists ((v_prenex_2 (_ BitVec 64)) (v_prenex_1 (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~1#1.base_11| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_1 (_ bv0 1)) v_prenex_2 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_2)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_1)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_1 (_ bv0 1)) v_prenex_2 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11| (_ bv0 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv1 1)) v_prenex_1 (_ bv0 1)) v_prenex_2))) (not (= |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_1 (_ bv0 1)) v_prenex_2 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11|)))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)))) (exists ((|v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|)) (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7|)))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc75#1.base_7|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2474c53f_5923e338_Treesizes_123_61() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset", "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_13| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_12| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_13|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_12|)) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_13|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_12|)) (_ bv0 64))) (_ bv0 64))) (= (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_13|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_12|) (_ bv0 64)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_13|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_12|)) (_ bv0 64)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_13|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_12|)) (_ bv0 64))) (_ bv0 64))))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64))) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64))) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		final String expectedResultAsString = "(let ((.cse1 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (let ((.cse0 (select (select |#memory_$Pointer$#2.base| .cse1) (_ bv0 64)))) (and (not (= (_ bv0 64) .cse0)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| .cse1) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| .cse0) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| .cse0) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_24c63544_fb00b66c_Treesizes_16_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~p~1#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~p~1#1.base_BEFORE_CALL_2| (_ BitVec 64))) (= (_ bv0 1) (bvadd (select |#valid| |v_ULTIMATE.start_main_~p~1#1.base_BEFORE_CALL_2|) (_ bv1 1)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~p~1#1.base|))))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~p~1#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_257a7c74_d1a1b171_Treesizes_57_56() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_initializeStl_~stl~0#1.offset", "ULTIMATE.start_initializeStl_~stl~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_initializeStl_~number~0#1.base_17| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_initializeStl_~number~0#1.base_17|))) (forall ((v_ArrVal_662 (_ BitVec 64))) (bvule (bvadd (_ bv4 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_initializeStl_~stl~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_initializeStl_~stl~0#1.offset|))) (select (store |#length| |v_ULTIMATE.start_initializeStl_~number~0#1.base_17| v_ArrVal_662) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_initializeStl_~stl~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_initializeStl_~stl~0#1.offset|))))))) (or (bvule (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_initializeStl_~stl~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_initializeStl_~stl~0#1.offset|)) (bvadd (_ bv4 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_initializeStl_~stl~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_initializeStl_~stl~0#1.offset|)))) (forall ((|v_ULTIMATE.start_initializeStl_~number~0#1.base_17| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_initializeStl_~number~0#1.base_17|))))))";
		final String expectedResultAsString = "(let ((.cse1 (bvadd (_ bv4 64) |ULTIMATE.start_initializeStl_~stl~0#1.offset|))) (let ((.cse2 (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_initializeStl_~stl~0#1.base|) .cse1))) (let ((.cse0 (bvadd (_ bv4 64) .cse2))) (and (forall ((|v_ULTIMATE.start_initializeStl_~number~0#1.base_17| (_ BitVec 64)) (v_ArrVal_662 (_ BitVec 64))) (or (bvule .cse0 (select (store |#length| |v_ULTIMATE.start_initializeStl_~number~0#1.base_17| v_ArrVal_662) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_initializeStl_~stl~0#1.base|) .cse1))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_initializeStl_~number~0#1.base_17|))))) (or (bvule .cse2 .cse0) (forall ((v_prenex_2 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_prenex_2)))))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_25a6f149_4386aa92_Treesizes_19_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~back~0", "~front~0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~queue~0.offset"),
		};
		final String formulaAsString = "(and (bvsge ~back~0 (_ bv0 32)) (= ~back~0 ~front~0) (exists ((~n~0 (_ BitVec 32))) (and (not (bvslt (_ bv1 32) ~n~0)) (bvslt ~back~0 ~n~0))) (= (_ bv0 64) ~queue~0.offset))";
		final String expectedResultAsString = "(and (bvsge ~back~0 (_ bv0 32)) (bvslt ~back~0 (_ bv1 32)) (= ~back~0 ~front~0) (= (_ bv0 64) ~queue~0.offset))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2608995a_3f6d6bf0_Treesizes_56_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~n~0#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base"),
		};
		final String formulaAsString = "(and (= (select |#length| |ULTIMATE.start_main_~a~0#1.base|) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_main_~n~0#1|))) (bvsge |ULTIMATE.start_main_~n~0#1| (_ bv0 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (bvslt |ULTIMATE.start_main_~n~0#1| (_ bv1073741824 32)) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (exists ((|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13| (_ BitVec 64)) (|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7| (_ BitVec 32))) (and (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7| (_ bv1073741824 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13|))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13|)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7| (_ bv0 32)))))";
		final String expectedResultAsString = "(and (= (select |#length| |ULTIMATE.start_main_~a~0#1.base|) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_main_~n~0#1|))) (bvsge |ULTIMATE.start_main_~n~0#1| (_ bv0 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (bvslt |ULTIMATE.start_main_~n~0#1| (_ bv1073741824 32)) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2845e456_c498d7d1_Treesizes_59_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2G_~#data~1#1.base_24| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ BitVec 64)) (|v_ULTIMATE.start_CWE401_Memory_Leak__int64_t_malloc_64b_goodB2GSink_~data~3#1.base_8| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_CWE401_Memory_Leak__int64_t_malloc_64b_goodB2GSink_~data~3#1.base_8|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_CWE401_Memory_Leak__int64_t_malloc_64b_goodB2GSink_~data~3#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21|)) (not (= (_ bv0 64) |v_ULTIMATE.start_CWE401_Memory_Leak__int64_t_malloc_64b_goodB2GSink_~data~3#1.base_8|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9|))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ BitVec 64))) (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc72#1.base_9|)))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_28becc46_297a886f_Treesizes_66_46() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1", "ULTIMATE.start_sll_circular_create_~data#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_circular_create_~last~0#1.base"),
		};
		final String formulaAsString = "(and (or (forall ((|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| (_ BitVec 64)) (v_ArrVal_1211 (_ BitVec 1)) (|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41| (_ BitVec 64)) (|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_39| (_ BitVec 64))) (or (not (= (_ bv0 1) (select (store (store |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41| (_ bv1 1)) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| v_ArrVal_1211) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_39|))) (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41|) (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|) (not (= (select (store |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41| (_ bv1 1)) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|) (_ bv0 1))))) (= |ULTIMATE.start_sll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|)) (forall ((|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41| (_ BitVec 64))) (or (forall ((|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| (_ BitVec 64))) (or (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|) (forall ((v_ArrVal_1211 (_ BitVec 1))) (not (= (_ bv0 1) (select (store (store |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41| (_ bv1 1)) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| v_ArrVal_1211) |ULTIMATE.start_sll_circular_create_~last~0#1.base|)))) (not (= (select (store |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41| (_ bv1 1)) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|) (_ bv0 1))))) (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_41|))))";
		final String expectedResultAsString = "(and (forall ((|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| (_ BitVec 64))) (or (forall ((v_ArrVal_1211 (_ BitVec 1))) (not (= (_ bv0 1) (select (store |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| v_ArrVal_1211) |ULTIMATE.start_sll_circular_create_~last~0#1.base|)))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|))) (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|))) (or (forall ((|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| (_ BitVec 64)) (v_ArrVal_1211 (_ BitVec 1)) (|v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_39| (_ BitVec 64))) (or (not (= (_ bv0 1) (select (store |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40| v_ArrVal_1211) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_39|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|))) (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~new_head~0#1.base_40|))) (= |ULTIMATE.start_sll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_28f46975_dfad9943_Treesizes_16_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_goodB2G_#t~malloc50#1.base_21| (_ BitVec 64))) (or (not (bvule (_ bv4 64) (select |#length| (_ bv3 64)))) (bvule (_ bv5 64) (select (store |#length| |v_ULTIMATE.start_goodB2G_#t~malloc50#1.base_21| (_ bv20 64)) (_ bv3 64)))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#length| (_ bv3 64)))) (or (bvule (_ bv5 64) .cse0) (not (bvule (_ bv4 64) .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2a0f3094_67204a32_Treesizes_30_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_main_#t~malloc214#1.base_11| (_ BitVec 64)) (|v_ULTIMATE.start_main_~nondetArea~0#1.base_41| (_ BitVec 64))) (or (not (= (_ bv0 1) (select (store |#valid| |v_ULTIMATE.start_main_~nondetArea~0#1.base_41| (_ bv1 1)) |v_ULTIMATE.start_main_#t~malloc214#1.base_11|))) (= |ULTIMATE.start_main_old_#valid#1| (store (store |#valid| |v_ULTIMATE.start_main_~nondetArea~0#1.base_41| (_ bv0 1)) |v_ULTIMATE.start_main_#t~malloc214#1.base_11| (_ bv0 1))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_~nondetArea~0#1.base_41|))))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		final String expectedResultAsString = "(= |ULTIMATE.start_main_old_#valid#1| |#valid|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2a0f3094_6f709ba1_Treesizes_38_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_main_old_#valid#1| |#valid|) (forall ((|v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_10| (_ BitVec 64)) (|#StackHeapBarrier| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~data~0#1.base_19| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_goodB2G_~data~0#1.base_19|))) (= (store (store |#valid| |v_ULTIMATE.start_goodB2G_~data~0#1.base_19| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_10| (_ bv0 1)) |ULTIMATE.start_main_old_#valid#1|) (not (bvult |v_ULTIMATE.start_goodB2G_~data~0#1.base_19| |#StackHeapBarrier|)) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_10|))) (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_19|) (not (bvugt |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_10| |#StackHeapBarrier|)))))";
		final String expectedResultAsString = "(= |ULTIMATE.start_main_old_#valid#1| |#valid|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2a0f3094_f8115387_Treesizes_21_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_safe_malloc_~p~0#1.base_11| (_ BitVec 64))) (or (= |ULTIMATE.start_main_old_#valid#1| (store |#valid| |v_ULTIMATE.start_safe_malloc_~p~0#1.base_11| (_ bv0 1))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_~p~0#1.base_11|))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_~p~0#1.base_11|))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		final String expectedResultAsString = "(= |ULTIMATE.start_main_old_#valid#1| |#valid|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2a1524bd_31515022_Treesizes_67_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~x~0#1.base", "ULTIMATE.start_main_~x~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~x~0#1.offset|)) (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|) |ULTIMATE.start_main_~x~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~x~0#1.offset|))) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) |ULTIMATE.start_main_~x~0#1.offset|) (_ bv0 64)) (exists ((|v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_5| (_ BitVec 64)) (|v_ULTIMATE.start_main_~x~0#1.offset_BEFORE_CALL_4| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_5|) (bvadd (_ bv8 64) |v_ULTIMATE.start_main_~x~0#1.offset_BEFORE_CALL_4|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_5|) |v_ULTIMATE.start_main_~x~0#1.offset_BEFORE_CALL_4|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_5|) |v_ULTIMATE.start_main_~x~0#1.offset_BEFORE_CALL_4|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~x~0#1.base_BEFORE_CALL_5|) (bvadd (_ bv8 64) |v_ULTIMATE.start_main_~x~0#1.offset_BEFORE_CALL_4|))))))";
		final String expectedResultAsString = "(let ((.cse2 (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|)) (.cse1 (bvadd (_ bv8 64) |ULTIMATE.start_main_~x~0#1.offset|)) (.cse0 (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|))) (and (= (select .cse0 .cse1) (_ bv0 64)) (= (_ bv0 64) (select .cse2 |ULTIMATE.start_main_~x~0#1.offset|)) (= (_ bv0 64) (select .cse2 .cse1)) (= (select .cse0 |ULTIMATE.start_main_~x~0#1.offset|) (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2ac03f00_36ece07d_Treesizes_29_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= |#valid| |old(#valid)|) (exists ((v_append_~head.offset_BEFORE_CALL_3 (_ BitVec 64)) (v_append_~head.base_BEFORE_CALL_4 (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| v_append_~head.base_BEFORE_CALL_4) (bvadd (_ bv8 64) v_append_~head.offset_BEFORE_CALL_3))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| v_append_~head.base_BEFORE_CALL_4) v_append_~head.offset_BEFORE_CALL_3)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| v_append_~head.base_BEFORE_CALL_4) v_append_~head.offset_BEFORE_CALL_3)))))";
		final String expectedResultAsString = "(and (= |#valid| |old(#valid)|) (exists ((|v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5| (_ BitVec 64)) (|v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7| (_ BitVec 64))) (let ((.cse0 (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7|))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_7|) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5|)) (= (_ bv0 64) (select .cse0 (bvadd |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5| (_ bv8 64)))) (= (_ bv0 64) (select .cse0 |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_5|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2ad7be43_6f24319a_Treesizes_35_35() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "create_internal_~head#1.offset", "create_internal_~head#1.base"),
		};
		final String formulaAsString = "(and (or (forall ((v_safe_malloc_~p~0.base_18 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_18)))) (bvule (bvadd (_ bv8 64) |create_internal_~head#1.offset|) (bvadd (_ bv16 64) |create_internal_~head#1.offset|))) (forall ((v_safe_malloc_~p~0.base_18 (_ BitVec 64))) (or (forall ((v_ArrVal_420 (_ BitVec 64))) (bvule (bvadd (_ bv16 64) |create_internal_~head#1.offset|) (select (store |#length| v_safe_malloc_~p~0.base_18 v_ArrVal_420) |create_internal_~head#1.base|))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_18))))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (_ bv16 64) |create_internal_~head#1.offset|))) (and (forall ((v_safe_malloc_~p~0.base_14 (_ BitVec 64))) (or (forall ((v_ArrVal_377 (_ BitVec 64))) (bvule .cse0 (select (store |#length| v_safe_malloc_~p~0.base_14 v_ArrVal_377) |create_internal_~head#1.base|))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_14))))) (or (bvule (bvadd (_ bv8 64) |create_internal_~head#1.offset|) .cse0) (forall ((v_safe_malloc_~p~0.base_14 (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| v_safe_malloc_~p~0.base_14)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2bb5287e_1876a188_Treesizes_133_23() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (forall ((v_ArrVal_1304 (_ BitVec 64))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (bvadd (_ bv20 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))))) (forall ((v_ArrVal_1305 (Array (_ BitVec 64) (_ BitVec 64)))) (or (forall ((v_ArrVal_1304 (_ BitVec 64))) (bvule (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select v_ArrVal_1305 |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (_ bv20 64)) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base| v_ArrVal_1305) (select v_ArrVal_1305 |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))))) (not (= v_ArrVal_1305 (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) (select v_ArrVal_1305 (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|))))))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2bb5287e_46cbbcfa_Treesizes_132_23() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (forall ((v_ArrVal_1305 (Array (_ BitVec 64) (_ BitVec 64))) (v_prenex_3 (_ BitVec 64))) (or (bvule (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_prenex_3)) (select v_ArrVal_1305 |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (_ bv20 64)) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base| v_ArrVal_1305) (select v_ArrVal_1305 |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)))) (not (= v_ArrVal_1305 (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) (select v_ArrVal_1305 (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|))))))) (forall ((v_ArrVal_1304 (_ BitVec 64))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (bvadd (_ bv20 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2bb5287e_cef8bdcf_Treesizes_156_23() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (forall ((v_ArrVal_1300 (_ BitVec 64)) (v_ArrVal_1304 (_ BitVec 64))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1300) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (bvadd (_ bv20 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1300) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1304)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))))) (forall ((v_ArrVal_1305 (Array (_ BitVec 64) (_ BitVec 64))) (v_prenex_3 (_ BitVec 64)) (v_ArrVal_1300 (_ BitVec 64))) (or (bvule (bvadd (_ bv20 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base| (store (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~head~0#1.offset|) v_ArrVal_1300) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) v_prenex_3)) (select v_ArrVal_1305 |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base| v_ArrVal_1305) (select v_ArrVal_1305 |ULTIMATE.start_main_~head~0#1.offset|)) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)))) (not (= v_ArrVal_1305 (store (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~head~0#1.offset|) (select v_ArrVal_1305 (bvadd (_ bv8 64) |ULTIMATE.start_main_~head~0#1.offset|))) (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|) (select v_ArrVal_1305 (bvadd (_ bv16 64) |ULTIMATE.start_main_~head~0#1.offset|))))))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2c5e66d7_35cc0dad_Treesizes_16_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cbzero_#t~post2#1"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_13| (_ BitVec 32))) (and (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~n~0#1_13|) (bvadd |ULTIMATE.start_cbzero_#t~post2#1| (_ bv1 64))) (not (bvsgt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (not (bvslt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32)))))";
		final String expectedResultAsString = "(= |ULTIMATE.start_cbzero_#t~post2#1| (_ bv0 64))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2d98973c_3a4f07ef_Treesizes_10_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_entry_point_~hdev~0#1.base_BEFORE_CALL_10| (_ BitVec 64))) (= (store |old(#valid)| |v_ULTIMATE.start_entry_point_~hdev~0#1.base_BEFORE_CALL_10| (_ bv0 1)) (store |#valid| |v_ULTIMATE.start_entry_point_~hdev~0#1.base_BEFORE_CALL_10| (_ bv0 1))))";
		final String expectedResultAsString = "(= |#valid| |old(#valid)|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2ef98bca_92c83117_Treesizes_33_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrpbrk_~s~0#1.offset", "ULTIMATE.start_cstrpbrk_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#0"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~length2~0#1_13| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv1 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_13|) (select |#length| |ULTIMATE.start_cstrpbrk_~s~0#1.base|)) (= ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv4294967295 32))) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|))) (= (select (select |#memory_int#0| |ULTIMATE.start_cstrpbrk_~s~0#1.base|) (_ bv0 64)) (_ bv0 32)) (bvule (bvadd (_ bv1 64) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|) (select |#length| |ULTIMATE.start_cstrpbrk_~s~0#1.base|)))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_main_~length2~0#1_13| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv1 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_13|) (select |#length| |ULTIMATE.start_cstrpbrk_~s~0#1.base|)) (= ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv4294967295 32))) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|))) (= (select (select |#memory_int#0| |ULTIMATE.start_cstrpbrk_~s~0#1.base|) (_ bv0 64)) (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2ef98bca_cebba8e8_Treesizes_38_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrpbrk_~s~0#1.offset", "ULTIMATE.start_cstrpbrk_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#0"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~length2~0#1_13| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv1 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_13|) (select |#length| |ULTIMATE.start_cstrpbrk_~s~0#1.base|)) (= ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv4294967295 32))) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|))) (bvule |ULTIMATE.start_cstrpbrk_~s~0#1.offset| (bvadd (_ bv1 64) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|)) (= (select (select |#memory_int#0| |ULTIMATE.start_cstrpbrk_~s~0#1.base|) (_ bv0 64)) (_ bv0 32)) (bvule (bvadd (_ bv1 64) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|) (select |#length| |ULTIMATE.start_cstrpbrk_~s~0#1.base|)))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_main_~length2~0#1_13| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv1 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_13|) (select |#length| |ULTIMATE.start_cstrpbrk_~s~0#1.base|)) (= ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_13| (_ bv4294967295 32))) |ULTIMATE.start_cstrpbrk_~s~0#1.offset|))) (= (select (select |#memory_int#0| |ULTIMATE.start_cstrpbrk_~s~0#1.base|) (_ bv0 64)) (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_2fe976db_108e5003_Treesizes_60_56() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#vps~0#1.base", "ULTIMATE.start_main_~#bs~1#1.base", "ULTIMATE.start_main_~#sps~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base|)) (exists ((|v_ULTIMATE.start_initializeStream_~#bs~0#1.base_45| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#sps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_45|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#sps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_45| (_ bv0 1)) |#valid|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#vps~0#1.base|))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#sps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#sps~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse2 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)))) (let ((.cse1 (store .cse2 |ULTIMATE.start_main_~#sps~0#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base|)) (exists ((|v_ULTIMATE.start_initializeStream_~#bs~0#1.base_45| (_ BitVec 64))) (let ((.cse0 (store .cse1 |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_45|)) (= (store .cse0 |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_45| (_ bv0 1)) |#valid|)))) (= (_ bv0 1) (select .cse1 |ULTIMATE.start_main_~#bs~1#1.base|)) (= (_ bv0 1) (select .cse2 |ULTIMATE.start_main_~#sps~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_307f90fd_4efef147_Treesizes_21_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~i~0#1", "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base", "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv16 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset|) (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_BEFORE_CALL_16| (_ BitVec 64))) (= (select |#length| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_BEFORE_CALL_16|) (_ bv16 64))) (= (_ bv0 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1|) (= (_ bv0 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~i~0#1|))";
		final String expectedResultAsString = "(and (= (_ bv16 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.offset|) (= (_ bv0 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~j~0#1|) (= (_ bv0 32) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~i~0#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_308a7569_7926e461_Treesizes_89_85() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset"),
		};
		final String formulaAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv20 64) (select |#length| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv20 64) (select |#length| .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_308a7569_b28c8ebb_Treesizes_141_85() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset"),
		};
		final String formulaAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (forall ((v_ArrVal_1473 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv4 64) (select (select (store |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1473) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1473) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (forall ((v_ArrVal_1473 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1474 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1473) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (select |#length| (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1474) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv20 64) (select |#length| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv20 64) (select |#length| .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_30a1a389_f74bb325_Treesizes_23_23() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gl_insert_~node~0#1.offset", "ULTIMATE.start_gl_insert_~node~0#1.base", "~#gl_list~0.offset", "~#gl_list~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(or (forall ((v_ArrVal_737 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_737) |~#gl_list~0.base|) |~#gl_list~0.offset|))))) (and (= (_ bv0 64) |ULTIMATE.start_gl_insert_~node~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_gl_insert_~node~0#1.offset|)))";
		final String expectedResultAsString = "(or (and (= (_ bv0 64) |ULTIMATE.start_gl_insert_~node~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_gl_insert_~node~0#1.offset|)) (forall ((v_ArrVal_672 (Array (_ BitVec 64) (_ BitVec 64)))) (= (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_672) |~#gl_list~0.base|) |~#gl_list~0.offset|))) (_ bv0 1))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_30e9b964_245d5522_Treesizes_20_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cbzero_~length#1"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_cbzero_~length#1|) (exists ((|v_ULTIMATE.start_main_~n~0#1_13| (_ BitVec 32))) (and (not (bvsgt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (not (bvslt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~n~0#1_13|) (bvadd (_ bv1 64) |ULTIMATE.start_cbzero_~length#1|)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_13| (_ BitVec 32))) (and (not (bvsgt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (not (bvslt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~n~0#1_13|) (bvadd (_ bv1 64) |ULTIMATE.start_cbzero_~length#1|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3146e2e4_5e1a2889_Treesizes_67_34() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodG2B_#t~malloc47#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_goodB2G_~data~0#1.base_49| (_ BitVec 64)) (|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |v_ULTIMATE.start_goodB2G_~data~0#1.base_49| |#StackHeapBarrier|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_49|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_49| (_ bv0 1)) |ULTIMATE.start_goodG2B_#t~malloc47#1.base| (select |#valid| |ULTIMATE.start_goodG2B_#t~malloc47#1.base|))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_49|)) (bvugt |ULTIMATE.start_goodG2B_#t~malloc47#1.base| |#StackHeapBarrier|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodG2B_#t~malloc47#1.base|)) (exists ((|v_ULTIMATE.start_goodB2G_~data~0#1.base_49| (_ BitVec 64)) (|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |v_ULTIMATE.start_goodB2G_~data~0#1.base_49| |#StackHeapBarrier|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_49|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodG2B_#t~malloc47#1.base|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_49| (_ bv0 1)) |ULTIMATE.start_goodG2B_#t~malloc47#1.base| (select |#valid| |ULTIMATE.start_goodG2B_#t~malloc47#1.base|))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_49|)) (bvugt |ULTIMATE.start_goodG2B_#t~malloc47#1.base| |#StackHeapBarrier|))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_goodB2G_~data~0#1.base_49| (_ BitVec 64)) (|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |v_ULTIMATE.start_goodB2G_~data~0#1.base_49| |#StackHeapBarrier|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_49|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_49| (_ bv0 1)) |ULTIMATE.start_goodG2B_#t~malloc47#1.base| (select |#valid| |ULTIMATE.start_goodG2B_#t~malloc47#1.base|))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_49|)) (bvugt |ULTIMATE.start_goodG2B_#t~malloc47#1.base| |#StackHeapBarrier|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodG2B_#t~malloc47#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_31ea8768_221708c_Treesizes_66_21() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_create_~dll~0#1.base", "ULTIMATE.start_create_~now~0#1.offset", "ULTIMATE.start_create_~now~0#1.base", "ULTIMATE.start_create_~dll~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_create_~now~0#1.offset| |ULTIMATE.start_create_~dll~0#1.offset|) (forall ((v_ArrVal_311 (_ BitVec 64))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~now~0#1.base| (store (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~now~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_create_~now~0#1.offset|) v_ArrVal_311)) |ULTIMATE.start_create_~dll~0#1.base|) |ULTIMATE.start_create_~dll~0#1.offset|))) (= |ULTIMATE.start_create_~now~0#1.base| |ULTIMATE.start_create_~dll~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~dll~0#1.base|) |ULTIMATE.start_create_~dll~0#1.offset|)) (forall ((v_ArrVal_312 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~now~0#1.base| v_ArrVal_312) |ULTIMATE.start_create_~dll~0#1.base|) |ULTIMATE.start_create_~dll~0#1.offset|)) (not (= (store (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~now~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_create_~now~0#1.offset|) (select v_ArrVal_312 (bvadd (_ bv16 64) |ULTIMATE.start_create_~now~0#1.offset|))) v_ArrVal_312)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|) |ULTIMATE.start_create_~dll~0#1.offset|)))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_create_~now~0#1.offset| |ULTIMATE.start_create_~dll~0#1.offset|) (= |ULTIMATE.start_create_~now~0#1.base| |ULTIMATE.start_create_~dll~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_create_~dll~0#1.base|) |ULTIMATE.start_create_~dll~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_create_~dll~0#1.base|) |ULTIMATE.start_create_~dll~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_327997ed_6f8ecc1a_Treesizes_66_49() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((v_ArrVal_497 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base| v_ArrVal_497) |ULTIMATE.start_main_~a~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_main_~a~0#1.offset|)))))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~p~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (and (= .cse0 |ULTIMATE.start_main_~p~0#1.base|) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3374f6e6_4af45669_Treesizes_23_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "safe_calloc_#in~num", "safe_calloc_#in~size"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "safe_calloc_#t~malloc4.offset", "safe_calloc_#t~malloc4.base"),
		};
		final String formulaAsString = "(and (= (select |#length| |safe_calloc_#t~malloc4.base|) (bvmul ((_ zero_extend 32) |safe_calloc_#in~num|) ((_ zero_extend 32) |safe_calloc_#in~size|))) (= (_ bv0 64) |safe_calloc_#t~malloc4.offset|) (exists ((|v_safe_calloc_#in~size_BEFORE_CALL_1| (_ BitVec 32)) (|v_safe_calloc_#t~malloc4.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_safe_calloc_#in~num_BEFORE_CALL_1| (_ BitVec 32))) (= (bvmul ((_ zero_extend 32) |v_safe_calloc_#in~size_BEFORE_CALL_1|) ((_ zero_extend 32) |v_safe_calloc_#in~num_BEFORE_CALL_1|)) (select |#length| |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_2|))))";
		final String expectedResultAsString = "(and (= (select |#length| |safe_calloc_#t~malloc4.base|) (bvmul ((_ zero_extend 32) |safe_calloc_#in~num|) ((_ zero_extend 32) |safe_calloc_#in~size|))) (= (_ bv0 64) |safe_calloc_#t~malloc4.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_338bf611_f42ebafe_Treesizes_88_86() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#data~1#1.base", "ULTIMATE.start_goodB2G_~#data~1#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) (_ bv0 64)))) (= |ULTIMATE.start_goodB2G_~#data~1#1.offset| (_ bv0 64)) (exists ((|v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ BitVec 64))) (and (exists ((v_arrayElimCell_41 (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv1 1)) v_arrayElimCell_41)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) v_arrayElimCell_41 (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) (_ bv0 64)) (select |#valid| (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) (_ bv0 64)))) |#valid|) (not (= (_ bv0 64) v_arrayElimCell_41)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) v_arrayElimCell_41 (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) (_ bv0 64)))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| v_arrayElimCell_41 (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base|)))) (not (= |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| |ULTIMATE.start_goodB2G_~#data~1#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21|)))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) (_ bv0 64)))) (and (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_goodB2G_~#data~1#1.offset| (_ bv0 64)) (exists ((v_arrayElimCell_41 (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ BitVec 64))) (let ((.cse1 (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) v_arrayElimCell_41 (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv1 1)) v_arrayElimCell_41)) (= (store .cse1 .cse0 (select |#valid| .cse0)) |#valid|) (not (= (_ bv0 64) v_arrayElimCell_41)) (not (= |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| |ULTIMATE.start_goodB2G_~#data~1#1.base|)) (= (_ bv0 1) (select .cse1 .cse0)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| v_arrayElimCell_41 (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base|)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_34a32465_723fc026_Treesizes_35_34() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodG2B_#t~malloc83#1.base"),
		};
		final String formulaAsString = "(exists ((|#StackHeapBarrier| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_goodB2G_~data~0#1.base_62| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodG2B_#t~malloc83#1.base|)) (bvult |v_ULTIMATE.start_goodB2G_~data~0#1.base_62| |#StackHeapBarrier|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_62|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_62|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_62| (_ bv0 1)) |ULTIMATE.start_goodG2B_#t~malloc83#1.base| (select |#valid| |ULTIMATE.start_goodG2B_#t~malloc83#1.base|))))) (bvugt |ULTIMATE.start_goodG2B_#t~malloc83#1.base| |#StackHeapBarrier|)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodG2B_#t~malloc83#1.base|)) (exists ((|#StackHeapBarrier| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~data~0#1.base_62| (_ BitVec 64))) (and (bvult |v_ULTIMATE.start_goodB2G_~data~0#1.base_62| |#StackHeapBarrier|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_62|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_62|)) (bvugt |ULTIMATE.start_goodG2B_#t~malloc83#1.base| |#StackHeapBarrier|) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_62| (_ bv0 1)) |ULTIMATE.start_goodG2B_#t~malloc83#1.base| (select |#valid| |ULTIMATE.start_goodG2B_#t~malloc83#1.base|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3507d1c3_ea652172_Treesizes_85_58() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23| (_ BitVec 64)) (|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2| (_ BitVec 32))) (and (bvslt (_ bv0 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2| (_ bv1073741824 32)))) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)))) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|) (= (select |#length| |ULTIMATE.start_main_~a~0#1.base|) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|))))))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)))) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|) (= (select |#length| |ULTIMATE.start_main_~a~0#1.base|) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_355b9234_c3980341_Treesizes_111_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(or (exists ((v_prenex_4 (_ BitVec 64)) (v_prenex_3 (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~3#1.base_21| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_#t~mem76#1.base_10| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_3 (_ bv0 1)) v_prenex_4 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_21|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| v_prenex_4 (_ bv1 1)) v_prenex_3)) (not (= |v_ULTIMATE.start_goodB2G_~#data~3#1.base_21| |v_ULTIMATE.start_goodB2G_#t~mem76#1.base_10|)) (not (= (_ bv0 64) v_prenex_3)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_3 (_ bv0 1)) v_prenex_4 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_#t~mem76#1.base_10|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_#t~mem76#1.base_10|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_4)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_3 (_ bv0 1)) v_prenex_4 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_#t~mem76#1.base_10| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_21| (_ bv0 1))))) (exists ((|v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~3#1.base_21| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_21|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ bv1 1)) |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8|)) (not (= (_ bv0 64) |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_21| (_ bv0 1))) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_21|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18|)))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ bv1 1)) |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8|)) (not (= (_ bv0 64) |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE415_Double_Free__malloc_free_int_64b_goodG2BSink_~data~0#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_18|)))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_35dde2b7_bcfb085f_Treesizes_83_74() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#data~3#1.offset", "ULTIMATE.start_goodB2G_~#data~3#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|))) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|) (_ bv1 1))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|)))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse2 (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|))) (and (exists ((|v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24|)) (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ BitVec 64))) (let ((.cse0 (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)))) (let ((.cse1 (store .cse0 |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9|)) (= (_ bv0 1) (select .cse1 .cse2)) (= |#valid| (store .cse1 .cse2 (_ bv1 1))))))))) (not (= (_ bv0 64) .cse2))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3658c644_55aef345_Treesizes_156_63() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (forall ((v_ArrVal_1406 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1407 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1407) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (forall ((v_ArrVal_1406 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1407 (Array (_ BitVec 64) (_ BitVec 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1407) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_372513b0_10634929_Treesizes_79_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_append_~head#1.base"),
		};
		final String formulaAsString = "(and (or (and (exists ((|ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|))) (not (= |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| |ULTIMATE.start_sll_append_~head#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|)))) (not (= (_ bv0 64) |ULTIMATE.start_sll_append_~head#1.base|))) (exists ((|ULTIMATE.start_sll_create_~new_head~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_sll_create_~new_head~0#1.base|)) (not (= |ULTIMATE.start_sll_create_~new_head~0#1.base| |ULTIMATE.start_sll_append_~head#1.base|)))) (and (exists ((|ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|))) (not (= |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| |ULTIMATE.start_sll_append_~head#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|)))) (exists ((|ULTIMATE.start_sll_create_~new_head~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_sll_create_~new_head~0#1.base|)))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_append_~head#1.base|))))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|))) (not (= |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| |ULTIMATE.start_sll_append_~head#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_append_~head#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_372513b0_daece69_Treesizes_38_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_append_~head#1.base"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|))) (not (= |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| |ULTIMATE.start_sll_append_~head#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_append_~head#1.base|))) (exists ((|ULTIMATE.start_sll_create_~new_head~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_sll_create_~new_head~0#1.base|)))))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|))) (not (= |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base| |ULTIMATE.start_sll_append_~head#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_node_create_with_sublist_~new_node~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_append_~head#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_37ab42cf_4d36acf6_Treesizes_42_22() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base", "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.offset"),
		};
		final String formulaAsString = "(and (or (= (_ bv16 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base|)) (and (= (_ bv8 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base|)) (exists ((|ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base| (_ BitVec 64))) (= (_ bv16 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|))))) (= (_ bv0 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.offset|) (or (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_3| (_ BitVec 64))) (= (_ bv16 64) (select |#length| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_3|))) (and (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_3| (_ BitVec 64))) (= (_ bv8 64) (select |#length| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_3|))) (exists ((|ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base| (_ BitVec 64))) (= (_ bv16 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|))))))";
		final String expectedResultAsString = "(and (let ((.cse0 (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base|))) (or (= (_ bv16 64) .cse0) (and (= (_ bv8 64) .cse0) (exists ((|ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base| (_ BitVec 64))) (= (_ bv16 64) (select |#length| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base|)))))) (= (_ bv0 64) |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_37d5fef0_172976b9_Treesizes_27_27() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_10| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_16| (_ BitVec 64))) (and (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_10| (_ bv1073741824 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_16|))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_16|)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_10|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_16|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_10| (_ bv0 32))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13| (_ BitVec 64)) (|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7| (_ BitVec 32))) (and (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7| (_ bv1073741824 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13|))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13|)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_13|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_7| (_ bv0 32))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3966ec94_a29ce489_Treesizes_12_11() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_remove_first_~head#1.base", "ULTIMATE.start_sll_remove_first_#t~mem8#1.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_sll_remove_first_#t~mem8#1.base| |ULTIMATE.start_sll_remove_first_~head#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_remove_first_~head#1.base|))))";
		final String expectedResultAsString = "(forall ((v_ArrVal_1582 (_ BitVec 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |ULTIMATE.start_sll_remove_first_#t~mem8#1.base| v_ArrVal_1582) |ULTIMATE.start_sll_remove_first_~head#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3a752959_49f1f3a1_Treesizes_55_39() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_mkdup_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_mkdup_~a#1.base", "ULTIMATE.start_mkdup_~a#1.offset"),
		};
		final String formulaAsString = "(and (bvsle (_ bv0 32) |ULTIMATE.start_mkdup_~i~0#1|) (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|)) (select |#length| |ULTIMATE.start_mkdup_~a#1.base|)) (bvslt |ULTIMATE.start_mkdup_~i~0#1| |ULTIMATE.start_mkdup_~n#1|))) (= (_ bv0 64) |ULTIMATE.start_mkdup_~a#1.offset|) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_4| (_ BitVec 64)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1| (_ BitVec 32))) (and (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1| (_ bv1073741824 32)) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_4|)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1| (_ bv0 32)))) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_5| (_ BitVec 64)) (|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_5|)))))";
		final String expectedResultAsString = "(and (bvsle (_ bv0 32) |ULTIMATE.start_mkdup_~i~0#1|) (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|)) (select |#length| |ULTIMATE.start_mkdup_~a#1.base|)) (bvslt |ULTIMATE.start_mkdup_~i~0#1| |ULTIMATE.start_mkdup_~n#1|))) (= (_ bv0 64) |ULTIMATE.start_mkdup_~a#1.offset|) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_4| (_ BitVec 64)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1| (_ BitVec 32))) (and (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1| (_ bv1073741824 32)) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_4|)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_1| (_ bv0 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3b12e092_127beaf7_Treesizes_43_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~i_AB~0"),
		};
		final String formulaAsString = "(and (bvule (bvmul (_ bv4 64) ((_ sign_extend 32) ~i_AB~0)) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) ~i_AB~0)))) (forall ((|v_ULTIMATE.start_create_fresh_int_array_~size#1_143| (_ BitVec 32))) (or (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) ~i_AB~0))) ((_ zero_extend 32) ((_ extract 31 0) (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_create_fresh_int_array_~size#1_143|))))) (bvslt (_ bv1 32) |v_ULTIMATE.start_create_fresh_int_array_~size#1_143|) (not (bvsge |v_ULTIMATE.start_create_fresh_int_array_~size#1_143| (_ bv0 32))) (not (bvule (_ bv4 64) ((_ zero_extend 32) ((_ extract 31 0) (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_create_fresh_int_array_~size#1_143|)))))))))";
		final String expectedResultAsString = "(= (_ bv0 32) ~i_AB~0)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3d2a87ce_7832bd21_Treesizes_29_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetString2~0#1.offset", "ULTIMATE.start_main_~nondetString2~0#1.base"),
		};
		final String formulaAsString = "(and (bvule (_ bv4 64) (select |#length| |ULTIMATE.start_main_~nondetString2~0#1.base|)) (exists ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (and (= ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|) (select |#length| |ULTIMATE.start_main_~nondetString2~0#1.base|)) (bvslt (_ bv3 32) (bvadd (_ bv4294967295 32) |ULTIMATE.start_main_~length~0#1|)) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32))))) (= |ULTIMATE.start_main_~i~0#1| (_ bv3 32)) (= (_ bv0 64) |ULTIMATE.start_main_~nondetString2~0#1.offset|))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (and (= ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|) (select |#length| |ULTIMATE.start_main_~nondetString2~0#1.base|)) (bvslt (_ bv3 32) (bvadd (_ bv4294967295 32) |ULTIMATE.start_main_~length~0#1|)) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32))))) (= |ULTIMATE.start_main_~i~0#1| (_ bv3 32)) (= (_ bv0 64) |ULTIMATE.start_main_~nondetString2~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3e61409c_36336b3a_Treesizes_27_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(and (exists ((|v_ldv_init_zalloc_#t~malloc17.base_9| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc17.base_9|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc17.base_9|)))) (exists ((|ldv_init_zalloc_#t~malloc17.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |ldv_init_zalloc_#t~malloc17.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ldv_init_zalloc_#t~malloc17.base|))))))";
		final String expectedResultAsString = "(exists ((|ldv_init_zalloc_#t~malloc17.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |ldv_init_zalloc_#t~malloc17.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ldv_init_zalloc_#t~malloc17.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_3ed61a62_77c0b476_Treesizes_6_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~j~0#1"),
		};
		final String formulaAsString = "(= (_ bv0 64) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_main_~j~0#1|)))";
		final String expectedResultAsString = "(= |ULTIMATE.start_main_~j~0#1| (_ bv0 32))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_402ac622_a1ce926d_Treesizes_13_4() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~n~0#1"),
		};
		final String formulaAsString = "(or (= |ULTIMATE.start_main_~n~0#1| (_ bv1 32)) (forall ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (or (bvule (_ bv2 64) ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|)) (bvsgt |ULTIMATE.start_main_~n~0#1| |ULTIMATE.start_main_~length~0#1|))))";
		final String expectedResultAsString = "(not (bvslt |ULTIMATE.start_main_~n~0#1| (_ bv1 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_402ac622_e44ea10e_Treesizes_14_4() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~n~0#1"),
		};
		final String formulaAsString = "(or (= (_ bv1 64) ((_ sign_extend 32) |ULTIMATE.start_main_~n~0#1|)) (forall ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (or (bvule (_ bv2 64) ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|)) (bvsgt |ULTIMATE.start_main_~n~0#1| |ULTIMATE.start_main_~length~0#1|))))";
		final String expectedResultAsString = "(not (bvslt |ULTIMATE.start_main_~n~0#1| (_ bv1 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_40a35dbb_2f2956a0_Treesizes_18_8() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_8| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_7| (_ BitVec 64))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_8|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_7|)))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))))";
		final String expectedResultAsString = "(not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_41653bbe_c44cd55_Treesizes_26_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(exists ((v_check_~a.base_BEFORE_CALL_4 (_ BitVec 64)) (check_~y (_ BitVec 32))) (and (not (bvsge (_ bv0 32) check_~y)) (bvslt (bvadd (_ bv1 32) check_~y) (_ bv1073741824 32)) (bvslt (_ bv0 32) (bvadd (_ bv1 32) check_~y)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) (bvadd (_ bv1 32) check_~y))) (select |#length| v_check_~a.base_BEFORE_CALL_4))))";
		final String expectedResultAsString = "(exists ((v_check_~a.base_BEFORE_CALL_3 (_ BitVec 64)) (check_~y (_ BitVec 32))) (let ((.cse0 (bvadd (_ bv1 32) check_~y))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) .cse0)) (select |#length| v_check_~a.base_BEFORE_CALL_3)) (not (bvsge (_ bv0 32) check_~y)) (bvslt .cse0 (_ bv1073741824 32)) (bvslt (_ bv0 32) .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_41a251f2_83ea33c4_Treesizes_64_53() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~array~0#1.base", "ULTIMATE.start_entry_point_~array~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv24 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv16 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv32 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv40 64))) (exists ((|ULTIMATE.start_entry_point_~i~2#1| (_ BitVec 32))) (= (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_entry_point_~i~2#1|))) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv48 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|))) (and (= (_ bv0 64) (select .cse0 (_ bv24 64))) (= (_ bv0 64) (select .cse0 (_ bv16 64))) (= (_ bv0 64) (select .cse0 (_ bv32 64))) (= (_ bv0 64) (select .cse0 (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv0 64) (select .cse0 (_ bv40 64))) (= (_ bv0 64) (select .cse0 (_ bv8 64))) (= (_ bv0 64) (select .cse0 (_ bv48 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_41a251f2_eaeda682_Treesizes_104_53() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~array~0#1.base", "ULTIMATE.start_entry_point_~array~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv24 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv16 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv32 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv40 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv8 64))) (exists ((|v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv24 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv8 64))) (= (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv0 64)) (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv48 64))) (= (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv16 64)) (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv40 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv32 64))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv48 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|))) (and (= (_ bv0 64) (select .cse0 (_ bv24 64))) (= (_ bv0 64) (select .cse0 (_ bv16 64))) (= (_ bv0 64) (select .cse0 (_ bv32 64))) (= (_ bv0 64) (select .cse0 (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv0 64) (select .cse0 (_ bv40 64))) (= (_ bv0 64) (select .cse0 (_ bv8 64))) (= (_ bv0 64) (select .cse0 (_ bv48 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_42642196_57f3c34c_Treesizes_40_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(forall ((v_ArrVal_200 (_ BitVec 1)) (v_ArrVal_201 (_ BitVec 64)) (v_ArrVal_199 (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~0#1.base_15| (_ BitVec 64))) (or (bvule (_ bv2 64) (select (store (store |#length| |v_ULTIMATE.start_goodB2G_~#data~0#1.base_15| v_ArrVal_199) |v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8| v_ArrVal_201) (_ bv5 64))) (not (bvule (_ bv1 64) (select (store (store |#length| |v_ULTIMATE.start_goodB2G_~#data~0#1.base_15| v_ArrVal_199) |v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8| v_ArrVal_201) (_ bv5 64)))) (not (= (_ bv0 1) (select (store |#valid| |v_ULTIMATE.start_goodB2G_~#data~0#1.base_15| v_ArrVal_200) |v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8|))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_goodB2G_~#data~0#1.base_15|)))))";
		final String expectedResultAsString = "(forall ((v_ArrVal_201 (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8| (_ BitVec 64))) (let ((.cse0 (select (store |#length| |v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8| v_ArrVal_201) (_ bv5 64)))) (or (not (bvule (_ bv1 64) .cse0)) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_goodB2G_#t~malloc45#1.base_8|))) (bvule (_ bv2 64) .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4266cb0d_29d8310f_Treesizes_340_287() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_finddup_~i~1#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_finddup_~a#1.offset", "ULTIMATE.start_finddup_~a#1.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_finddup_~a#1.base| (_ bv0 64))) (= |ULTIMATE.start_finddup_~a#1.offset| (_ bv0 64)) (= (_ bv0 32) |ULTIMATE.start_finddup_~i~1#1|) (or (and (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#i~2#1.base|)) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)) (not (= |ULTIMATE.start_finddup_~a#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (not (= |ULTIMATE.start_main_~#i~2#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)))) (exists ((|v_ULTIMATE.start_mkdup_~i~0#1_14| (_ BitVec 32)) (|ULTIMATE.start_finddup_~n#1| (_ BitVec 32))) (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (bvslt |v_ULTIMATE.start_mkdup_~i~0#1_14| |ULTIMATE.start_finddup_~n#1|) (bvule (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))))))) (and (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#i~2#1.base|))) (exists ((|v_ULTIMATE.start_mkdup_~i~0#1_14| (_ BitVec 32)) (|ULTIMATE.start_finddup_~n#1| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~i~0#1_14| |ULTIMATE.start_finddup_~n#1|) (bvule (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))))))) (and (exists ((|v_ULTIMATE.start_mkdup_~i~0#1_14| (_ BitVec 32)) (|ULTIMATE.start_finddup_~n#1| (_ BitVec 32))) (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (bvslt |v_ULTIMATE.start_mkdup_~i~0#1_14| |ULTIMATE.start_finddup_~n#1|) (bvule (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)))))) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv4 64) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))))) (and (exists ((|ULTIMATE.start_main_~#j~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#j~2#1.base|))) (exists ((|v_ULTIMATE.start_mkdup_~i~0#1_14| (_ BitVec 32)) (|ULTIMATE.start_finddup_~n#1| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~i~0#1_14| |ULTIMATE.start_finddup_~n#1|) (bvule (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))))))) (and (exists ((|v_ULTIMATE.start_mkdup_~i~0#1_14| (_ BitVec 32)) (|ULTIMATE.start_finddup_~n#1| (_ BitVec 32))) (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|))) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (bvslt |v_ULTIMATE.start_mkdup_~i~0#1_14| |ULTIMATE.start_finddup_~n#1|) (bvule (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |v_ULTIMATE.start_mkdup_~i~0#1_14|)))))) (exists ((|ULTIMATE.start_main_~#j~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#j~2#1.base|))) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)) (not (= |ULTIMATE.start_finddup_~a#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_finddup_~a#1.base|))))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_finddup_~a#1.base| (_ bv0 64))) (= |ULTIMATE.start_finddup_~a#1.offset| (_ bv0 64)) (= (_ bv0 32) |ULTIMATE.start_finddup_~i~1#1|) (let ((.cse2 (select |#length| |ULTIMATE.start_finddup_~a#1.base|))) (let ((.cse1 (exists ((|ULTIMATE.start_main_~#j~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#j~2#1.base|)))) (.cse0 (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (= .cse2 (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|))) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|))))) (or (and (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#i~2#1.base|)) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (not (= |ULTIMATE.start_finddup_~a#1.base| |ULTIMATE.start_main_~#i~2#1.base|)) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)) (not (= |ULTIMATE.start_finddup_~a#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (not (= |ULTIMATE.start_main_~#i~2#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)))) .cse0) (and .cse1 (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (let ((.cse4 (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64))) (.cse3 (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|)))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= .cse2 .cse3) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|) (= .cse4 (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= .cse4 .cse3))))) (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32))) (let ((.cse6 (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|)))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32))) (let ((.cse5 (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)))) (and (= .cse5 (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= .cse5 .cse6)))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (not (= |ULTIMATE.start_main_~#i~2#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#i~2#1.base|)) (not (= |ULTIMATE.start_finddup_~a#1.base| |ULTIMATE.start_main_~#i~2#1.base|)))) (= .cse2 .cse6) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|)))) (and (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv4 64) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (not (= |ULTIMATE.start_finddup_~a#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)))) .cse0) (and .cse1 .cse0 (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)) (not (= |ULTIMATE.start_finddup_~a#1.base| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))))) (and (exists ((|ULTIMATE.start_mkdup_~n#1| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32))) (let ((.cse7 (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_mkdup_~n#1|)))) (and (bvslt |ULTIMATE.start_mkdup_~n#1| (_ bv1073741824 32)) (= .cse2 .cse7) (bvslt (_ bv0 32) |ULTIMATE.start_mkdup_~n#1|) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) .cse7)))) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv4 64) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))))) (= (_ bv4 64) .cse2)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_43983c49_5ecbb114_Treesizes_46_22() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_append_~head#1.offset", "ULTIMATE.start_sll_append_~head#1.base"),
		};
		final String formulaAsString = "(and (or (and (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (= (_ bv12 64) (select |#length| |node_create_~temp~0#1.base|))) (= (select |#length| |ULTIMATE.start_sll_append_~head#1.base|) (_ bv12 64))) (and (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (= (_ bv12 64) (select |#length| |node_create_~temp~0#1.base|))) (= (select |#length| |ULTIMATE.start_sll_append_~head#1.base|) (_ bv8 64))) (and (= (select |#length| |ULTIMATE.start_sll_append_~head#1.base|) (_ bv12 64)) (exists ((v_prenex_1 (_ BitVec 64))) (and (= (_ bv12 64) (select |#length| v_prenex_1)) (not (= v_prenex_1 |ULTIMATE.start_sll_append_~head#1.base|)))))) (= (_ bv0 64) |ULTIMATE.start_sll_append_~head#1.offset|))";
		final String expectedResultAsString = "(and (let ((.cse0 (select |#length| |ULTIMATE.start_sll_append_~head#1.base|))) (or (= .cse0 (_ bv12 64)) (and (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (= (_ bv12 64) (select |#length| |node_create_~temp~0#1.base|))) (= .cse0 (_ bv8 64))))) (= (_ bv0 64) |ULTIMATE.start_sll_append_~head#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_44351ebc_1bc281d3_Treesizes_25_19() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~path1_len~0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~path1~0.offset", "~path1~0.base"),
		};
		final String formulaAsString = "(and (exists ((~output_buf~0.base (_ BitVec 64))) (= (_ bv200 64) (select |#length| ~output_buf~0.base))) (bvsgt ~path1_len~0 (_ bv0 32)) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (bvslt ~path1_len~0 (_ bv200 32)) (= (_ bv0 64) ~path1~0.offset))";
		final String expectedResultAsString = "(and (bvsgt ~path1_len~0 (_ bv0 32)) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (bvslt ~path1_len~0 (_ bv200 32)) (= (_ bv0 64) ~path1~0.offset))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4563aaeb_e885fde1_Treesizes_83_47() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (forall ((v_ArrVal_679 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_679) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_456ce5b2_bb26a737_Treesizes_33_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~length3~0#1", "ULTIMATE.start_main_~i~1#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetString2~0#1.offset", "ULTIMATE.start_main_~nondetString2~0#1.base"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_main_~i~1#1| (_ bv1 32)) (bvule (_ bv2 64) (select |#length| |ULTIMATE.start_main_~nondetString2~0#1.base|)) (exists ((|v_ULTIMATE.start_main_~length2~0#1_20| (_ BitVec 32))) (and (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_20|) (select |#length| |ULTIMATE.start_main_~nondetString2~0#1.base|)) (not (bvsgt |ULTIMATE.start_main_~length3~0#1| |v_ULTIMATE.start_main_~length2~0#1_20|)))) (not (bvslt |ULTIMATE.start_main_~length3~0#1| (_ bv1 32))) (bvslt (_ bv1 32) (bvadd |ULTIMATE.start_main_~length3~0#1| (_ bv4294967295 32))) (= (_ bv0 64) |ULTIMATE.start_main_~nondetString2~0#1.offset|))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_~i~1#1| (_ bv1 32)) (exists ((|v_ULTIMATE.start_main_~length2~0#1_20| (_ BitVec 32))) (and (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_20|) (select |#length| |ULTIMATE.start_main_~nondetString2~0#1.base|)) (not (bvsgt |ULTIMATE.start_main_~length3~0#1| |v_ULTIMATE.start_main_~length2~0#1_20|)))) (not (bvslt |ULTIMATE.start_main_~length3~0#1| (_ bv1 32))) (bvslt (_ bv1 32) (bvadd |ULTIMATE.start_main_~length3~0#1| (_ bv4294967295 32))) (= (_ bv0 64) |ULTIMATE.start_main_~nondetString2~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_45aae351_8d357a6a_Treesizes_60_35() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "#StackHeapBarrier", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (forall ((v_ArrVal_1671 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1670 (Array (_ BitVec 64) (_ BitVec 64)))) (bvult (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1670) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1670) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1671) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |#StackHeapBarrier|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~head~0#1.base| |#StackHeapBarrier|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~new_head~0#1.base| |#StackHeapBarrier|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~head~0#1.base| |#StackHeapBarrier|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~new_head~0#1.base| |#StackHeapBarrier|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_47221da1_62dae0f8_Treesizes_29_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "#StackHeapBarrier", "ULTIMATE.start_main_~#s~0#1.base"),
		};
		final String formulaAsString = "(and (bvugt |ULTIMATE.start_main_~#s~0#1.base| |#StackHeapBarrier|) (exists ((|v_node_create_~temp~0#1.base_20| (_ BitVec 64))) (and (bvult |v_node_create_~temp~0#1.base_20| |#StackHeapBarrier|) (not (= (_ bv0 64) |v_node_create_~temp~0#1.base_20|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#s~0#1.base|))) (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |node_create_~temp~0#1.base|)) (bvult |node_create_~temp~0#1.base| |#StackHeapBarrier|))))";
		final String expectedResultAsString = "(and (bvugt |ULTIMATE.start_main_~#s~0#1.base| |#StackHeapBarrier|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#s~0#1.base|))) (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |node_create_~temp~0#1.base|)) (bvult |node_create_~temp~0#1.base| |#StackHeapBarrier|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4790a0e0_41b33a46_Treesizes_62_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~array~0#1.base", "ULTIMATE.start_entry_point_~array~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv24 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv32 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (exists ((|v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv24 64))) (= (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv0 64)) (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv48 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_4|) (_ bv32 64))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv48 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|))) (and (= (_ bv0 64) (select .cse0 (_ bv24 64))) (= (_ bv0 64) (select .cse0 (_ bv32 64))) (= (_ bv0 64) (select .cse0 (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv0 64) (select .cse0 (_ bv48 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4790a0e0_b42b03c2_Treesizes_43_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~array~0#1.base", "ULTIMATE.start_entry_point_~array~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv24 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv32 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (exists ((|ULTIMATE.start_entry_point_~i~2#1| (_ BitVec 32))) (= (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (bvmul (_ bv8 64) ((_ sign_extend 32) |ULTIMATE.start_entry_point_~i~2#1|))) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv48 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#1.offset| |ULTIMATE.start_entry_point_~array~0#1.base|))) (and (= (_ bv0 64) (select .cse0 (_ bv24 64))) (= (_ bv0 64) (select .cse0 (_ bv32 64))) (= (_ bv0 64) (select .cse0 (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv0 64) (select .cse0 (_ bv48 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_47a7c37a_27ee109c_Treesizes_64_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_initCtxMapAddr_~ctx#1.base", "ULTIMATE.start_initCtxMapAddr_~ctx#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_initCtxMapAddr_~ctx#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (not (bvsgt (select (select |#memory_int#0| |v_ULTIMATE.start_initCtxMapAddr_~ctx#1.base_BEFORE_CALL_5|) (_ bv0 64)) (_ bv50 32))) (= (bvmul (_ bv2 32) (select (select |#memory_int#0| |v_ULTIMATE.start_initCtxMapAddr_~ctx#1.base_BEFORE_CALL_5|) (_ bv0 64))) (select (select |#memory_int#0| |v_ULTIMATE.start_initCtxMapAddr_~ctx#1.base_BEFORE_CALL_5|) (_ bv4 64))) (not (bvslt (select (select |#memory_int#0| |v_ULTIMATE.start_initCtxMapAddr_~ctx#1.base_BEFORE_CALL_5|) (_ bv0 64)) (_ bv5 32))))) (not (bvsgt (select (select |#memory_int#0| |ULTIMATE.start_initCtxMapAddr_~ctx#1.base|) (_ bv0 64)) (_ bv50 32))) (= (bvmul (_ bv2 32) (select (select |#memory_int#0| |ULTIMATE.start_initCtxMapAddr_~ctx#1.base|) (_ bv0 64))) (select (select |#memory_int#0| |ULTIMATE.start_initCtxMapAddr_~ctx#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_initCtxMapAddr_~ctx#1.offset|) (not (bvslt (select (select |#memory_int#0| |ULTIMATE.start_initCtxMapAddr_~ctx#1.base|) (_ bv0 64)) (_ bv5 32))))";
		final String expectedResultAsString = "(let ((.cse1 (select |#memory_int#0| |ULTIMATE.start_initCtxMapAddr_~ctx#1.base|))) (let ((.cse0 (select .cse1 (_ bv0 64)))) (and (not (bvsgt .cse0 (_ bv50 32))) (= (bvmul (_ bv2 32) .cse0) (select .cse1 (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_initCtxMapAddr_~ctx#1.offset|) (not (bvslt .cse0 (_ bv5 32))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_487daf00_c7e33ea5_Treesizes_38_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodB2GSink_~#buffer~1#1.base_16| (_ BitVec 64)) (|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodB2GSink_~#buffer~1#1.base_16|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_9|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodB2GSink_~#buffer~1#1.base_16| (_ bv0 1)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17|)) (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_51b_goodG2BSink_~#buffer~0#1.base_17| (_ bv0 1)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_48f10a35_31b32acf_Treesizes_57_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
		};
		final String formulaAsString = "(and (or (forall ((|v_ldv_malloc_#res.base_6| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ldv_malloc_#res.base_6|)))) (forall ((|v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2| (_ BitVec 64))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2|))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2|))))))) (forall ((|v_ldv_malloc_#res.base_6| (_ BitVec 64))) (or (= (_ bv0 64) |v_ldv_malloc_#res.base_6|) (not (= (_ bv0 1) (select |#valid| |v_ldv_malloc_#res.base_6|))) (forall ((|v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (v_DerPreprocessor_2 (_ BitVec 1))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ldv_malloc_#res.base_6| v_DerPreprocessor_2) |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2|))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2|)))))))))";
		final String expectedResultAsString = "(forall ((|v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2| (_ BitVec 64))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2|))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_2|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_49284b3e_5ec232d2_Treesizes_326_115() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~head~1#1.offset", "ULTIMATE.start_main_~head~1#1.base", "ULTIMATE.start_main_~ptr~0#1.base", "ULTIMATE.start_main_~ptr~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (or (and (not (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.base|)) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (exists ((v_arrayElimCell_51 (_ BitVec 64))) (and (not (= v_arrayElimCell_51 |ULTIMATE.start_main_~head~1#1.base|)) (= (select (select |#memory_int#2| v_arrayElimCell_51) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|)))) (and (or (exists ((v_prenex_3 (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| v_prenex_3) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (not (= (_ bv0 64) v_prenex_3)) (not (= v_prenex_3 |ULTIMATE.start_main_~head~1#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| v_prenex_3) (_ bv0 64))))) (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|)) (not (= |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)))))) (and (not (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.base|)) (exists ((v_arrayElimCell_51 (_ BitVec 64))) (and (not (= v_arrayElimCell_51 |ULTIMATE.start_main_~head~1#1.base|)) (= (select (select |#memory_int#2| v_arrayElimCell_51) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|))))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~ptr~0#1.base|)) (and (exists ((v_prenex_3 (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| v_prenex_3) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (not (= (_ bv0 64) v_prenex_3)) (not (= v_prenex_3 |ULTIMATE.start_main_~head~1#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| v_prenex_3) (_ bv0 64))))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (exists ((v_arrayElimCell_51 (_ BitVec 64))) (= (select |#memory_int#2| v_arrayElimCell_51) (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)))))) (and (exists ((v_prenex_3 (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| v_prenex_3) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (not (= (_ bv0 64) v_prenex_3)) (not (= v_prenex_3 |ULTIMATE.start_main_~head~1#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| v_prenex_3) (_ bv0 64))))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|)) (and (not (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.base|)) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (exists ((v_arrayElimCell_51 (_ BitVec 64))) (and (not (= v_arrayElimCell_51 |ULTIMATE.start_main_~head~1#1.base|)) (= (select (select |#memory_int#2| v_arrayElimCell_51) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (= (select |#memory_int#2| v_arrayElimCell_51) (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64))))))) (and (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|)) (not (= |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)))))) (= (select (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64))) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|)) (and (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|)) (not (= |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)))))) (= (select (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64))) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (exists ((v_arrayElimCell_51 (_ BitVec 64))) (= (select |#memory_int#2| v_arrayElimCell_51) (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64))))))) (= |ULTIMATE.start_main_~head~1#1.base| |ULTIMATE.start_main_~ptr~0#1.base|) (= |ULTIMATE.start_main_~ptr~0#1.offset| (_ bv0 64)) (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.offset|) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) (_ bv0 64)))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_~head~1#1.base| |ULTIMATE.start_main_~ptr~0#1.base|) (= |ULTIMATE.start_main_~ptr~0#1.offset| (_ bv0 64)) (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.offset|) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) (_ bv0 64)) (let ((.cse1 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)))) (let ((.cse0 (= .cse1 |ULTIMATE.start_main_~head~1#1.base|))) (or (and (not (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.base|)) .cse0 (exists ((v_arrayElimCell_51 (_ BitVec 64))) (and (not (= v_arrayElimCell_51 |ULTIMATE.start_main_~head~1#1.base|)) (= (select (select |#memory_int#2| v_arrayElimCell_51) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|)))) (and .cse0 (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64))) (not (= |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| |ULTIMATE.start_main_~head~1#1.base|)) (not (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|))))) (and (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|)) (not (= |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| .cse1)))) (= (select (select |#memory_int#2| .cse1) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_49425158_a0cbc2e_Treesizes_59_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "check_~x"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "check_~a.base", "check_~a.offset"),
		};
		final String formulaAsString = "(and (exists ((v_check_~a.base_BEFORE_CALL_2 (_ BitVec 64)) (check_~y (_ BitVec 32))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) (bvadd (_ bv1 32) check_~y))) (select |#length| v_check_~a.base_BEFORE_CALL_2)) (not (bvsge (_ bv0 32) check_~y)) (bvslt (bvadd (_ bv1 32) check_~y) (_ bv1073741824 32)) (bvsge (bvadd (_ bv1 32) check_~y) (_ bv0 32)))) (exists ((check_~y (_ BitVec 32))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) (bvadd (_ bv1 32) check_~y))) (select |#length| check_~a.base)) (not (bvsge (_ bv0 32) check_~y)) (bvslt (bvadd (_ bv1 32) check_~y) (_ bv1073741824 32)) (bvsge (bvadd (_ bv1 32) check_~y) (_ bv0 32)))) (= (_ bv0 64) check_~a.offset) (= (_ bv0 32) check_~x))";
		final String expectedResultAsString = "(and (exists ((check_~y (_ BitVec 32))) (let ((.cse0 (bvadd (_ bv1 32) check_~y))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) .cse0)) (select |#length| check_~a.base)) (not (bvsge (_ bv0 32) check_~y)) (bvslt .cse0 (_ bv1073741824 32)) (bvsge .cse0 (_ bv0 32))))) (= (_ bv0 64) check_~a.offset) (= (_ bv0 32) check_~x))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4c11826b_64cea646_Treesizes_9_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~back~0", "~front~0"),
		};
		final String formulaAsString = "(= (bvmul (_ bv4 64) ((_ sign_extend 32) ~back~0)) (bvmul (_ bv4 64) ((_ sign_extend 32) ~front~0)))";
		final String expectedResultAsString = "(= ~back~0 ~front~0)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4dd0bf6a_c41757b4_Treesizes_90_47() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
		};
		final String formulaAsString = "(and (forall ((v_ArrVal_3936 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_3937 (Array (_ BitVec 64) (_ BitVec 32)))) (or (not (= v_ArrVal_3936 (store (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv16 64)) (select v_ArrVal_3936 (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv16 64)))))) (= (_ bv0 32) (select (select (store (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_3936) |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_3937) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv24 64)))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv24 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv24 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv24 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv24 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4dd0bf6a_c56a3c6e_Treesizes_58_47() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv24 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv24 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv24 64))) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv24 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4deac938_12522fc4_Treesizes_45_45() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gl_insert_~node~0#1.base", "~#gl_list~0.offset", "~#gl_list~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((v_ArrVal_929 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv8 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_929) |~#gl_list~0.base|) |~#gl_list~0.offset|)) (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_929) |~#gl_list~0.base|) |~#gl_list~0.offset|)))) (forall ((v_ArrVal_930 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_929 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_929) |~#gl_list~0.base|) |~#gl_list~0.offset|)) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_930) |~#gl_list~0.base|) |~#gl_list~0.offset|)))))";
		final String expectedResultAsString = "(and (forall ((v_ArrVal_860 (Array (_ BitVec 64) (_ BitVec 64)))) (let ((.cse0 (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|))) (bvule (bvadd (_ bv8 64) .cse0) (bvadd (_ bv16 64) .cse0)))) (forall ((v_ArrVal_861 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_860 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|)) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_gl_insert_~node~0#1.base| v_ArrVal_861) |~#gl_list~0.base|) |~#gl_list~0.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_4e06737b_9b9e32ed_Treesizes_24_11() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_4| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_3| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_4|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_3|))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_50f66dc2_8304f8b7_Treesizes_47_30() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~len~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (= (_ bv2 32) |ULTIMATE.start_main_~len~0#1|) (forall ((v_ArrVal_1440 (Array (_ BitVec 64) (_ BitVec 32)))) (= (select (select (store |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1440) |ULTIMATE.start_main_~s~0#1.base|) |ULTIMATE.start_main_~s~0#1.offset|) |ULTIMATE.start_main_~len~0#1|)) (= (_ bv2 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~s~0#1.base|) (_ bv0 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (= (_ bv2 32) |ULTIMATE.start_main_~len~0#1|) (= (_ bv2 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~s~0#1.base|) (_ bv0 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5116adf_f492aa0a_Treesizes_63_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_update_at_~head#1.offset", "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base", "ULTIMATE.start_dll_update_at_~head#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_dll_update_at_~head#1.base| |ULTIMATE.start_main_~s~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64))))) (= (_ bv0 64) |ULTIMATE.start_dll_update_at_~head#1.offset|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)) (forall ((v_ArrVal_1410 (_ BitVec 1)) (v_ArrVal_1407 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |ULTIMATE.start_main_~s~0#1.base| v_ArrVal_1410) (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_update_at_~head#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_update_at_~head#1.offset|)) v_ArrVal_1407) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_dll_update_at_~head#1.base| |ULTIMATE.start_main_~s~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= (_ bv0 64) |ULTIMATE.start_dll_update_at_~head#1.offset|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5321832a_4defd248_Treesizes_63_46() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G2_~data~1#1.base_52| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B2_#t~malloc76#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8| (_ BitVec 64))) (and (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52| (_ bv0 1)) |v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodG2B2_#t~malloc76#1.base_8| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52| (_ bv0 1)) |v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ bv0 1)) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52| (_ bv0 1)) |v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodG2B2_#t~malloc76#1.base_8|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G2_~data~1#1.base_52| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8| (_ BitVec 64))) (let ((.cse1 (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65| (_ bv0 1)))) (let ((.cse0 (store .cse1 |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52| (_ bv0 1)))) (and (= (store .cse0 |v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65|)) (= (_ bv0 1) (select .cse1 |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G2_~data~1#1.base_52|)) (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_goodG2B1_#t~malloc75#1.base_8|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G1_~data~0#1.base_65|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_55307477_3869674_Treesizes_69_53() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_finddup_~n#1", "ULTIMATE.start_finddup_~i~1#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_finddup_~a#1.offset", "ULTIMATE.start_finddup_~a#1.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_finddup_~a#1.base| (_ bv0 64))) (= |ULTIMATE.start_finddup_~a#1.offset| (_ bv0 64)) (= (_ bv0 32) |ULTIMATE.start_finddup_~i~1#1|) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvsge |ULTIMATE.start_finddup_~n#1| (_ bv0 32)) (or (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#i~2#1.base|)))) (and (= (select |#length| |ULTIMATE.start_finddup_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))) (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64)) (v_DerPreprocessor_7 (_ BitVec 64)) (|ULTIMATE.start_main_~#j~2#1.base| (_ BitVec 64))) (and (not (= |ULTIMATE.start_finddup_~a#1.base| |ULTIMATE.start_main_~#i~2#1.base|)) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#j~2#1.base|)) (= v_DerPreprocessor_7 (select (store (store |#length| |ULTIMATE.start_main_~#i~2#1.base| v_DerPreprocessor_7) |ULTIMATE.start_main_~#j~2#1.base| (_ bv4 64)) |ULTIMATE.start_main_~#i~2#1.base|))))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_finddup_~a#1.base|))))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_finddup_~a#1.base| (_ bv0 64))) (= |ULTIMATE.start_finddup_~a#1.offset| (_ bv0 64)) (= (_ bv0 32) |ULTIMATE.start_finddup_~i~1#1|) (let ((.cse1 (select |#length| |ULTIMATE.start_finddup_~a#1.base|))) (let ((.cse0 (= .cse1 (bvmul ((_ zero_extend 32) |ULTIMATE.start_finddup_~n#1|) (_ bv4 64))))) (or (and .cse0 (exists ((|ULTIMATE.start_main_~#j~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#j~2#1.base|)))) (and .cse0 (exists ((|ULTIMATE.start_main_~#i~2#1.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_main_~#i~2#1.base|)))) (= (_ bv4 64) .cse1)))) (bvslt |ULTIMATE.start_finddup_~n#1| (_ bv1073741824 32)) (bvsge |ULTIMATE.start_finddup_~n#1| (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5549fe3e_376526f7_Treesizes_149_109() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#myStruct~1#1.base"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodB2GSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= |#valid| (store (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodB2GSink_~#myStruct#1.base_14| (_ bv0 1))) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= (_ bv0 1) (select (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodB2GSink_~#myStruct#1.base_14|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)))) (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodB2GSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= |#valid| (store (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodB2GSink_~#myStruct#1.base_14| (_ bv0 1))) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= (_ bv0 1) (select (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodB2GSink_~#myStruct#1.base_14|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)))))";
		final String expectedResultAsString = "(or (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (let ((.cse1 (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1))) (.cse0 (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)))) (and (not (= |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)) (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (store .cse1 |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |#valid|) (= (_ bv0 1) (select .cse1 |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)) (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|))))) (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (let ((.cse3 (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1))) (.cse2 (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse2 |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (store .cse3 |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |#valid|) (= (_ bv0 1) (select .cse3 |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)) (= (_ bv0 1) (select .cse2 |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5631c76b_5b5da04d_Treesizes_19_9() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_free_16_~p#1.base_8| (_ BitVec 64))) (and (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_free_16_~p#1.base_8| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_free_16_~p#1.base_8|)))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| (_ bv0 64))))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |#valid| (_ bv0 64))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5631c76b_cdef14a0_Treesizes_12_9() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(and (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| (_ bv0 64) (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| (_ bv0 64))))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |#valid| (_ bv0 64))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5b47e596_26e1045c_Treesizes_92_65() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~n~0#1", "ULTIMATE.start_mkdup_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_mkdup_~a#1.base", "ULTIMATE.start_mkdup_~a#1.offset"),
		};
		final String formulaAsString = "(and (= (select |#length| |ULTIMATE.start_main_~a~0#1.base|) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_main_~n~0#1|))) (bvsle (_ bv0 32) |ULTIMATE.start_mkdup_~i~0#1|) (= (_ bv0 64) |ULTIMATE.start_mkdup_~a#1.offset|) (bvslt |ULTIMATE.start_mkdup_~i~0#1| |ULTIMATE.start_main_~n~0#1|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23| (_ BitVec 64)) (|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2| (_ BitVec 32))) (and (bvslt (_ bv0 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2| (_ bv1073741824 32)))) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_mkdup_~a#1.base|) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)))) (bvslt |ULTIMATE.start_main_~n~0#1| (_ bv1073741824 32)) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))))";
		final String expectedResultAsString = "(and (= (select |#length| |ULTIMATE.start_main_~a~0#1.base|) (bvmul (_ bv4 64) ((_ zero_extend 32) |ULTIMATE.start_main_~n~0#1|))) (bvsle (_ bv0 32) |ULTIMATE.start_mkdup_~i~0#1|) (= (_ bv0 64) |ULTIMATE.start_mkdup_~a#1.offset|) (bvslt |ULTIMATE.start_mkdup_~i~0#1| |ULTIMATE.start_main_~n~0#1|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_mkdup_~a#1.base|) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)))) (bvslt |ULTIMATE.start_main_~n~0#1| (_ bv1073741824 32)) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5be18d09_bfefc064_Treesizes_19_11() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~list~0#1.offset", "ULTIMATE.start_main_~list~0#1.base"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_main_~end~0#1.base| (_ BitVec 64))) (= (select (select |#memory_int#2| |ULTIMATE.start_main_~end~0#1.base|) (_ bv8 64)) (_ bv1 32))) (= (_ bv1 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~list~0#1.offset|))";
		final String expectedResultAsString = "(and (= (_ bv1 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~list~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5c955bdf_ee236742_Treesizes_55_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~3#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodB2GSink_~#buffer~1#1.base_17| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodB2GSink_~#buffer~1#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_17| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodB2GSink_~#buffer~1#1.base_17|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~3#1.base_17|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16|))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_rand_63b_goodG2BSink_~#buffer~0#1.base_16|)))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5e672e3a_3fffb978_Treesizes_174_44() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_circular_create_~last~0#1.offset", "ULTIMATE.start_sll_circular_create_~new_head~0#1.offset", "ULTIMATE.start_sll_circular_create_~new_head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)) (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)))) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64))))) (forall ((v_ArrVal_696 (Array (_ BitVec 64) (_ BitVec 64)))) (or (forall ((v_ArrVal_694 (_ BitVec 64)) (|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (forall ((v_ArrVal_697 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) v_ArrVal_694)) |ULTIMATE.start_sll_circular_create_~last~0#1.base| v_ArrVal_697) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|)) (= (bvadd (_ bv1 1) (select |#valid| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| v_ArrVal_696) |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| v_ArrVal_696) |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|))) (_ bv0 1)))) (not (= (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) (select v_ArrVal_696 (bvadd (_ bv8 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|))) v_ArrVal_696)))) (forall ((v_ArrVal_696 (Array (_ BitVec 64) (_ BitVec 64)))) (or (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (= (bvadd (_ bv1 1) (select |#valid| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| v_ArrVal_696) |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| v_ArrVal_696) |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|))) (_ bv0 1)) (= |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| v_ArrVal_696) |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base| v_ArrVal_696) |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|)))) (not (= (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) (select v_ArrVal_696 (bvadd (_ bv8 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|))) v_ArrVal_696)))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)))) (and (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)) (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5e672e3a_aa52e5b9_Treesizes_112_44() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_circular_create_~last~0#1.offset", "ULTIMATE.start_sll_circular_create_~new_head~0#1.offset", "ULTIMATE.start_sll_circular_create_~new_head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (forall ((v_ArrVal_697 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| v_ArrVal_697) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|)))))) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)) (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)))) (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (= (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|)))))) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)))) (and (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|) (_ bv0 64)) (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_circular_create_~new_head~0#1.base|))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_5e6a5f69_100edd9b_Treesizes_61_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (forall ((v_ArrVal_679 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_679) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_60691bf0_8e9ee662_Treesizes_22_11() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~p~0#1.base"),
		};
		final String formulaAsString = "(or (forall ((|v_ULTIMATE.start_entry_point_#t~ret43#1.base_16| (_ BitVec 64)) (v_ArrVal_66 (_ BitVec 1))) (or (= (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_entry_point_#t~ret43#1.base_16| v_ArrVal_66) |ULTIMATE.start_entry_point_~p~0#1.base|)) (_ bv0 1)) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_entry_point_#t~ret43#1.base_16|))))) (= |ULTIMATE.start_entry_point_~p~0#1.base| (_ bv0 64)))";
		final String expectedResultAsString = "(or (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_entry_point_~p~0#1.base|))) (= |ULTIMATE.start_entry_point_~p~0#1.base| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6080159c_4bf3f2e_Treesizes_53_53() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~head~1#1.offset", "ULTIMATE.start_main_~head~1#1.base", "ULTIMATE.start_main_~ptr~0#1.base", "ULTIMATE.start_main_~ptr~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (or (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~ptr~0#1.base|) (and (= (select (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64))) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64))))))) (= |ULTIMATE.start_main_~head~1#1.base| |ULTIMATE.start_main_~ptr~0#1.base|) (= |ULTIMATE.start_main_~ptr~0#1.offset| (_ bv0 64)) (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.offset|) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) (_ bv0 64)))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_~head~1#1.base| |ULTIMATE.start_main_~ptr~0#1.base|) (let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)))) (or (= .cse0 |ULTIMATE.start_main_~head~1#1.base|) (and (= (select (select |#memory_int#2| .cse0) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (exists ((|v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23| (_ BitVec 64))) (and (= (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)) |ULTIMATE.start_main_~head~1#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_circular_create_~last~0#1.base_23|) (_ bv0 64)))))))) (= |ULTIMATE.start_main_~ptr~0#1.offset| (_ bv0 64)) (= (_ bv0 64) |ULTIMATE.start_main_~head~1#1.offset|) (= (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~1#1.base|) (_ bv0 64)) (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_639240a9_754520bb_Treesizes_40_40() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~buffer~0.offset", "~buffer~0.base"),
		};
		final String formulaAsString = "(and (forall ((v_arrayElimCell_27 (_ BitVec 32)) (v_arrayElimCell_28 (_ BitVec 32))) (or (bvult (_ bv0 64) (bvadd (_ bv18446744073709551614 64) (concat v_arrayElimCell_28 v_arrayElimCell_27))) (bvule (bvadd (_ bv18446744073709551615 64) ~buffer~0.offset (concat v_arrayElimCell_28 v_arrayElimCell_27)) (bvadd ~buffer~0.offset (concat v_arrayElimCell_28 v_arrayElimCell_27))))) (forall ((v_arrayElimCell_27 (_ BitVec 32)) (v_arrayElimCell_28 (_ BitVec 32))) (or (bvult (_ bv0 64) (bvadd (_ bv18446744073709551614 64) (concat v_arrayElimCell_28 v_arrayElimCell_27))) (bvule (bvadd ~buffer~0.offset (concat v_arrayElimCell_28 v_arrayElimCell_27)) (select |#length| ~buffer~0.base)))))";
		final String expectedResultAsString = "(and (forall ((v_arrayElimCell_21 (_ BitVec 32)) (v_arrayElimCell_20 (_ BitVec 32))) (let ((.cse0 (concat v_arrayElimCell_21 v_arrayElimCell_20))) (or (bvult (_ bv0 64) (bvadd .cse0 (_ bv18446744073709551614 64))) (bvule (bvadd .cse0 (_ bv18446744073709551615 64) ~buffer~0.offset) (bvadd .cse0 ~buffer~0.offset))))) (forall ((v_arrayElimCell_21 (_ BitVec 32)) (v_arrayElimCell_20 (_ BitVec 32))) (let ((.cse1 (concat v_arrayElimCell_21 v_arrayElimCell_20))) (or (bvult (_ bv0 64) (bvadd .cse1 (_ bv18446744073709551614 64))) (bvule (bvadd .cse1 ~buffer~0.offset) (select |#length| ~buffer~0.base))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_63d426e9_426a9cdd_Treesizes_16_10() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "old(#memory_int#1)", "#memory_int#1"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_ldv_kobject_create_~kobj~1#1.base_BEFORE_CALL_10| (_ BitVec 64))) (= (_ bv28 64) (select |#length| |v_ULTIMATE.start_ldv_kobject_create_~kobj~1#1.base_BEFORE_CALL_10|))) (exists ((|v_ULTIMATE.start_entry_point_~kobj~2#1.base_BEFORE_CALL_11| (_ BitVec 64))) (= (_ bv28 64) (select |#length| |v_ULTIMATE.start_entry_point_~kobj~2#1.base_BEFORE_CALL_11|))) (= |#memory_int#1| |old(#memory_int#1)|))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_ldv_kobject_create_~kobj~1#1.base_BEFORE_CALL_10| (_ BitVec 64))) (= (_ bv28 64) (select |#length| |v_ULTIMATE.start_ldv_kobject_create_~kobj~1#1.base_BEFORE_CALL_10|))) (= |#memory_int#1| |old(#memory_int#1)|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_63e983a_bdba357f_Treesizes_44_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_call_cmp_antisymmetry_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (= (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1|)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_20| (_ BitVec 64))) (and (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_20|) (_ bv18446744073709551615 64)) (_ bv199 64)) (not (= (_ bv0 64) |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_20|)) (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_20|) (_ bv18446744073709551615 64)) (_ bv0 64)))) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv199 64)) (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv0 64)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (= (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1|)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv199 64)) (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_64aa181f_7a2aafc0_Treesizes_71_48() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base", "ULTIMATE.start_main_~p~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64))))) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|) (forall ((v_ArrVal_429 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_main_~p~0#1.offset|)) v_ArrVal_429) |ULTIMATE.start_main_~a~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_main_~a~0#1.offset|)))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))) (= (_ bv0 64) |ULTIMATE.start_main_~p~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (not (= (_ bv0 64) .cse0)) (= (_ bv0 64) |ULTIMATE.start_main_~p~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_66fdddd0_25d10992_Treesizes_78_49() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "#StackHeapBarrier", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (forall ((v_ArrVal_1671 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1670 (Array (_ BitVec 64) (_ BitVec 64)))) (bvult (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1670) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1670) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1671) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |#StackHeapBarrier|)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~head~0#1.base| |#StackHeapBarrier|) (bvult (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |#StackHeapBarrier|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~new_head~0#1.base| |#StackHeapBarrier|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~head~0#1.base| |#StackHeapBarrier|) (bvult .cse0 |#StackHeapBarrier|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (bvult |ULTIMATE.start_dll_create_~new_head~0#1.base| |#StackHeapBarrier|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_671981a_abe126ea_Treesizes_62_55() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_lcp_~l~0#1", "ULTIMATE.start_lcp_~y#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_lcp_~a#1.offset", "ULTIMATE.start_lcp_~a#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_lcp_~a#1.offset|) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32)))) (exists ((|ULTIMATE.start_lcp_~x#1| (_ BitVec 32)) (|ULTIMATE.start_lcp_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_lcp_~y#1| |ULTIMATE.start_lcp_~n#1|) (bvsge |ULTIMATE.start_lcp_~x#1| (_ bv0 32)) (bvslt (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~y#1|) |ULTIMATE.start_lcp_~n#1|) (bvule (bvadd (_ bv4 64) (bvmul ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~x#1|)) (_ bv4 64))) (select |#length| |ULTIMATE.start_lcp_~a#1.base|)) (= (select |#length| |ULTIMATE.start_lcp_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_lcp_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_lcp_~n#1| (_ bv1073741824 32)))) (= (_ bv1 32) |ULTIMATE.start_lcp_~l~0#1|) (bvsge |ULTIMATE.start_lcp_~y#1| (_ bv0 32)))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_lcp_~x#1| (_ BitVec 32)) (|ULTIMATE.start_lcp_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_lcp_~y#1| |ULTIMATE.start_lcp_~n#1|) (bvslt |ULTIMATE.start_lcp_~x#1| |ULTIMATE.start_lcp_~n#1|) (bvslt (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~y#1|) |ULTIMATE.start_lcp_~n#1|) (= (select |#length| |ULTIMATE.start_lcp_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_lcp_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_lcp_~n#1| (_ bv1073741824 32)) (bvslt (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~x#1|) |ULTIMATE.start_lcp_~n#1|))) (= (_ bv0 64) |ULTIMATE.start_lcp_~a#1.offset|) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32)))) (= (_ bv1 32) |ULTIMATE.start_lcp_~l~0#1|) (bvsge |ULTIMATE.start_lcp_~y#1| (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6798014e_a1156c23_Treesizes_115_111() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.offset", "ULTIMATE.start_dll_circular_create_~last~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64))) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_circular_create_~head~0#1.offset| (_ bv0 64)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv20 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64))) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_circular_create_~head~0#1.offset| (_ bv0 64)) (not (= .cse0 |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| .cse0)) (= (_ bv20 64) (select |#length| .cse0)) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= (_ bv0 64) .cse0)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6949b8e2_ce3f10f1_Treesizes_30_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_#t~mem8#1.base"),
		};
		final String formulaAsString = "(and (or (exists ((v_arrayElimIndex_3 (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| v_arrayElimIndex_3)))) (exists ((v_arrayElimCell_31 (_ BitVec 64))) (and (not (= |ULTIMATE.start_main_#t~mem8#1.base| v_arrayElimCell_31)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| v_arrayElimCell_31)))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_#t~mem8#1.base|))))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_#t~mem8#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6b2a63f1_20c43b1f_Treesizes_80_78() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#data~1#1.base", "ULTIMATE.start_goodB2G_~#data~1#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) |ULTIMATE.start_goodB2G_~#data~1#1.offset|))) (exists ((|v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24|)) (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base|)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) |ULTIMATE.start_goodB2G_~#data~1#1.offset|) (select |#valid| (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) |ULTIMATE.start_goodB2G_~#data~1#1.offset|)))) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~1#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) |ULTIMATE.start_goodB2G_~#data~1#1.offset|))) (= (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9|) (_ bv0 1)))))))";
		final String expectedResultAsString = "(let ((.cse2 (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~1#1.base|) |ULTIMATE.start_goodB2G_~#data~1#1.offset|))) (and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ BitVec 64))) (let ((.cse0 (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)))) (let ((.cse1 (store .cse0 |ULTIMATE.start_goodB2G_~#data~1#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_goodB2G_~#data~1#1.base|)) (= |#valid| (store .cse1 .cse2 (select |#valid| .cse2))) (= (_ bv0 1) (select .cse1 .cse2)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24|)) (= (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9|) (_ bv0 1)))))) (not (= (_ bv0 64) .cse2))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6d638424_8722df3f_Treesizes_39_21() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~length~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~arr~0#1.base", "ULTIMATE.start_main_~arr~0#1.offset"),
		};
		final String formulaAsString = "(and (= (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|)) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (not (bvuge ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|) (_ bv536870911 64))) (= |ULTIMATE.start_main_~arr~0#1.offset| (_ bv0 64)) (exists ((|v_ULTIMATE.start_main_~i~0#1_32| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~i~0#1_32| |ULTIMATE.start_main_~length~0#1|)) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~i~0#1_32| (_ bv4294967295 32))))) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)))) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32))))";
		final String expectedResultAsString = "(let ((.cse0 ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|))) (and (= (bvmul (_ bv4 64) .cse0) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (not (bvuge .cse0 (_ bv536870911 64))) (= |ULTIMATE.start_main_~arr~0#1.offset| (_ bv0 64)) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6df53702_fbb066e2_Treesizes_14_5() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_initializeStl_~lastNumber~0#1.offset"),
		};
		final String formulaAsString = "(or (not (bvule (bvadd |ULTIMATE.start_initializeStl_~lastNumber~0#1.offset| (_ bv4 64)) (bvadd |ULTIMATE.start_initializeStl_~lastNumber~0#1.offset| (_ bv12 64)))) (bvule |ULTIMATE.start_initializeStl_~lastNumber~0#1.offset| (bvadd |ULTIMATE.start_initializeStl_~lastNumber~0#1.offset| (_ bv4 64))))";
		final String expectedResultAsString = "(bvule |ULTIMATE.start_initializeStl_~lastNumber~0#1.offset| (bvadd |ULTIMATE.start_initializeStl_~lastNumber~0#1.offset| (_ bv4 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6e408ecf_1a72c042_Treesizes_20_19() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~length1~0#1", "ULTIMATE.start_main_~n~0#1", "ULTIMATE.start_main_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetString1~0#1.offset"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_main_~n~0#1| (_ bv1 32)) (not (bvslt |ULTIMATE.start_main_~length1~0#1| (_ bv1 32))) (not (bvslt (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32)) (_ bv1 32))) (= (_ bv0 64) |ULTIMATE.start_main_~nondetString1~0#1.offset|) (= |ULTIMATE.start_main_~i~0#1| (_ bv0 32)))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_~n~0#1| (_ bv1 32)) (not (bvslt |ULTIMATE.start_main_~length1~0#1| (_ bv1 32))) (bvslt (_ bv0 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))) (= (_ bv0 64) |ULTIMATE.start_main_~nondetString1~0#1.offset|) (= |ULTIMATE.start_main_~i~0#1| (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_6f867497_7f00f001_Treesizes_57_50() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base", "ULTIMATE.start_main_~p~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv12 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|) (bvule (bvadd (_ bv4 64) |ULTIMATE.start_main_~p~0#1.offset|) (select |#length| |ULTIMATE.start_main_~p~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (= (_ bv0 64) |ULTIMATE.start_main_~p~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))) (bvule |ULTIMATE.start_main_~p~0#1.offset| (bvadd (_ bv4 64) |ULTIMATE.start_main_~p~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))) (and (= (_ bv12 64) (select |#length| .cse0)) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (bvule (_ bv4 64) (select |#length| |ULTIMATE.start_main_~p~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_main_~p~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| .cse0)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~p~0#1.base|) (_ bv4 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7086dc8e_d3e7979d_Treesizes_99_47() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv12 64)) (_ bv0 32)) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv12 64))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (forall ((v_ArrVal_2071 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_2070 (Array (_ BitVec 64) (_ BitVec 32)))) (or (not (= (store (store (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)) (select v_ArrVal_2070 (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv16 64)) (select v_ArrVal_2070 (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv16 64)))) v_ArrVal_2070)) (= (_ bv0 32) (select (select (store (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_2070) |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_2071) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv12 64)))))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv12 64)) (_ bv0 32)) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv12 64))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_71889e4c_54016e09_Treesizes_5_4() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrspn_~s~0#1.offset"),
		};
		final String formulaAsString = "(bvule (bvadd (_ bv18446744073709551615 64) |ULTIMATE.start_cstrspn_~s~0#1.offset|) |ULTIMATE.start_cstrspn_~s~0#1.offset|)";
		final String expectedResultAsString = "(not (= (_ bv0 64) |ULTIMATE.start_cstrspn_~s~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_72325079_1e9a381e_Treesizes_24_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~q_back~0", "~q_front~0", "~s~0"),
		};
		final String formulaAsString = "(and (forall ((~N~0 (_ BitVec 32))) (or (bvslt (_ bv1 32) ~N~0) (= (bvadd ~s~0 (_ bv1 32)) ~N~0) (not (bvslt (_ bv0 32) ~N~0)))) (= (bvmul (_ bv4 64) ((_ sign_extend 32) ~q_front~0)) (bvmul (_ bv4 64) ((_ sign_extend 32) ~q_back~0))))";
		final String expectedResultAsString = "(and (= ~s~0 (_ bv0 32)) (= ~q_back~0 ~q_front~0))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_724a176d_4b13aaa5_Treesizes_79_50() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~list~0#1.offset", "ULTIMATE.start_main_~list~0#1.base", "ULTIMATE.start_main_~list2~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (not (= |ULTIMATE.start_main_~list~0#1.base| (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list2~0#1.base|))) (exists ((|v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_9| (_ BitVec 64)) (|v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_7| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_9|) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_7|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_9|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_9|) (bvadd |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_7| (_ bv8 64)))) (= (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_9|) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_7|) (_ bv0 64)))) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|))) (and (= (_ bv0 64) (select .cse0 |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) |ULTIMATE.start_main_~list~0#1.offset|)) (= (_ bv0 64) (select .cse0 (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (not (= |ULTIMATE.start_main_~list~0#1.base| (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list2~0#1.base|))) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_73a81528_9edc03ad_Treesizes_35_18() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~size~0", "~x1~0"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~f~0.offset", "~f~0.base"),
		};
		final String formulaAsString = "(and (not (bvslt (_ bv1 32) ~size~0)) (bvsge (select (select |#memory_int#1| ~f~0.base) ~f~0.offset) (_ bv0 32)) (= (select (select |#memory_int#1| ~f~0.base) (bvadd ~f~0.offset (bvmul (_ bv4 64) ((_ sign_extend 32) (select (select |#memory_int#1| ~f~0.base) ~f~0.offset))))) ~x1~0) (bvslt (select (select |#memory_int#1| ~f~0.base) ~f~0.offset) ~size~0))";
		final String expectedResultAsString = "(and (= ~x1~0 (select (select |#memory_int#1| ~f~0.base) ~f~0.offset)) (not (bvslt (_ bv1 32) ~size~0)) (bvslt ~x1~0 ~size~0) (bvsge ~x1~0 (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_766cd9b1_a216da5f_Treesizes_32_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_5| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_5|)))) (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_1| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_1|)))) (exists ((|ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base|)))) (= (_ bv0 1) (bvadd (select |#valid| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base|) (_ bv1 1))))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (select |#valid| |ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base|) (_ bv1 1)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7678ec39_3d9daa3d_Treesizes_119_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8|)) (exists ((v_prenex_2 (_ BitVec 64)) (v_prenex_1 (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_2)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv1 1)) v_prenex_1)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv0 1)) v_prenex_1 (_ bv0 1)) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv0 1)) v_prenex_1 (_ bv0 1)) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8| (_ bv0 1))))))) (exists ((|v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#data~1#1.base_24| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ BitVec 64)) (v_DerPreprocessor_4 (_ BitVec 1)) (v_DerPreprocessor_3 (_ BitVec 1))) (and (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8|)) (= (_ bv0 1) (bvadd v_DerPreprocessor_3 (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24| v_DerPreprocessor_3) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8| v_DerPreprocessor_4) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24|))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_24|)))) (not (= (_ bv0 64) |v_ULTIMATE.start_CWE401_Memory_Leak__int_malloc_63b_goodB2GSink_~data~3#1.base_8|)))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9| (_ bv0 1))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_21| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_9|)))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_76ed3b73_43af127_Treesizes_20_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_dll_create_~new_head~0#1.base_26| (_ BitVec 64)) (|v_ULTIMATE.start_node_create_~temp~0#1.base_17| (_ BitVec 64))) (bvule (bvadd |ULTIMATE.start_main_~#s~0#1.offset| (_ bv8 64)) (select (store (store |#length| |v_ULTIMATE.start_dll_create_~new_head~0#1.base_26| (_ bv20 64)) |v_ULTIMATE.start_node_create_~temp~0#1.base_17| (_ bv20 64)) |ULTIMATE.start_main_~#s~0#1.base|))) (bvule |ULTIMATE.start_main_~#s~0#1.offset| (bvadd |ULTIMATE.start_main_~#s~0#1.offset| (_ bv8 64))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd |ULTIMATE.start_main_~#s~0#1.offset| (_ bv8 64)))) (and (forall ((|v_ULTIMATE.start_node_create_~temp~0#1.base_17| (_ BitVec 64))) (bvule .cse0 (select (store |#length| |v_ULTIMATE.start_node_create_~temp~0#1.base_17| (_ bv20 64)) |ULTIMATE.start_main_~#s~0#1.base|))) (bvule |ULTIMATE.start_main_~#s~0#1.offset| .cse0)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_77655e3_4f733db6_Treesizes_14_6() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.base"),
		};
		final String formulaAsString = "(and (= (select |#memory_int#3| |ULTIMATE.start_main_~a~0#1.base|) ((as const (Array (_ BitVec 64) (_ BitVec 32))) (_ bv0 32))) (exists ((|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (= (select |#memory_int#3| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_5|) ((as const (Array (_ BitVec 64) (_ BitVec 32))) (_ bv0 32)))))";
		final String expectedResultAsString = "(= (select |#memory_int#3| |ULTIMATE.start_main_~a~0#1.base|) ((as const (Array (_ BitVec 64) (_ BitVec 32))) (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_789edf46_ce50e42_Treesizes_13_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~M~0"),
		};
		final String formulaAsString = "(and (bvsge ~M~0 (_ bv0 32)) (exists ((~N~0 (_ BitVec 32))) (and (bvsle ~M~0 ~N~0) (not (bvslt (_ bv1 32) ~N~0)))))";
		final String expectedResultAsString = "(and (bvsge ~M~0 (_ bv0 32)) (bvsle ~M~0 (_ bv1 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_78daca76_37ae947a_Treesizes_20_9() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#context~0#1.base", "ULTIMATE.start_main_~#context~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#context~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#context~0#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (= (select (select |#memory_$Pointer$#0.offset| |v_ULTIMATE.start_main_~#context~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv110 64) |v_ULTIMATE.start_main_~#context~0#1.offset_BEFORE_CALL_2|)) (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~#context~0#1.base|) (bvadd (_ bv110 64) |ULTIMATE.start_main_~#context~0#1.offset|))))";
		final String expectedResultAsString = "(= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~#context~0#1.base|) (bvadd (_ bv110 64) |ULTIMATE.start_main_~#context~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_78ee8777_4553bd93_Treesizes_38_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~array~0#1.base"),
		};
		final String formulaAsString = "(and (forall ((|v_ldv_malloc_#res.base_5| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ldv_malloc_#res.base_5|))) (forall ((v_DerPreprocessor_1 (_ BitVec 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ldv_malloc_#res.base_5| v_DerPreprocessor_1) |ULTIMATE.start_entry_point_~array~0#1.base|)))) (= (_ bv0 64) |v_ldv_malloc_#res.base_5|))) (or (forall ((|v_ldv_malloc_#res.base_5| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ldv_malloc_#res.base_5|)))) (= (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_entry_point_~array~0#1.base|)) (_ bv0 1))))";
		final String expectedResultAsString = "(= (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_entry_point_~array~0#1.base|)) (_ bv0 1))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_79d53474_12dc5d8c_Treesizes_66_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1", "ULTIMATE.start_dll_circular_create_~data#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~new_head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (= |ULTIMATE.start_dll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (forall ((v_ArrVal_1248 (Array (_ BitVec 64) (_ BitVec 32))) (|ULTIMATE.start_dll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (not (= v_ArrVal_1248 (store (select |#memory_int#2| |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) (select v_ArrVal_1248 (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)))))) (= (select (select (store |#memory_int#2| |ULTIMATE.start_dll_circular_create_~last~0#1.base| v_ArrVal_1248) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) |ULTIMATE.start_main_~data_init~0#1|))) (= (select (select |#memory_int#2| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~data_init~0#1|) (or (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)))) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (= |ULTIMATE.start_dll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (= (select (select |#memory_int#2| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv0 64)) |ULTIMATE.start_main_~data_init~0#1|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7b07da38_e447b132_Treesizes_30_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#op~0#1.base", "ULTIMATE.start_main_~#op~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#op~0#1.base_BEFORE_CALL_7| (_ BitVec 64))) (and (= (_ bv12 64) (select |#length| |v_ULTIMATE.start_main_~#op~0#1.base_BEFORE_CALL_7|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_main_~#op~0#1.base_BEFORE_CALL_7|))))) (= (_ bv0 64) |ULTIMATE.start_main_~#op~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#op~0#1.base|))) (= (_ bv12 64) (select |#length| |ULTIMATE.start_main_~#op~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#op~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#op~0#1.base|))) (= (_ bv12 64) (select |#length| |ULTIMATE.start_main_~#op~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7bb7d15a_3960630d_Treesizes_36_27() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "#StackHeapBarrier", "ULTIMATE.start_main_~#s~0#1.base"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_node_create_~temp~0#1.base_17| (_ BitVec 64))) (or (not (bvult |v_ULTIMATE.start_node_create_~temp~0#1.base_17| |#StackHeapBarrier|)) (forall ((v_ArrVal_180 (_ BitVec 64)) (|v_ULTIMATE.start_node_create_~temp~0#1.base_16| (_ BitVec 64))) (or (forall ((v_ArrVal_181 (_ BitVec 64))) (bvule (bvadd |ULTIMATE.start_main_~#s~0#1.offset| (_ bv8 64)) (select (store (store |#length| |v_ULTIMATE.start_node_create_~temp~0#1.base_17| v_ArrVal_180) |v_ULTIMATE.start_node_create_~temp~0#1.base_16| v_ArrVal_181) |ULTIMATE.start_main_~#s~0#1.base|))) (not (bvult |v_ULTIMATE.start_node_create_~temp~0#1.base_16| |#StackHeapBarrier|)))))) (or (bvule |ULTIMATE.start_main_~#s~0#1.offset| (bvadd |ULTIMATE.start_main_~#s~0#1.offset| (_ bv8 64))) (= (_ bv0 64) |#StackHeapBarrier|)))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd |ULTIMATE.start_main_~#s~0#1.offset| (_ bv8 64)))) (and (forall ((|v_ULTIMATE.start_node_create_~temp~0#1.base_16| (_ BitVec 64))) (or (forall ((v_ArrVal_181 (_ BitVec 64))) (bvule .cse0 (select (store |#length| |v_ULTIMATE.start_node_create_~temp~0#1.base_16| v_ArrVal_181) |ULTIMATE.start_main_~#s~0#1.base|))) (not (bvult |v_ULTIMATE.start_node_create_~temp~0#1.base_16| |#StackHeapBarrier|)))) (or (bvule |ULTIMATE.start_main_~#s~0#1.offset| .cse0) (= (_ bv0 64) |#StackHeapBarrier|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7c776ee7_1a7f1cdf_Treesizes_188_171() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_test_fun_#t~malloc4#1.base", "ULTIMATE.start_test_fun_#t~malloc5#1.base", "ULTIMATE.start_test_fun_#t~malloc3#1.base", "ULTIMATE.start_test_fun_#t~malloc2#1.base"),
		};
		final String formulaAsString = "(and (or (and (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|) (exists ((v_ArrVal_296 (_ BitVec 1))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_296) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))) (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (and (not (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (not (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)))) (and (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|) (or (and (exists ((v_ArrVal_296 (_ BitVec 1))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_296) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_296) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))) (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|)) (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (exists ((v_ArrVal_296 (_ BitVec 1))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_296) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))) (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (let ((.cse6 (select |#valid| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (.cse7 (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (.cse5 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)))) (let ((.cse3 (= (_ bv0 1) (select .cse5 |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (.cse1 (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (.cse4 (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (.cse2 (= (store (store .cse5 |ULTIMATE.start_test_fun_#t~malloc4#1.base| .cse6) |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse7) |#valid|)) (.cse0 (exists ((v_ArrVal_296 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_296) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|))))) (or (and .cse0 .cse1 .cse2 .cse3) (and (not .cse4) (= (_ bv0 1) (select .cse5 |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) .cse3 (not .cse1) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| .cse6) |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse7))) (and .cse4 (or (and (exists ((v_ArrVal_296 (_ BitVec 1))) (let ((.cse8 (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_296) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse8 |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select .cse8 |ULTIMATE.start_test_fun_#t~malloc4#1.base|))))) .cse2) (and .cse0 (= |#valid| (store .cse5 |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse7)) (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7d0bfa3f_7a40a452_Treesizes_28_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_sort_~i~0#1", "ULTIMATE.start_sort_~pass~0#1", "ULTIMATE.start_sort_~n#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sort_~x#1.offset", "ULTIMATE.start_sort_~x#1.base"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_sort_~pass~0#1| (_ bv1 32)) (not (bvuge ((_ sign_extend 32) |ULTIMATE.start_sort_~n#1|) (_ bv536870911 64))) (= (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_sort_~n#1|)) (select |#length| |ULTIMATE.start_sort_~x#1.base|)) (= (_ bv0 32) |ULTIMATE.start_sort_~i~0#1|) (= |ULTIMATE.start_sort_~x#1.offset| (_ bv0 64)) (bvule (_ bv8 64) (select |#length| |ULTIMATE.start_sort_~x#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 ((_ sign_extend 32) |ULTIMATE.start_sort_~n#1|))) (and (= |ULTIMATE.start_sort_~pass~0#1| (_ bv1 32)) (bvslt (_ bv0 32) (bvadd |ULTIMATE.start_sort_~n#1| (_ bv4294967295 32))) (not (bvuge .cse0 (_ bv536870911 64))) (= (bvmul (_ bv4 64) .cse0) (select |#length| |ULTIMATE.start_sort_~x#1.base|)) (= (_ bv0 32) |ULTIMATE.start_sort_~i~0#1|) (= |ULTIMATE.start_sort_~x#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7de87f1a_d1e657fb_Treesizes_61_48() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrcat_~s~0#1.offset", "ULTIMATE.start_cstrcat_~s~0#1.base"),
		};
		final String formulaAsString = "(and (bvule (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|)) (bvule |ULTIMATE.start_cstrcat_~s~0#1.offset| (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|)) (exists ((|v_ULTIMATE.start_main_~length2~0#1_21| (_ BitVec 32)) (|v_ULTIMATE.start_main_~length3~0#1_15| (_ BitVec 32))) (and (= (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_21| (_ bv4294967295 32)))) (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_21| (_ bv2 32))) (= (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|) ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_21|)) (not (bvslt (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_15|) |v_ULTIMATE.start_main_~length2~0#1_21|) (_ bv1 32))) (not (= ((_ sign_extend 32) (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_15|) |v_ULTIMATE.start_main_~length2~0#1_21|)) (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|))) (bvule (bvadd ((_ sign_extend 32) (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_15|) |v_ULTIMATE.start_main_~length2~0#1_21|)) (_ bv1 64)) (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~length2~0#1_21| (_ BitVec 32)) (|v_ULTIMATE.start_main_~length3~0#1_15| (_ BitVec 32))) (let ((.cse2 (bvadd (bvneg |v_ULTIMATE.start_main_~length3~0#1_15|) |v_ULTIMATE.start_main_~length2~0#1_21|))) (let ((.cse0 (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|)) (.cse3 ((_ sign_extend 32) .cse2)) (.cse1 (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|))) (and (= .cse0 ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_21| (_ bv4294967295 32)))) (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_21| (_ bv2 32))) (= .cse1 ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_21|)) (not (bvslt .cse2 (_ bv1 32))) (not (= .cse3 .cse0)) (bvule (bvadd .cse3 (_ bv1 64)) .cse1)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7e300b71_25505cad_Treesizes_42_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.offset", "ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.offset_BEFORE_CALL_3| (_ BitVec 64)) (|v_ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.base_BEFORE_CALL_6|) |v_ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.offset_BEFORE_CALL_3|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.base|) |ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.offset|)))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.base|) |ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.offset|))) (exists ((safe_malloc_~p~0.base (_ BitVec 64))) (and (not (= safe_malloc_~p~0.base (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| safe_malloc_~p~0.base))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.base|) |ULTIMATE.start_create_sl_with_head_and_tail_~sl~0#1.offset|))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (not (= (_ bv0 64) .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7e6d2a78_94665835_Treesizes_64_64() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~#gl_list~0.offset", "~#gl_list~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_23| (_ BitVec 64))) (or (forall ((v_ArrVal_860 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv8 64) (select (select (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|)) (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|)))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23|))))) (forall ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23|))) (forall ((v_ArrVal_928 (_ BitVec 64)) (v_ArrVal_861 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_860 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|)) (select (store |#length| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23| v_ArrVal_928) (select (select (store |#memory_$Pointer$#2.base| |v_ULTIMATE.start_gl_insert_~node~0#1.base_23| v_ArrVal_861) |~#gl_list~0.base|) |~#gl_list~0.offset|)))))))";
		final String expectedResultAsString = "(and (forall ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_19| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_19|))) (forall ((v_ArrVal_859 (_ BitVec 64)) (v_ArrVal_861 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_860 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_gl_insert_~node~0#1.base_19| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|)) (select (store |#length| |v_ULTIMATE.start_gl_insert_~node~0#1.base_19| v_ArrVal_859) (select (select (store |#memory_$Pointer$#2.base| |v_ULTIMATE.start_gl_insert_~node~0#1.base_19| v_ArrVal_861) |~#gl_list~0.base|) |~#gl_list~0.offset|)))))) (forall ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_19| (_ BitVec 64))) (or (forall ((v_ArrVal_860 (Array (_ BitVec 64) (_ BitVec 64)))) (let ((.cse0 (select (select (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_gl_insert_~node~0#1.base_19| v_ArrVal_860) |~#gl_list~0.base|) |~#gl_list~0.offset|))) (bvule (bvadd (_ bv8 64) .cse0) (bvadd (_ bv16 64) .cse0)))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_19|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_7ec3a4ff_74074d54_Treesizes_33_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base"),
		};
		final String formulaAsString = "(and (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv0 64)) (= (bvadd (_ bv1 64) |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1|) (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv199 64)) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_24| (_ BitVec 64))) (and (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_24|) (_ bv18446744073709551615 64)) (_ bv199 64)) (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_24|) (_ bv18446744073709551615 64)) (_ bv0 64)))))";
		final String expectedResultAsString = "(and (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv0 64)) (= (bvadd (_ bv1 64) |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1|) (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_b~0#1| (_ bv199 64)) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_80b69687_83ae740a_Treesizes_97_40() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#data~3#1.base"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_11| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_11|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base| (select |#valid| |ULTIMATE.start_goodB2G_~#data~3#1.base|)) |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_11| (_ bv0 1)) |#valid|) (not (= |v_ULTIMATE.start_goodB2G_~#inputBuffer~0#1.base_11| |ULTIMATE.start_goodB2G_~#data~3#1.base|)))) (exists ((|v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv0 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16|)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ BitVec 64))) (let ((.cse0 (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv0 1)))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17|)) (= (store .cse0 |ULTIMATE.start_goodB2G_~#data~3#1.base| (select |#valid| |ULTIMATE.start_goodB2G_~#data~3#1.base|)) |#valid|) (= (_ bv0 1) (select .cse0 |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_17| (_ bv1 1)) |v_ULTIMATE.start_CWE121_Stack_Based_Buffer_Overflow__CWE129_fgets_64b_goodG2BSink_~#buffer~0#1.base_16|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_812ae33b_7bda0093_Treesizes_20_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#dest~0#1.base", "ULTIMATE.start_pb_dec_string_~#size~1#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#dest~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_main_~#dest~0#1.base_BEFORE_CALL_1|)))) (not (= |ULTIMATE.start_pb_dec_string_~#size~1#1.base| |ULTIMATE.start_main_~#dest~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#dest~0#1.base|))))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_pb_dec_string_~#size~1#1.base| |ULTIMATE.start_main_~#dest~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#dest~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_822e27c2_d341957c_Treesizes_125_52() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#myStruct~1#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14|) (_ bv0 1)))) (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodB2GSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= |#valid| (store (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodB2GSink_~#myStruct#1.base_14| (_ bv0 1))) (= (_ bv0 1) (select (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodB2GSink_~#myStruct#1.base_14|)) (= (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14|) (_ bv0 1)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ BitVec 64))) (let ((.cse0 (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv0 1)))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8|)) (= (store .cse0 |ULTIMATE.start_goodB2G_~#myStruct~1#1.base| (_ bv1 1)) |#valid|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (_ bv0 1) (select .cse0 |ULTIMATE.start_goodB2G_~#myStruct~1#1.base|)) (= (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_8| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__long_67b_goodG2BSink_~#myStruct#1.base_14|) (_ bv0 1)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_827040f4_ba87087e_Treesizes_28_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "safe_malloc_#res.offset"),
		};
		final String formulaAsString = "(and (bvule |safe_malloc_#res.offset| (bvadd (_ bv1 64) |safe_malloc_#res.offset|)) (forall ((|v_ULTIMATE.start_main_~length1~0#1_BEFORE_CALL_12| (_ BitVec 32))) (or (bvule (bvadd (_ bv1 64) |safe_malloc_#res.offset|) (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_BEFORE_CALL_12| (_ bv4294967295 32))) |safe_malloc_#res.offset|)) (not (bvule (_ bv1 64) (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_BEFORE_CALL_12| (_ bv4294967295 32)))))))))";
		final String expectedResultAsString = "(= (_ bv0 64) |safe_malloc_#res.offset|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_829f6f61_7220fae4_Treesizes_193_47() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_circular_create_~last~0#1.offset", "ULTIMATE.start_sll_circular_create_~head~0#1.offset", "ULTIMATE.start_sll_circular_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (= (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (bvule (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv12 64)) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|))))) (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (bvule (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv8 64)) (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv12 64))) (= |ULTIMATE.start_sll_circular_create_~head~0#1.base| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)))) (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (= |ULTIMATE.start_sll_circular_create_~head~0#1.base| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) (bvule (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv12 64)) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|))))) (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (bvule (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv8 64)) (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv12 64))) (= (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse1 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) (.cse0 (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|))) (or (and (= .cse0 |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (= .cse1 |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) (let ((.cse2 (bvadd (_ bv12 64) .cse0))) (and (bvule .cse2 (select |#length| .cse1)) (bvule (bvadd (_ bv8 64) .cse0) .cse2)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8362aa14_31e9c11_Treesizes_104_78() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#ldvarg3~0#1.base"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_main_~#ldvarg11~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg5~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg6~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg12~0#1.base| (_ BitVec 64))) (and (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg5~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg6~0#1.base| |ULTIMATE.start_main_~#ldvarg5~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg11~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg5~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg6~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg12~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg6~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg6~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg6~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)))) (exists ((|v_ldv_init_zalloc_#t~malloc17.base_18| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc17.base_18|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc17.base_18|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg3~0#1.base|))) (exists ((|ldv_init_zalloc_#t~malloc17.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |ldv_init_zalloc_#t~malloc17.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ldv_init_zalloc_#t~malloc17.base|))))))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_main_~#ldvarg11~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg5~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg6~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg12~0#1.base| (_ BitVec 64))) (and (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg5~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg6~0#1.base| |ULTIMATE.start_main_~#ldvarg5~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg11~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg5~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg6~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg12~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg6~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg3~0#1.base| |ULTIMATE.start_main_~#ldvarg6~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg6~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg3~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8362d8c1_8b74e674_Treesizes_18_18() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (_ bv20 64) (select |#length| |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_6|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_6|))) (not (= (_ bv0 64) |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_6|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_5|))) (not (= (_ bv0 64) |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_5|)) (= (select |#length| |v_ULTIMATE.start_gl_insert_~node~0#1.base_BEFORE_CALL_5|) (_ bv20 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8386913a_6e2df027_Treesizes_14_9() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_cstrspn_#t~mem207#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrspn_~s~0#1.offset"),
		};
		final String formulaAsString = "(or (and (not (= (_ bv0 64) |ULTIMATE.start_cstrspn_~s~0#1.offset|)) (exists ((v_arrayElimCell_22 (_ BitVec 32))) (= |ULTIMATE.start_cstrspn_#t~mem207#1| ((_ extract 7 0) v_arrayElimCell_22)))) (= (_ bv0 8) |ULTIMATE.start_cstrspn_#t~mem207#1|))";
		final String expectedResultAsString = "(or (= (_ bv0 32) ((_ sign_extend 24) |ULTIMATE.start_cstrspn_#t~mem207#1|)) (not (= (_ bv0 64) |ULTIMATE.start_cstrspn_~s~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_849ad8cc_47725aab_Treesizes_20_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22|)) (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22|) (_ bv18446744073709551615 64)) (_ bv0 64)) (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_22|) (_ bv18446744073709551615 64)) (_ bv199 64))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_21| (_ BitVec 64))) (let ((.cse0 (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_21|) (_ bv18446744073709551615 64)))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_21|)) (bvult .cse0 (_ bv199 64)) (bvugt .cse0 (_ bv0 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8545bafd_3da1db83_Treesizes_28_22() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~path1_len~0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~path1~0.offset", "ULTIMATE.start_init_input_paths_~i~1#1", "~path1~0.base"),
		};
		final String formulaAsString = "(and (exists ((~output_buf~0.base (_ BitVec 64))) (= (_ bv200 64) (select |#length| ~output_buf~0.base))) (bvsgt ~path1_len~0 (_ bv0 32)) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (bvslt ~path1_len~0 (_ bv200 32)) (= (_ bv1 64) |ULTIMATE.start_init_input_paths_~i~1#1|) (= (_ bv0 64) ~path1~0.offset))";
		final String expectedResultAsString = "(and (bvsgt ~path1_len~0 (_ bv0 32)) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (bvslt ~path1_len~0 (_ bv200 32)) (= (_ bv1 64) |ULTIMATE.start_init_input_paths_~i~1#1|) (= (_ bv0 64) ~path1~0.offset))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_863d1c00_13c0be34_Treesizes_33_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base", "ULTIMATE.start_main_~p~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~p~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (= (_ bv0 64) |ULTIMATE.start_main_~p~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (or (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64))) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64))) (= .cse0 |ULTIMATE.start_main_~p~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (= (_ bv0 64) |ULTIMATE.start_main_~p~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_86eb1448_a32baff1_Treesizes_71_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_create_~head~0#1.offset", "ULTIMATE.start_sll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_create_~head~0#1.base|) (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_create_~head~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_sll_create_~head~0#1.offset|) (forall ((|v_ULTIMATE.start_sll_create_~new_head~0#1.base_37| (_ BitVec 64))) (or (not (= (select |#valid| |v_ULTIMATE.start_sll_create_~new_head~0#1.base_37|) (_ bv0 1))) (= (select (select (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_create_~new_head~0#1.base_37| (store (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_sll_create_~new_head~0#1.base_37|) (_ bv0 64) |ULTIMATE.start_sll_create_~head~0#1.offset|)) |ULTIMATE.start_sll_create_~head~0#1.base|) |ULTIMATE.start_sll_create_~head~0#1.offset|) (_ bv0 64)))) (forall ((|v_ULTIMATE.start_sll_create_~new_head~0#1.base_37| (_ BitVec 64))) (or (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_create_~new_head~0#1.base_37| (store (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_sll_create_~new_head~0#1.base_37|) (_ bv0 64) |ULTIMATE.start_sll_create_~head~0#1.base|)) |ULTIMATE.start_sll_create_~head~0#1.base|) |ULTIMATE.start_sll_create_~head~0#1.offset|)) (not (= (select |#valid| |v_ULTIMATE.start_sll_create_~new_head~0#1.base_37|) (_ bv0 1))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_create_~head~0#1.base|) (_ bv0 64))))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_create_~head~0#1.base|) (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_sll_create_~head~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_sll_create_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_create_~head~0#1.base|) (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_88d2e804_1982a4e8_Treesizes_12_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~nondetString~0#1.offset"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_cstrncpy_~src~0#1.offset_28| (_ BitVec 64))) (or (= |ULTIMATE.start_main_~nondetString~0#1.offset| (bvadd (_ bv1 64) |v_ULTIMATE.start_cstrncpy_~src~0#1.offset_28|)) (bvule |v_ULTIMATE.start_cstrncpy_~src~0#1.offset_28| (bvadd (_ bv1 64) |v_ULTIMATE.start_cstrncpy_~src~0#1.offset_28|))))";
		final String expectedResultAsString = "(= (_ bv0 64) |ULTIMATE.start_main_~nondetString~0#1.offset|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_89ad353c_b7ac6b52_Treesizes_34_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|ULTIMATE.start_goodG2B_~data~1#1.base| (_ BitVec 64))) (and (not (= (_ bv0 64) |ULTIMATE.start_goodG2B_~data~1#1.base|)) (exists ((|v_ULTIMATE.start_goodB2G_~data~0#1.base_37| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_37|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_37| (_ bv0 1)) |ULTIMATE.start_goodG2B_~data~1#1.base| (_ bv0 1))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_37| (_ bv0 1)) |ULTIMATE.start_goodG2B_~data~1#1.base|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_37|))))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodB2G_~data~0#1.base_37| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_37|)) (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data~0#1.base_37|)) (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodB2G_~data~0#1.base_37| (_ bv0 1)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8ae66020_7e490266_Treesizes_177_35() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1", "ULTIMATE.start_sll_circular_create_~data#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_sll_circular_create_~last~0#1.offset", "ULTIMATE.start_sll_circular_create_~head~0#1.offset", "ULTIMATE.start_sll_circular_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_int#2| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (or (= (select (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv0 64))) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (= |ULTIMATE.start_sll_circular_create_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv0 64)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv0 64))) (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64)) (v_ArrVal_1223 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_1217 (Array (_ BitVec 64) (_ BitVec 32)))) (or (not (= (store (select |#memory_int#2| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| (select v_ArrVal_1217 |ULTIMATE.start_sll_circular_create_~last~0#1.offset|)) v_ArrVal_1217)) (= (select (select (store (store |#memory_int#2| |ULTIMATE.start_sll_circular_create_~last~0#1.base| v_ArrVal_1217) |ULTIMATE.start_sll_circular_create_~head~0#1.base| v_ArrVal_1223) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv8 64))) |ULTIMATE.start_main_~data_init~0#1|) (= |ULTIMATE.start_sll_circular_create_~head~0#1.base| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)))) (= |ULTIMATE.start_sll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (forall ((|ULTIMATE.start_sll_circular_create_~last~0#1.base| (_ BitVec 64)) (v_ArrVal_1223 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_1217 (Array (_ BitVec 64) (_ BitVec 32)))) (or (not (= (store (select |#memory_int#2| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| (select v_ArrVal_1217 |ULTIMATE.start_sll_circular_create_~last~0#1.offset|)) v_ArrVal_1217)) (= (select (select (store (store |#memory_int#2| |ULTIMATE.start_sll_circular_create_~last~0#1.base| v_ArrVal_1217) |ULTIMATE.start_sll_circular_create_~head~0#1.base| v_ArrVal_1223) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) (bvadd (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (_ bv8 64))) |ULTIMATE.start_main_~data_init~0#1|) (= (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~last~0#1.base|) |ULTIMATE.start_sll_circular_create_~last~0#1.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.offset|)) |ULTIMATE.start_sll_circular_create_~head~0#1.base|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|))) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|))";
		final String expectedResultAsString = "(and (= (select (select |#memory_int#2| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv0 64))) (= |ULTIMATE.start_sll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~head~0#1.offset|) (= (_ bv0 64) |ULTIMATE.start_sll_circular_create_~last~0#1.offset|) (= (select (select |#memory_int#2| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_sll_circular_create_~head~0#1.base|) (_ bv0 64))) (_ bv8 64)) |ULTIMATE.start_main_~data_init~0#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8d57807f_9a50669_Treesizes_32_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~buffer~0.offset", "~buffer~0.base", "ULTIMATE.start_init_seq_buffer_with_no_trailing_nines_#t~mem39#1"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) ~buffer~0.base)) (= (_ bv0 64) ~buffer~0.offset) (exists ((v_arrayElimCell_45 (_ BitVec 32)) (v_arrayElimCell_44 (_ BitVec 32))) (and (= (concat v_arrayElimCell_44 v_arrayElimCell_45) |ULTIMATE.start_init_seq_buffer_with_no_trailing_nines_#t~mem39#1|) (not (bvult (_ bv0 64) (bvadd (concat v_arrayElimCell_44 v_arrayElimCell_45) (_ bv18446744073709551614 64)))))) (not (= (_ bv4 64) ~buffer~0.base)) (= (_ bv200 64) (select |#length| ~buffer~0.base)))";
		final String expectedResultAsString = "(and (not (= (_ bv0 64) ~buffer~0.base)) (= (_ bv0 64) ~buffer~0.offset) (not (= (_ bv4 64) ~buffer~0.base)) (exists ((v_arrayElimCell_36 (_ BitVec 32)) (v_arrayElimCell_37 (_ BitVec 32))) (let ((.cse0 (concat v_arrayElimCell_36 v_arrayElimCell_37))) (and (= .cse0 |ULTIMATE.start_init_seq_buffer_with_no_trailing_nines_#t~mem39#1|) (not (bvult (_ bv0 64) (bvadd .cse0 (_ bv18446744073709551614 64))))))) (= (_ bv200 64) (select |#length| ~buffer~0.base)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_8ddaa4c8_3f9a2daf_Treesizes_24_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~#commands~0.offset", "~#commands~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.base", "#memory_$Pointer$#1.offset"),
		};
		final String formulaAsString = "(forall ((v_ArrVal_62 (_ BitVec 64)) (|v_parse_input_c1_~x~0#1.base_52| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_parse_input_c1_~x~0#1.base_52|))) (bvult (select (select |#memory_$Pointer$#1.offset| |~#commands~0.base|) |~#commands~0.offset|) (select (store |#length| |v_parse_input_c1_~x~0#1.base_52| v_ArrVal_62) (select (select |#memory_$Pointer$#1.base| |~#commands~0.base|) |~#commands~0.offset|)))))";
		final String expectedResultAsString = "(forall ((|v_parse_input_c1_~x~0#1.base_47| (_ BitVec 64)) (v_ArrVal_56 (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_parse_input_c1_~x~0#1.base_47|))) (bvult (select (select |#memory_$Pointer$#1.offset| |~#commands~0.base|) |~#commands~0.offset|) (select (store |#length| |v_parse_input_c1_~x~0#1.base_47| v_ArrVal_56) (select (select |#memory_$Pointer$#1.base| |~#commands~0.base|) |~#commands~0.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_901e20a6_152fa71_Treesizes_20_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~length1~0#1"),
		};
		final String formulaAsString = "(and (bvule ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))) (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))))) (bvule (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32)))) (_ bv1 64)))";
		final String expectedResultAsString = "(= (_ bv1 32) |ULTIMATE.start_main_~length1~0#1|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_915a7b3a_4b20714a_Treesizes_39_39() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "append_~head.offset", "append_~head.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((|v_append_#t~ret4.base_17| (_ BitVec 64))) (or (forall ((v_ArrVal_559 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.offset| |v_append_#t~ret4.base_17| v_ArrVal_559) append_~head.base) append_~head.offset))) (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret4.base_17|))))) (forall ((|v_append_#t~ret4.base_17| (_ BitVec 64))) (or (forall ((v_ArrVal_560 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.base| |v_append_#t~ret4.base_17| v_ArrVal_560) append_~head.base) append_~head.offset))) (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret4.base_17|))))))";
		final String expectedResultAsString = "(and (forall ((|v_append_#t~ret4.base_14| (_ BitVec 64))) (or (forall ((v_ArrVal_499 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.offset| |v_append_#t~ret4.base_14| v_ArrVal_499) append_~head.base) append_~head.offset))) (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret4.base_14|))))) (forall ((|v_append_#t~ret4.base_14| (_ BitVec 64))) (or (forall ((v_ArrVal_498 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.base| |v_append_#t~ret4.base_14| v_ArrVal_498) append_~head.base) append_~head.offset))) (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret4.base_14|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_91ec2a70_fad0146d_Treesizes_18_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_call_cmp_antisymmetry_~i~1#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base"),
		};
		final String formulaAsString = "(and (bvule (_ bv1 64) (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_23| (_ BitVec 64))) (bvule (_ bv1 64) (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_23|))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~1#1|))";
		final String expectedResultAsString = "(and (bvule (_ bv1 64) (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|)) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~1#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_928b919c_b4f12f38_Treesizes_16_13() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~M~0"),
		};
		final String formulaAsString = "(and (exists ((~N~0 (_ BitVec 32))) (and (bvsle ~M~0 ~N~0) (not (bvslt (_ bv0 32) ~N~0)))) (bvsge ~M~0 (_ bv0 32)) (bvsle ~M~0 (_ bv0 32)))";
		final String expectedResultAsString = "(and (exists ((~N~0 (_ BitVec 32))) (and (bvsle ~M~0 ~N~0) (not (bvslt (_ bv0 32) ~N~0)))) (bvsge ~M~0 (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_92f5a130_3c70f71b_Treesizes_32_27() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrcpy_~to#1.base", "ULTIMATE.start_cstrcpy_~to#1.offset"),
		};
		final String formulaAsString = "(and (bvule (_ bv2 64) (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|)) (= (_ bv1 64) |ULTIMATE.start_cstrcpy_~to#1.offset|) (exists ((|ULTIMATE.start_main_~length2~0#1| (_ BitVec 32)) (|v_ULTIMATE.start_main_~length1~0#1_17| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_17| |ULTIMATE.start_main_~length2~0#1|)) (not (bvslt (_ bv2 32) (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32)))) (bvslt (_ bv1 32) (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32))) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_17|) (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|)))))";
		final String expectedResultAsString = "(and (= (_ bv1 64) |ULTIMATE.start_cstrcpy_~to#1.offset|) (exists ((|ULTIMATE.start_main_~length2~0#1| (_ BitVec 32)) (|v_ULTIMATE.start_main_~length1~0#1_17| (_ BitVec 32))) (let ((.cse0 (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32)))) (and (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_17| |ULTIMATE.start_main_~length2~0#1|)) (not (bvslt (_ bv2 32) .cse0)) (bvslt (_ bv1 32) .cse0) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_17|) (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_93c047f6_63b6c2c9_Treesizes_26_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_create_item_~cursor#1.offset", "ULTIMATE.start_create_item_~cursor#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_create_item_~cursor#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_create_item_~cursor#1.base|) (_ bv0 64))) (= (_ bv273 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_create_item_~cursor#1.base|) (_ bv0 64)))) (exists ((|ULTIMATE.start_create_item_~item~0#1.base| (_ BitVec 64))) (= (_ bv273 64) (select |#length| |ULTIMATE.start_create_item_~item~0#1.base|))))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_create_item_~cursor#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_create_item_~cursor#1.base|) (_ bv0 64))) (= (_ bv273 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_create_item_~cursor#1.base|) (_ bv0 64)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_94853959_2946ed77_Treesizes_55_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base", "ULTIMATE.start_main_~p~0#1.offset"),
		};
		final String formulaAsString = "(and (forall ((|v_ULTIMATE.start_main_~t~0#1.base_14| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_~t~0#1.base_14|))) (forall ((v_ArrVal_234 (_ BitVec 32)) (v_ArrVal_237 (Array (_ BitVec 64) (_ BitVec 32)))) (= (_ bv0 32) (select (select (store (store |#memory_int#2| |ULTIMATE.start_main_~p~0#1.base| (store (select |#memory_int#2| |ULTIMATE.start_main_~p~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_main_~p~0#1.offset|) v_ArrVal_234)) |v_ULTIMATE.start_main_~t~0#1.base_14| v_ArrVal_237) |ULTIMATE.start_main_~a~0#1.base|) |ULTIMATE.start_main_~a~0#1.offset|))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~a~0#1.base|) (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~a~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (= (_ bv0 32) (select (select |#memory_int#2| |ULTIMATE.start_main_~a~0#1.base|) (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_94ac50ed_a0d58746_Treesizes_103_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64))))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (forall ((|ULTIMATE.start_dll_circular_create_~last~0#1.base| (_ BitVec 64)) (v_ArrVal_1492 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|)) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_94dfd4d4_23582fb7_Treesizes_329_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_prepend_~head#1.base", "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_dll_prepend_~new_head~1#1.base", "ULTIMATE.start_main_~#s~0#1.base", "ULTIMATE.start_dll_prepend_~head#1.offset", "ULTIMATE.start_dll_prepend_~new_head~1#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (_ bv4 64)) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= |ULTIMATE.start_dll_prepend_~head#1.base| |ULTIMATE.start_main_~#s~0#1.base|) (forall ((v_arrayElimCell_39 (_ BitVec 64)) (v_ArrVal_1941 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv4 64))) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base| (store (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (bvadd (_ bv4 64) v_arrayElimCell_39)) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv4 64))) (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base| (store (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (bvadd (_ bv4 64) v_arrayElimCell_39))))) (= |ULTIMATE.start_main_~#s~0#1.offset| |ULTIMATE.start_dll_prepend_~head#1.offset|) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (= |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv0 64)) (or (forall ((v_arrayElimCell_39 (_ BitVec 64)) (v_ArrVal_1941 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base| (store (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (bvadd (_ bv4 64) v_arrayElimCell_39)) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv4 64))) (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base| (store (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (bvadd (_ bv4 64) v_arrayElimCell_39))))) (and (= |ULTIMATE.start_dll_prepend_~head#1.base| |ULTIMATE.start_main_~#s~0#1.base|) (= |ULTIMATE.start_main_~#s~0#1.offset| |ULTIMATE.start_dll_prepend_~head#1.offset|))) (forall ((v_arrayElimCell_39 (_ BitVec 64)) (v_ArrVal_1941 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv4 64))) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base| (store (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (bvadd (_ bv4 64) v_arrayElimCell_39)) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)))) (or (not (= |ULTIMATE.start_dll_prepend_~head#1.base| |ULTIMATE.start_main_~#s~0#1.base|)) (not (= |ULTIMATE.start_main_~#s~0#1.offset| |ULTIMATE.start_dll_prepend_~head#1.offset|)) (forall ((v_arrayElimCell_39 (_ BitVec 64)) (v_ArrVal_1941 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv4 64))) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv4 64))) (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|) v_ArrVal_1941) |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (bvadd (_ bv4 64) v_arrayElimCell_39)))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_prepend_~new_head~1#1.base|) (_ bv4 64)) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_prepend_~head#1.base|) |ULTIMATE.start_dll_prepend_~head#1.offset|)) (= |ULTIMATE.start_dll_prepend_~head#1.base| |ULTIMATE.start_main_~#s~0#1.base|) (= |ULTIMATE.start_main_~#s~0#1.offset| |ULTIMATE.start_dll_prepend_~head#1.offset|) (not (= .cse0 |ULTIMATE.start_dll_prepend_~new_head~1#1.base|)) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_dll_prepend_~new_head~1#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_958231b0_6fc0d4b0_Treesizes_15_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_gl_insert_~node~1#1.base", "~#gl_list~0.offset", "~#gl_list~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(forall ((v_ArrVal_928 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_gl_insert_~node~1#1.base| v_ArrVal_928) |~#gl_list~0.base|) |~#gl_list~0.offset|)))))";
		final String expectedResultAsString = "(forall ((v_ArrVal_851 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_gl_insert_~node~1#1.base| v_ArrVal_851) |~#gl_list~0.base|) |~#gl_list~0.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_968a77ee_3328ca9a_Treesizes_49_38() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~buffer~0.offset", "~#num_digits~0.offset", "~buffer~0.base", "~#num_digits~0.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) ~buffer~0.base)) (= (_ bv0 64) ~buffer~0.offset) (not (bvult (_ bv0 64) (bvadd (concat (select (select |#memory_int| (_ bv4 64)) (bvadd (_ bv4 64) |~#num_digits~0.offset|)) (select (select |#memory_int| (_ bv4 64)) |~#num_digits~0.offset|)) (_ bv18446744073709551614 64)))) (exists ((|v_ULTIMATE.start_init_seq_buffer_with_no_trailing_nines_#t~nondet30#1_12| (_ BitVec 64))) (= (select (select |#memory_int| (_ bv4 64)) (bvadd (_ bv4 64) |~#num_digits~0.offset|)) ((_ extract 63 32) |v_ULTIMATE.start_init_seq_buffer_with_no_trailing_nines_#t~nondet30#1_12|))) (not (= (_ bv4 64) ~buffer~0.base)) (= (_ bv4 64) |~#num_digits~0.base|) (= (_ bv200 64) (select |#length| ~buffer~0.base)))";
		final String expectedResultAsString = "(and (not (= (_ bv0 64) ~buffer~0.base)) (= (_ bv0 64) ~buffer~0.offset) (not (bvult (_ bv0 64) (bvadd (let ((.cse0 (select |#memory_int| (_ bv4 64)))) (concat (select .cse0 (bvadd (_ bv4 64) |~#num_digits~0.offset|)) (select .cse0 |~#num_digits~0.offset|))) (_ bv18446744073709551614 64)))) (not (= (_ bv4 64) ~buffer~0.base)) (= (_ bv4 64) |~#num_digits~0.base|) (= (_ bv200 64) (select |#length| ~buffer~0.base)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_96fba326_e1aa8b8d_Treesizes_25_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_entry_point_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_entry_point_~array~0#1.base", "ULTIMATE.start_entry_point_~array~0#1.offset"),
		};
		final String formulaAsString = "(and (or (and (= (_ bv80 64) (select |#length| |ULTIMATE.start_entry_point_~array~0#1.base|)) (exists ((|ldv_malloc_#res.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ldv_malloc_#res.base|)))) (= (_ bv4 64) (select |#length| |ULTIMATE.start_entry_point_~array~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (= (_ bv1 32) |ULTIMATE.start_entry_point_~i~0#1|))";
		final String expectedResultAsString = "(and (exists ((|ldv_malloc_#res.base| (_ BitVec 64))) (= (_ bv4 64) (select |#length| |ldv_malloc_#res.base|))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|) (let ((.cse0 (select |#length| |ULTIMATE.start_entry_point_~array~0#1.base|))) (or (= (_ bv80 64) .cse0) (= (_ bv4 64) .cse0))) (= (_ bv1 32) |ULTIMATE.start_entry_point_~i~0#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_982845a9_2de89353_Treesizes_60_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (forall ((v_ArrVal_974 (Array (_ BitVec 64) (_ BitVec 64)))) (not (= (_ bv0 64) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_974) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_982845a9_5ff5faba_Treesizes_88_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (forall ((v_ArrVal_782 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_782) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_982845a9_b958c5e4_Treesizes_75_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_982845a9_b96fe072_Treesizes_48_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_98d8ed25_a8b3ed56_Treesizes_130_40() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64))))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (or (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)))) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (forall ((v_ArrVal_1490 (Array (_ BitVec 64) (_ BitVec 64))) (|ULTIMATE.start_dll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|))) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_992c8e69_e1327467_Treesizes_66_60() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "append_~head.offset", "append_~head.base", "append_~node~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (not (= append_~node~0.base append_~head.base)) (exists ((v_append_~head.base_BEFORE_CALL_5 (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| v_append_~head.base_BEFORE_CALL_5) (_ bv8 64))) (= (select (select |#memory_$Pointer$#0.offset| v_append_~head.base_BEFORE_CALL_5) (_ bv8 64)) (_ bv0 64)))) (not (= (_ bv0 64) append_~head.base)) (exists ((v_append_~head.base_BEFORE_CALL_6 (_ BitVec 64)) (v_append_~head.offset_BEFORE_CALL_5 (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| v_append_~head.base_BEFORE_CALL_6) (bvadd (_ bv8 64) v_append_~head.offset_BEFORE_CALL_5))) (not (= (_ bv0 64) v_append_~head.base_BEFORE_CALL_6)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| v_append_~head.base_BEFORE_CALL_6) (bvadd (_ bv8 64) v_append_~head.offset_BEFORE_CALL_5))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| append_~head.base) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| append_~head.base) (_ bv8 64))) (= append_~head.offset (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse1 (select |#memory_$Pointer$#0.offset| append_~head.base)) (.cse0 (select |#memory_$Pointer$#0.base| append_~head.base)) (.cse2 (bvadd append_~head.offset (_ bv8 64)))) (and (not (= append_~node~0.base append_~head.base)) (exists ((v_append_~head.base_BEFORE_CALL_5 (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| v_append_~head.base_BEFORE_CALL_5) (_ bv8 64))) (= (select (select |#memory_$Pointer$#0.offset| v_append_~head.base_BEFORE_CALL_5) (_ bv8 64)) (_ bv0 64)))) (not (= (_ bv0 64) append_~head.base)) (= (_ bv0 64) (select .cse0 (_ bv8 64))) (= (_ bv0 64) (select .cse1 (_ bv8 64))) (= append_~head.offset (_ bv0 64)) (= (select .cse1 .cse2) (_ bv0 64)) (= (_ bv0 64) (select .cse0 .cse2))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_9a3453dc_bbe0d1a_Treesizes_70_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~#c~0.base", "~#c~0.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#1.base| |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|)) (_ bv0 64))) (forall ((v_ArrVal_1201 (Array (_ BitVec 64) (_ BitVec 64))) (|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ bv1 1)) (select (select (store |#memory_$Pointer$#1.base| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| v_ArrVal_1201) |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#1.base| |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|)))) (and (not (= .cse0 (_ bv0 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_9aec5bd9_96008fad_Treesizes_21_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_getRandomByteStream_~size#1", "ULTIMATE.start_getRandomByteStream_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_getRandomByteStream_~randomString~0#1.base", "ULTIMATE.start_getRandomByteStream_~randomString~0#1.offset"),
		};
		final String formulaAsString = "(and (not (bvslt |ULTIMATE.start_getRandomByteStream_~size#1| (_ bv1 32))) (= (_ bv0 32) |ULTIMATE.start_getRandomByteStream_~i~0#1|) (= (select |#length| |ULTIMATE.start_getRandomByteStream_~randomString~0#1.base|) ((_ zero_extend 32) |ULTIMATE.start_getRandomByteStream_~size#1|)) (not (bvsgt |ULTIMATE.start_getRandomByteStream_~size#1| (_ bv500 32))) (= (_ bv0 64) |ULTIMATE.start_getRandomByteStream_~randomString~0#1.offset|))";
		final String expectedResultAsString = "(and (= (_ bv0 32) |ULTIMATE.start_getRandomByteStream_~i~0#1|) (= (select |#length| |ULTIMATE.start_getRandomByteStream_~randomString~0#1.base|) ((_ zero_extend 32) |ULTIMATE.start_getRandomByteStream_~size#1|)) (bvslt (_ bv0 32) |ULTIMATE.start_getRandomByteStream_~size#1|) (not (bvsgt |ULTIMATE.start_getRandomByteStream_~size#1| (_ bv500 32))) (= (_ bv0 64) |ULTIMATE.start_getRandomByteStream_~randomString~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_9be6c1a3_b1bf961b_Treesizes_31_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~path1~0.offset", "~output_buf~0.base", "~path1~0.base", "~path2~0.base"),
		};
		final String formulaAsString = "(and (= (_ bv200 64) (select |#length| ~output_buf~0.base)) (or (= (_ bv200 64) (select |#length| ~path1~0.base)) (and (not (= ~output_buf~0.base ~path2~0.base)) (= ~path1~0.base ~path2~0.base))) (= (_ bv0 64) ~path1~0.offset) (or (not (= ~path1~0.base ~path2~0.base)) (= (_ bv0 64) ~path1~0.base)))";
		final String expectedResultAsString = "(let ((.cse0 (= ~path1~0.base ~path2~0.base))) (and (= (_ bv200 64) (select |#length| ~output_buf~0.base)) (or (= (_ bv200 64) (select |#length| ~path1~0.base)) .cse0) (= (_ bv0 64) ~path1~0.offset) (or (not .cse0) (= (_ bv0 64) ~path1~0.base))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_9ca8f99e_113a1bab_Treesizes_20_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstpcpy_~to#1.base", "ULTIMATE.start_cstpcpy_~to#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv1 64) |ULTIMATE.start_cstpcpy_~to#1.offset|) (exists ((|v_ULTIMATE.start_main_~length1~0#1_18| (_ BitVec 32))) (and (bvslt (_ bv2 32) |v_ULTIMATE.start_main_~length1~0#1_18|) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_18|) (select |#length| |ULTIMATE.start_cstpcpy_~to#1.base|)))) (bvule (_ bv2 64) (select |#length| |ULTIMATE.start_cstpcpy_~to#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv1 64) |ULTIMATE.start_cstpcpy_~to#1.offset|) (exists ((|v_ULTIMATE.start_main_~length1~0#1_18| (_ BitVec 32))) (and (bvslt (_ bv2 32) |v_ULTIMATE.start_main_~length1~0#1_18|) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_18|) (select |#length| |ULTIMATE.start_cstpcpy_~to#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_9e2305bd_27e2a1a6_Treesizes_27_21() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~path1_len~0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~path1~0.offset", "~path1~0.base"),
		};
		final String formulaAsString = "(and (exists ((~output_buf~0.base (_ BitVec 64))) (= (_ bv200 64) (select |#length| ~output_buf~0.base))) (not (bvult (_ bv1 64) ((_ sign_extend 32) ~path1_len~0))) (bvsgt ~path1_len~0 (_ bv0 32)) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (= (_ bv0 64) ~path1~0.offset))";
		final String expectedResultAsString = "(and (not (bvult (_ bv1 64) ((_ sign_extend 32) ~path1_len~0))) (bvsgt ~path1_len~0 (_ bv0 32)) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (= (_ bv0 64) ~path1~0.offset))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_9f984923_1e60d73b_Treesizes_63_43() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "check_~x"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "check_~a.base", "check_~a.offset"),
		};
		final String formulaAsString = "(and (exists ((v_check_~n_BEFORE_CALL_6 (_ BitVec 32)) (v_check_~a.base_BEFORE_CALL_3 (_ BitVec 64))) (and (bvslt v_check_~n_BEFORE_CALL_6 (_ bv1073741824 32)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) v_check_~n_BEFORE_CALL_6)) (select |#length| v_check_~a.base_BEFORE_CALL_3)) (bvsge v_check_~n_BEFORE_CALL_6 (_ bv0 32)))) (exists ((v_check_~y_16 (_ BitVec 32)) (v_check_~n_9 (_ BitVec 32))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) v_check_~n_9)) (select |#length| check_~a.base)) (not (bvsge (_ bv0 32) v_check_~y_16)) (bvslt v_check_~y_16 v_check_~n_9) (bvslt v_check_~n_9 (_ bv1073741824 32)))) (= (_ bv1 32) check_~x) (= (_ bv0 64) check_~a.offset) (exists ((v_check_~y_17 (_ BitVec 32)) (v_check_~a.base_BEFORE_CALL_5 (_ BitVec 64)) (v_check_~n_10 (_ BitVec 32))) (and (bvslt v_check_~n_10 (_ bv1073741824 32)) (not (bvsge (_ bv0 32) v_check_~y_17)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) v_check_~n_10)) (select |#length| v_check_~a.base_BEFORE_CALL_5)) (bvslt v_check_~y_17 v_check_~n_10))))";
		final String expectedResultAsString = "(and (exists ((v_check_~n_BEFORE_CALL_6 (_ BitVec 32)) (v_check_~a.base_BEFORE_CALL_3 (_ BitVec 64))) (and (bvslt v_check_~n_BEFORE_CALL_6 (_ bv1073741824 32)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) v_check_~n_BEFORE_CALL_6)) (select |#length| v_check_~a.base_BEFORE_CALL_3)) (bvsge v_check_~n_BEFORE_CALL_6 (_ bv0 32)))) (= (_ bv1 32) check_~x) (= (_ bv0 64) check_~a.offset) (exists ((check_~n (_ BitVec 32)) (check_~y (_ BitVec 32))) (and (not (bvsge (_ bv0 32) check_~y)) (bvslt check_~y check_~n) (= (bvmul (_ bv4 64) ((_ zero_extend 32) check_~n)) (select |#length| check_~a.base)) (bvslt check_~n (_ bv1073741824 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_a1ce090f_fc3c6feb_Treesizes_24_23() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~arr~0#1.base", "ULTIMATE.start_main_~arr~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (and (= (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|)) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (not (bvuge ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|) (_ bv536870911 64))))) (bvule (_ bv4 64) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (= |ULTIMATE.start_main_~arr~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (let ((.cse0 ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|))) (and (= (bvmul (_ bv4 64) .cse0) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (not (bvuge .cse0 (_ bv536870911 64))) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32)))))) (= |ULTIMATE.start_main_~arr~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_a2957843_206cc20f_Treesizes_57_36() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base", "ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_main_~#latm_buffer~0#1.base| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#latm_buffer~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base|) |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset|)))) (not (= |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base|) |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset|))) (exists ((|v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset_BEFORE_CALL_4| (_ BitVec 64)) (|v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base_BEFORE_CALL_5|) |v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset_BEFORE_CALL_4|)))) (not (= |v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base_BEFORE_CALL_5| (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base_BEFORE_CALL_5|) |v_ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset_BEFORE_CALL_4|))))) (exists ((|ULTIMATE.start_main_~#latm_frame_size~0#1.base| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#latm_frame_size~0#1.base|)))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base|) |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.offset|))) (and (exists ((|ULTIMATE.start_main_~#latm_buffer~0#1.base| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#latm_buffer~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (not (= |ULTIMATE.start_latm_dmx_sync_frame_bs_~bs#1.base| .cse0)) (exists ((|ULTIMATE.start_main_~#latm_frame_size~0#1.base| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#latm_frame_size~0#1.base|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_a344a96a_3230f371_Treesizes_29_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "safe_calloc_#t~malloc4.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (select |old(#valid)| |safe_calloc_#t~malloc4.base|)) (= (store |old(#valid)| |safe_calloc_#t~malloc4.base| (_ bv1 1)) |#valid|) (exists ((|v_safe_calloc_#t~malloc4.base_BEFORE_CALL_7| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_7|))) (not (= (_ bv0 64) |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_7|)))) (not (= (_ bv0 64) |safe_calloc_#t~malloc4.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |old(#valid)| |safe_calloc_#t~malloc4.base|)) (= (store |old(#valid)| |safe_calloc_#t~malloc4.base| (_ bv1 1)) |#valid|) (not (= (_ bv0 64) |safe_calloc_#t~malloc4.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_a564652a_aed7ac06_Treesizes_70_55() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~len~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (_ bv2 32) |ULTIMATE.start_main_~len~0#1|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (_ bv2 32) |ULTIMATE.start_main_~len~0#1|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_a5f901ed_f7e04d12_Treesizes_13_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_cbzero_#t~post2#1"),
		};
		final String formulaAsString = "(and (not (bvslt (bvadd |ULTIMATE.start_cbzero_#t~post2#1| (_ bv1 32)) (_ bv1 32))) (not (bvsgt (bvadd |ULTIMATE.start_cbzero_#t~post2#1| (_ bv1 32)) (_ bv1 32))))";
		final String expectedResultAsString = "(= |ULTIMATE.start_cbzero_#t~post2#1| (_ bv0 32))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_a97708a9_dbd34d82_Treesizes_85_42() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_8| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_9| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_9|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_8|)) (_ bv0 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_9|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_8|)))) (= (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_9|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_8|) (_ bv0 64)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_9|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_8|))))) (= (_ bv0 1) (bvadd (select |#valid| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64))) (_ bv1 1))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (and (= (_ bv0 1) (bvadd (select |#valid| (select (select |#memory_$Pointer$#2.base| .cse0) (_ bv0 64))) (_ bv1 1))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_aabd0912_ed876b82_Treesizes_40_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (bvugt (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv0 64)) (bvult (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv199 64)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_9| (_ BitVec 64))) (and (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_9|) (_ bv18446744073709551615 64)) (_ bv199 64)) (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_9|) (_ bv18446744073709551615 64)) (_ bv0 64)))) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv199 64)) (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)))) (and (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (bvugt .cse0 (_ bv0 64)) (bvult .cse0 (_ bv199 64)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv199 64)) (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_abe126ea_d6c9bb28_Treesizes_64_62() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_lcp_~l~0#1", "ULTIMATE.start_lcp_~y#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_lcp_~a#1.offset", "ULTIMATE.start_lcp_~a#1.base"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_lcp_~n#1| (_ BitVec 32))) (and (bvslt |ULTIMATE.start_lcp_~y#1| |ULTIMATE.start_lcp_~n#1|) (bvslt (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~y#1|) |ULTIMATE.start_lcp_~n#1|) (= (select |#length| |ULTIMATE.start_lcp_~a#1.base|) (bvmul ((_ zero_extend 32) |ULTIMATE.start_lcp_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_lcp_~n#1| (_ bv1073741824 32)))) (= (_ bv0 64) |ULTIMATE.start_lcp_~a#1.offset|) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32)))) (exists ((|ULTIMATE.start_lcp_~x#1| (_ BitVec 32))) (and (bvsge |ULTIMATE.start_lcp_~x#1| (_ bv0 32)) (bvule (bvadd (_ bv4 64) (bvmul ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~x#1|)) (_ bv4 64))) (select |#length| |ULTIMATE.start_lcp_~a#1.base|)))) (= (_ bv1 32) |ULTIMATE.start_lcp_~l~0#1|) (bvsge |ULTIMATE.start_lcp_~y#1| (_ bv0 32)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_lcp_~a#1.offset|) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ BitVec 32)) (|v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5|)) (select |#length| |v_ULTIMATE.start_main_~a~0#1.base_BEFORE_CALL_6|)) (bvsge |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv0 32)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_5| (_ bv1073741824 32)))) (exists ((|ULTIMATE.start_lcp_~x#1| (_ BitVec 32)) (|ULTIMATE.start_lcp_~n#1| (_ BitVec 32))) (let ((.cse0 (select |#length| |ULTIMATE.start_lcp_~a#1.base|))) (and (bvslt |ULTIMATE.start_lcp_~y#1| |ULTIMATE.start_lcp_~n#1|) (bvsge |ULTIMATE.start_lcp_~x#1| (_ bv0 32)) (bvslt (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~y#1|) |ULTIMATE.start_lcp_~n#1|) (bvule (bvadd (_ bv4 64) (bvmul ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_lcp_~x#1|)) (_ bv4 64))) .cse0) (= .cse0 (bvmul ((_ zero_extend 32) |ULTIMATE.start_lcp_~n#1|) (_ bv4 64))) (bvslt |ULTIMATE.start_lcp_~n#1| (_ bv1073741824 32))))) (= (_ bv1 32) |ULTIMATE.start_lcp_~l~0#1|) (bvsge |ULTIMATE.start_lcp_~y#1| (_ bv0 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ac27346a_25b219f3_Treesizes_81_55() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#ldvarg11~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg11~0#1.base|))) (exists ((|ldv_init_zalloc_#t~malloc72.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ldv_init_zalloc_#t~malloc72.base|))) (not (= (_ bv0 64) |ldv_init_zalloc_#t~malloc72.base|)))) (exists ((|v_ldv_init_zalloc_#t~malloc72.base_20| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_20|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_20|))))) (exists ((|ULTIMATE.start_main_~#ldvarg16~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg5~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg12~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg16~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg16~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg5~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg12~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)))))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg11~0#1.base|))) (exists ((|ULTIMATE.start_main_~#ldvarg16~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg5~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg12~0#1.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg16~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg16~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg5~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg12~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ac39f4e4_3b7810d0_Treesizes_23_18() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~arr~0#1.base", "ULTIMATE.start_main_~arr~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (and (= (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|)) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32))))) (bvule (_ bv4 64) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (= |ULTIMATE.start_main_~arr~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(and (exists ((|ULTIMATE.start_main_~length~0#1| (_ BitVec 32))) (and (= (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_main_~length~0#1|)) (select |#length| |ULTIMATE.start_main_~arr~0#1.base|)) (not (bvslt |ULTIMATE.start_main_~length~0#1| (_ bv1 32))))) (= |ULTIMATE.start_main_~arr~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ace97ed_601ef178_Treesizes_49_22() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(and (exists ((v_check_~y_BEFORE_CALL_3 (_ BitVec 32)) (v_check_~a.base_BEFORE_CALL_8 (_ BitVec 64))) (and (bvslt (bvadd (_ bv1 32) v_check_~y_BEFORE_CALL_3) (_ bv1073741824 32)) (not (bvsge (_ bv0 32) v_check_~y_BEFORE_CALL_3)) (= (select |#length| v_check_~a.base_BEFORE_CALL_8) (bvmul (_ bv4 64) ((_ zero_extend 32) (bvadd (_ bv1 32) v_check_~y_BEFORE_CALL_3)))) (bvslt (_ bv0 32) (bvadd (_ bv1 32) v_check_~y_BEFORE_CALL_3)))) (exists ((v_check_~n_BEFORE_CALL_2 (_ BitVec 32)) (v_check_~a.base_BEFORE_CALL_7 (_ BitVec 64))) (and (bvslt (_ bv0 32) v_check_~n_BEFORE_CALL_2) (bvslt v_check_~n_BEFORE_CALL_2 (_ bv1073741824 32)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) v_check_~n_BEFORE_CALL_2)) (select |#length| v_check_~a.base_BEFORE_CALL_7)) (not (bvsge (_ bv0 32) (bvadd v_check_~n_BEFORE_CALL_2 (_ bv4294967295 32)))))))";
		final String expectedResultAsString = "(exists ((v_check_~n_BEFORE_CALL_2 (_ BitVec 32)) (v_check_~a.base_BEFORE_CALL_7 (_ BitVec 64))) (and (bvslt (_ bv0 32) v_check_~n_BEFORE_CALL_2) (bvslt v_check_~n_BEFORE_CALL_2 (_ bv1073741824 32)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) v_check_~n_BEFORE_CALL_2)) (select |#length| v_check_~a.base_BEFORE_CALL_7)) (not (bvsge (_ bv0 32) (bvadd v_check_~n_BEFORE_CALL_2 (_ bv4294967295 32))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ad32f041_7f4ea394_Treesizes_159_147() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_f_#t~malloc2#1.base", "ULTIMATE.start_f_~j~0#1.base", "ULTIMATE.start_f_#t~malloc4#1.base", "ULTIMATE.start_f_#t~malloc5#1.base", "ULTIMATE.start_f_~l_ref~0#1.base", "ULTIMATE.start_f_#t~malloc3#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base|)) (= |ULTIMATE.start_f_~j~0#1.base| |ULTIMATE.start_f_#t~malloc5#1.base|) (= |ULTIMATE.start_f_~l_ref~0#1.base| |ULTIMATE.start_f_#t~malloc3#1.base|) (or (and (exists ((v_ArrVal_342 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base| v_ArrVal_342) |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base|)))) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_f_#t~malloc5#1.base|))) (= |ULTIMATE.start_f_#t~malloc2#1.base| |ULTIMATE.start_f_#t~malloc5#1.base|)) (and (not (= |ULTIMATE.start_f_#t~malloc2#1.base| |ULTIMATE.start_f_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base|)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_f_#t~malloc2#1.base|)) |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_f_#t~malloc5#1.base|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base|)) (not (= |ULTIMATE.start_f_#t~malloc2#1.base| |ULTIMATE.start_f_#t~malloc4#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base|))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_f_#t~malloc5#1.base|))) (= |ULTIMATE.start_f_#t~malloc2#1.base| |ULTIMATE.start_f_#t~malloc4#1.base|) (exists ((v_ArrVal_342 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base| v_ArrVal_342) |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base|)))))))";
		final String expectedResultAsString = "(and (let ((.cse6 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)))) (let ((.cse7 (store .cse6 |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1))) (.cse5 (select |#valid| |ULTIMATE.start_f_#t~malloc5#1.base|))) (let ((.cse1 (= |#valid| (store .cse7 |ULTIMATE.start_f_#t~malloc5#1.base| .cse5))) (.cse3 (= |ULTIMATE.start_f_#t~malloc2#1.base| |ULTIMATE.start_f_#t~malloc5#1.base|)) (.cse0 (= (_ bv0 1) (select .cse7 |ULTIMATE.start_f_#t~malloc5#1.base|))) (.cse2 (= |ULTIMATE.start_f_#t~malloc2#1.base| |ULTIMATE.start_f_#t~malloc4#1.base|)) (.cse4 (= (_ bv0 1) (select .cse6 |ULTIMATE.start_f_#t~malloc4#1.base|)))) (or (and (exists ((v_ArrVal_342 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base| v_ArrVal_342) |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base|))) .cse0 .cse1 .cse2) (and (exists ((v_ArrVal_342 (_ BitVec 1))) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base| v_ArrVal_342) |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base|))) .cse1 .cse3 .cse4) (and (not .cse3) .cse0 (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_f_#t~malloc2#1.base|)) |ULTIMATE.start_f_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_f_#t~malloc5#1.base| .cse5)) (not .cse2) .cse4))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc2#1.base|)) (= |ULTIMATE.start_f_~j~0#1.base| |ULTIMATE.start_f_#t~malloc5#1.base|) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_f_#t~malloc3#1.base|)) (= |ULTIMATE.start_f_~l_ref~0#1.base| |ULTIMATE.start_f_#t~malloc3#1.base|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_adf64998_2ef4b175_Treesizes_109_87() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#myStruct~1#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myStruct~1#1.base_14|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myStruct~1#1.base_14| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)))) (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#myStruct~1#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myStruct~1#1.base_14|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)) (= (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myStruct~1#1.base_14| (_ bv0 1)) |#valid|) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)) |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)))))";
		final String expectedResultAsString = "(and (or (exists ((|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64))) (let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|)) (exists ((|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64))) (and (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1))) (= (_ bv0 1) (select .cse0 |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|))))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|)))) (exists ((|v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ BitVec 64))) (let ((.cse1 (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv1 1)))) (and (exists ((|v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ BitVec 64))) (and (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| (_ bv0 1))) (not (= |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14| |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)) (= (_ bv0 1) (select .cse1 |v_ULTIMATE.start_CWE476_NULL_Pointer_Dereference__struct_67b_goodG2BSink_~#myStruct#1.base_14|)))) (= (_ bv0 1) (select .cse1 |v_ULTIMATE.start_goodG2B_~#myStruct~0#1.base_14|))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#tmpData~0#1.base_15|))))) (= |ULTIMATE.start_main_old_#valid#1| |#valid|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_aec6cf34_5935e639_Treesizes_31_30() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_getRandomByteStream_~size#1", "ULTIMATE.start_getRandomByteStream_~i~0#1", "ULTIMATE.start_main_~size~2#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_getRandomByteStream_~randomString~0#1.base", "ULTIMATE.start_getRandomByteStream_~randomString~0#1.offset"),
		};
		final String formulaAsString = "(and (not (bvslt |ULTIMATE.start_main_~size~2#1| (_ bv5 32))) (= (select |#length| |ULTIMATE.start_getRandomByteStream_~randomString~0#1.base|) ((_ zero_extend 32) |ULTIMATE.start_getRandomByteStream_~size#1|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_getRandomByteStream_~randomString~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_getRandomByteStream_~randomString~0#1.offset|) (= |ULTIMATE.start_getRandomByteStream_~size#1| |ULTIMATE.start_main_~size~2#1|) (not (bvsgt |ULTIMATE.start_main_~size~2#1| (_ bv5000 32))) (= (_ bv4 32) |ULTIMATE.start_getRandomByteStream_~i~0#1|))";
		final String expectedResultAsString = "(and (= (select |#length| |ULTIMATE.start_getRandomByteStream_~randomString~0#1.base|) ((_ zero_extend 32) |ULTIMATE.start_getRandomByteStream_~size#1|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_getRandomByteStream_~randomString~0#1.base|))) (bvslt (_ bv4 32) |ULTIMATE.start_getRandomByteStream_~size#1|) (= (_ bv0 64) |ULTIMATE.start_getRandomByteStream_~randomString~0#1.offset|) (= |ULTIMATE.start_getRandomByteStream_~size#1| |ULTIMATE.start_main_~size~2#1|) (not (bvsgt |ULTIMATE.start_main_~size~2#1| (_ bv5000 32))) (= (_ bv4 32) |ULTIMATE.start_getRandomByteStream_~i~0#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_af39e638_4dc96812_Treesizes_24_4() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~length1~0#1"),
		};
		final String formulaAsString = "(or (and (bvule ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))) (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32))))) (bvule (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |ULTIMATE.start_main_~length1~0#1| (_ bv4294967295 32)))) (_ bv1 64))) (bvslt (_ bv1 32) |ULTIMATE.start_main_~length1~0#1|))";
		final String expectedResultAsString = "(not (bvslt |ULTIMATE.start_main_~length1~0#1| (_ bv1 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_af61bd9d_57b7bae8_Treesizes_43_27() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort8, "ULTIMATE.start_call_cmp_antisymmetry_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (bvugt (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv0 64)) (bvult (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)) (_ bv199 64)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_9| (_ BitVec 64))) (and (bvult (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_9|) (_ bv18446744073709551615 64)) (_ bv199 64)) (bvugt (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base_BEFORE_CALL_9|) (_ bv18446744073709551615 64)) (_ bv0 64)))) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv199 64)) (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.base|) (_ bv18446744073709551615 64)))) (and (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_a~0#1.offset| (_ bv0 64)) (= (_ bv0 8) |ULTIMATE.start_call_cmp_antisymmetry_~i~0#1|) (bvugt .cse0 (_ bv0 64)) (bvult .cse0 (_ bv199 64)) (bvult |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv199 64)) (bvugt |ULTIMATE.start_call_cmp_antisymmetry_~num_digits_a~0#1| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_afd9a571_35dde2b7_Treesizes_74_72() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_goodB2G_~#data~3#1.offset", "ULTIMATE.start_goodB2G_~#data~3#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24|)) (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|))) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)) |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv1 1)) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|) (_ bv1 1))))))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse2 (select (select |#memory_$Pointer$.base| |ULTIMATE.start_goodB2G_~#data~3#1.base|) |ULTIMATE.start_goodB2G_~#data~3#1.offset|))) (and (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ BitVec 64))) (let ((.cse0 (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9| (_ bv0 1)))) (let ((.cse1 (store .cse0 |ULTIMATE.start_goodB2G_~#data~3#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_goodB2G_~#data~3#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~2#1.base_24| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc48#1.base_9|)) (= (_ bv0 1) (select .cse1 .cse2)) (= |#valid| (store .cse1 .cse2 (_ bv1 1))))))) (not (= (_ bv0 64) .cse2))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b15eb234_b46b2fb7_Treesizes_82_55() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26|)) (bvslt (_ bv0 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26|))) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10| (_ bv1073741824 32)))) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9| (_ bv1073741824 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25|))) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9| (_ bv0 32)) (= (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25|) (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9|))))) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_27| (_ BitVec 64))) (and (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_27|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_27|))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_27|)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6| (_ bv1073741824 32)) (bvslt (_ bv0 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_6|))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26|)) (bvslt (_ bv0 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26|))) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_26|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_10| (_ bv1073741824 32)))) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9| (_ bv1073741824 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25|))) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9| (_ bv0 32)) (= (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_25|) (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_9|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b16f578e_8a386000_Treesizes_24_14() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "safe_calloc_#in~size"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "safe_calloc_#t~malloc0.offset", "safe_calloc_#t~malloc0.base"),
		};
		final String formulaAsString = "(and (exists ((safe_calloc_~num (_ BitVec 32))) (= (select |#length| |safe_calloc_#t~malloc0.base|) (bvmul ((_ zero_extend 32) safe_calloc_~num) ((_ zero_extend 32) |safe_calloc_#in~size|)))) (exists ((safe_calloc_~num (_ BitVec 32)) (|v_safe_calloc_#in~size_BEFORE_CALL_4| (_ BitVec 32)) (|v_safe_calloc_#t~malloc0.base_BEFORE_CALL_5| (_ BitVec 64))) (= (select |#length| |v_safe_calloc_#t~malloc0.base_BEFORE_CALL_5|) (bvmul ((_ zero_extend 32) safe_calloc_~num) ((_ zero_extend 32) |v_safe_calloc_#in~size_BEFORE_CALL_4|)))) (= (_ bv0 64) |safe_calloc_#t~malloc0.offset|))";
		final String expectedResultAsString = "(and (exists ((safe_calloc_~num (_ BitVec 32))) (= (select |#length| |safe_calloc_#t~malloc0.base|) (bvmul ((_ zero_extend 32) safe_calloc_~num) ((_ zero_extend 32) |safe_calloc_#in~size|)))) (= (_ bv0 64) |safe_calloc_#t~malloc0.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b381474b_a83dacd5_Treesizes_36_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~A~0.offset", "ULTIMATE.start_init_~p#1.base", "~B~0.offset", "~B~0.base", "ULTIMATE.start_main_~p~1#1.offset", "~A~0.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) ~B~0.offset) (or (= ~B~0.base ~A~0.base) (= ~A~0.base |ULTIMATE.start_init_~p#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| ~A~0.base) (_ bv4 64)))) (or (= ~B~0.base ~A~0.base) (not (= ~A~0.base |ULTIMATE.start_init_~p#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~p~1#1.offset|) (= ~A~0.offset (_ bv0 64)) (not (= (_ bv0 64) ~B~0.base)))";
		final String expectedResultAsString = "(let ((.cse0 (= ~B~0.base ~A~0.base))) (and (or .cse0 (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| ~A~0.base) (_ bv4 64)))) (= (_ bv0 64) ~B~0.offset) (or .cse0 (not (= ~A~0.base |ULTIMATE.start_init_~p#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~p~1#1.offset|) (= ~A~0.offset (_ bv0 64)) (not (= (_ bv0 64) ~B~0.base))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b3dfd114_c6a1a348_Treesizes_15_14() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_getRandomByteStream_~size#1", "ULTIMATE.start_getRandomByteStream_~i~0#1", "ULTIMATE.start_main_~size~1#1"),
		};
		final String formulaAsString = "(and (not (bvslt |ULTIMATE.start_main_~size~1#1| (_ bv1 32))) (not (bvsgt |ULTIMATE.start_main_~size~1#1| (_ bv500 32))) (= (_ bv0 32) |ULTIMATE.start_getRandomByteStream_~i~0#1|) (= |ULTIMATE.start_getRandomByteStream_~size#1| |ULTIMATE.start_main_~size~1#1|))";
		final String expectedResultAsString = "(and (not (bvsgt |ULTIMATE.start_main_~size~1#1| (_ bv500 32))) (= (_ bv0 32) |ULTIMATE.start_getRandomByteStream_~i~0#1|) (bvslt (_ bv0 32) |ULTIMATE.start_getRandomByteStream_~size#1|) (= |ULTIMATE.start_getRandomByteStream_~size#1| |ULTIMATE.start_main_~size~1#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b4c1b19c_b503e69b_Treesizes_43_39() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~a~0#1.offset", "ULTIMATE.start_main_~a~0#1.base", "ULTIMATE.start_main_~p~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~p~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (or (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64))) (= |ULTIMATE.start_main_~a~0#1.base| |ULTIMATE.start_main_~p~0#1.base|)) (= (_ bv12 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~a~0#1.base|) (_ bv4 64))) (= .cse0 |ULTIMATE.start_main_~p~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_main_~a~0#1.offset|) (not (= |ULTIMATE.start_main_~a~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~a~0#1.base| .cse0)) (= (_ bv12 64) (select |#length| .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b56ad70d_e89ba65b_Treesizes_25_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~path1~0.offset", "~output_len~0", "~path1~0.base"),
		};
		final String formulaAsString = "(or (and (bvule ~path1~0.offset (bvadd (_ bv1 64) ~path1~0.offset)) (forall ((v_~output_buf~0.base_17 (_ BitVec 64))) (bvule (bvadd (_ bv1 64) ~path1~0.offset) (select (store |#length| v_~output_buf~0.base_17 ~output_len~0) ~path1~0.base)))) (and (= (_ bv0 64) ~path1~0.base) (= (_ bv0 64) ~path1~0.offset)))";
		final String expectedResultAsString = "(or (let ((.cse0 (bvadd (_ bv1 64) ~path1~0.offset))) (and (bvule ~path1~0.offset .cse0) (forall ((v_~output_buf~0.base_15 (_ BitVec 64))) (bvule .cse0 (select (store |#length| v_~output_buf~0.base_15 ~output_len~0) ~path1~0.base))))) (and (= (_ bv0 64) ~path1~0.base) (= (_ bv0 64) ~path1~0.offset)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b6721570_73e7818d_Treesizes_58_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
		};
		final String formulaAsString = "(and (or (forall ((|v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2| (_ BitVec 64))) (or (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2|))))) (forall ((|v_ldv_malloc_#res.base_6| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ldv_malloc_#res.base_6|))))) (forall ((|v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2| (_ BitVec 64))) (or (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2|)))) (forall ((|v_ldv_malloc_#res.base_6| (_ BitVec 64))) (or (= (_ bv0 64) |v_ldv_malloc_#res.base_6|) (not (= (_ bv0 1) (select |#valid| |v_ldv_malloc_#res.base_6|))) (forall ((v_DerPreprocessor_2 (_ BitVec 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ldv_malloc_#res.base_6| v_DerPreprocessor_2) |v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2|)))))))))";
		final String expectedResultAsString = "(forall ((|v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2| (_ BitVec 64))) (or (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |old(#valid)| |v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_entry_point_~a10~0#1.base_BEFORE_CALL_2|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b67cdc5f_951e36e5_Treesizes_44_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_update_at_~head#1.offset", "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base", "#StackHeapBarrier", "ULTIMATE.start_dll_update_at_~head#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (bvult (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |#StackHeapBarrier|) (forall ((v_ArrVal_1671 (Array (_ BitVec 64) (_ BitVec 64)))) (bvult (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_update_at_~head#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_update_at_~head#1.offset|)) v_ArrVal_1671) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) |#StackHeapBarrier|)) (= |ULTIMATE.start_dll_update_at_~head#1.base| |ULTIMATE.start_main_~s~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_dll_update_at_~head#1.offset|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (bvult .cse0 |#StackHeapBarrier|) (= |ULTIMATE.start_dll_update_at_~head#1.base| |ULTIMATE.start_main_~s~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_dll_update_at_~head#1.offset|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b6d5c85_4cbeb822_Treesizes_107_28() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| (_ bv0 64))) (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ BitVec 64))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14|)) (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| (_ bv0 1)) |#valid|))))) (exists ((|v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| (_ BitVec 64))) (and (exists ((v_prenex_2 (_ BitVec 64)) (|v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14| (_ BitVec 64)) (v_prenex_1 (_ BitVec 64))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_2)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv0 1)) v_prenex_1 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv1 1)) v_prenex_1)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv0 1)) v_prenex_1 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14|)) (not (= |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14|)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv0 1)) v_prenex_1 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#myUnion~1#1.base_14| (_ bv0 1))))) (not (= |v_ULTIMATE.start_goodB2G_~data_0~1#1.base_9| (_ bv0 64))))))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_old_#valid#1| |#valid|) (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ BitVec 64))) (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8| (_ bv0 1))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc71#1.base_8|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#myUnion~0#1.base_14|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b6fe3b43_c8cd56c0_Treesizes_133_117() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_vq_getchain_~i~3#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_vq_getchain_~iov#1.base", "ULTIMATE.start_main_~#iov~0#1.offset", "ULTIMATE.start_vq_getchain_~iov#1.offset", "ULTIMATE.start_main_~#iov~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (bvule (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_vq_getchain_~i~3#1|)))) (select |#length| |ULTIMATE.start_vq_getchain_~iov#1.base|)) (or (= (_ bv128 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~#iov~0#1.base|) |ULTIMATE.start_main_~#iov~0#1.offset|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~#iov~0#1.base|) |ULTIMATE.start_main_~#iov~0#1.offset|) |ULTIMATE.start_main_~#iov~0#1.base|)) (bvule (bvadd (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) |ULTIMATE.start_vq_getchain_~iov#1.offset|) (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) |ULTIMATE.start_vq_getchain_~iov#1.offset|)) (= (_ bv8 64) (select |#length| |ULTIMATE.start_main_~#iov~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~#iov~0#1.base|) |ULTIMATE.start_main_~#iov~0#1.offset|)) (or (and (bvule (bvadd |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul ((_ sign_extend 32) (bvadd (_ bv2 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) (_ bv4 64))) (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul ((_ sign_extend 32) (bvadd (_ bv2 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) (_ bv4 64)))) (bvule (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul ((_ sign_extend 32) (bvadd (_ bv2 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) (_ bv4 64))) (select |#length| |ULTIMATE.start_vq_getchain_~iov#1.base|))) (not (bvule (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_vq_getchain_~i~3#1|)))) (select |#length| |ULTIMATE.start_vq_getchain_~iov#1.base|)))) (bvule (bvadd (_ bv4 64) (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) |ULTIMATE.start_vq_getchain_~iov#1.offset|) (select |#length| |ULTIMATE.start_vq_getchain_~iov#1.base|)) (bvule (bvadd |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_vq_getchain_~i~3#1|)))) (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_vq_getchain_~i~3#1|))))))";
		final String expectedResultAsString = "(let ((.cse7 (bvmul (_ bv4 64) ((_ sign_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_vq_getchain_~i~3#1|)))) (.cse5 (bvmul (_ bv4 64) ((_ sign_extend 32) |ULTIMATE.start_vq_getchain_~i~3#1|))) (.cse3 (bvmul ((_ sign_extend 32) (bvadd (_ bv2 32) |ULTIMATE.start_vq_getchain_~i~3#1|)) (_ bv4 64)))) (let ((.cse4 (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| .cse3)) (.cse6 (bvadd (_ bv4 64) .cse5 |ULTIMATE.start_vq_getchain_~iov#1.offset|)) (.cse1 (select |#length| |ULTIMATE.start_vq_getchain_~iov#1.base|)) (.cse0 (bvadd (_ bv4 64) |ULTIMATE.start_vq_getchain_~iov#1.offset| .cse7))) (and (bvule .cse0 .cse1) (let ((.cse2 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~#iov~0#1.base|) |ULTIMATE.start_main_~#iov~0#1.offset|))) (or (= (_ bv128 64) (select |#length| .cse2)) (= .cse2 |ULTIMATE.start_main_~#iov~0#1.base|))) (bvule (bvadd |ULTIMATE.start_vq_getchain_~iov#1.offset| .cse3) .cse4) (bvule .cse4 .cse1) (bvule (bvadd .cse5 |ULTIMATE.start_vq_getchain_~iov#1.offset|) .cse6) (= (_ bv8 64) (select |#length| |ULTIMATE.start_main_~#iov~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~#iov~0#1.base|) |ULTIMATE.start_main_~#iov~0#1.offset|)) (bvule .cse6 .cse1) (bvule (bvadd |ULTIMATE.start_vq_getchain_~iov#1.offset| .cse7) .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b78a00ea_1db5b3a7_Treesizes_60_55() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrcpy_~to#1.base", "ULTIMATE.start_cstrcpy_~to#1.offset"),
		};
		final String formulaAsString = "(and (or (exists ((|ULTIMATE.start_main_~length2~0#1| (_ BitVec 32)) (|ULTIMATE.start_cstrcpy_~from#1.base| (_ BitVec 64))) (and (bvslt (_ bv0 32) (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32))) (= ((_ sign_extend 32) |ULTIMATE.start_main_~length2~0#1|) (select |#length| |ULTIMATE.start_cstrcpy_~from#1.base|)) (not (bvslt (_ bv1 32) (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32)))) (exists ((|v_ULTIMATE.start_main_~length1~0#1_16| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_16| |ULTIMATE.start_main_~length2~0#1|)) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_16|) (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|)))))) (exists ((|ULTIMATE.start_main_~length2~0#1| (_ BitVec 32))) (and (bvslt (_ bv0 32) (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32))) (= ((_ sign_extend 32) |ULTIMATE.start_main_~length2~0#1|) (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|)) (not (bvslt (_ bv1 32) (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32))))))) (= (_ bv0 64) |ULTIMATE.start_cstrcpy_~to#1.offset|) (bvule (_ bv1 64) (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|)))";
		final String expectedResultAsString = "(and (let ((.cse1 (select |#length| |ULTIMATE.start_cstrcpy_~to#1.base|))) (or (exists ((|ULTIMATE.start_main_~length2~0#1| (_ BitVec 32)) (|ULTIMATE.start_cstrcpy_~from#1.base| (_ BitVec 64))) (let ((.cse0 (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32)))) (and (bvslt (_ bv0 32) .cse0) (= ((_ sign_extend 32) |ULTIMATE.start_main_~length2~0#1|) (select |#length| |ULTIMATE.start_cstrcpy_~from#1.base|)) (not (bvslt (_ bv1 32) .cse0)) (exists ((|v_ULTIMATE.start_main_~length1~0#1_16| (_ BitVec 32))) (and (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_16| |ULTIMATE.start_main_~length2~0#1|)) (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~length1~0#1_16|) .cse1)))))) (exists ((|ULTIMATE.start_main_~length2~0#1| (_ BitVec 32))) (let ((.cse2 (bvadd |ULTIMATE.start_main_~length2~0#1| (_ bv4294967295 32)))) (and (bvslt (_ bv0 32) .cse2) (= ((_ sign_extend 32) |ULTIMATE.start_main_~length2~0#1|) .cse1) (not (bvslt (_ bv1 32) .cse2))))))) (= (_ bv0 64) |ULTIMATE.start_cstrcpy_~to#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_b8141832_70876b08_Treesizes_43_43() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "append_~head.offset", "append_~head.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((|v_append_#t~ret56.base_17| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret56.base_17|))) (forall ((v_ArrVal_389 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.offset| |v_append_#t~ret56.base_17| v_ArrVal_389) append_~head.base) (bvadd append_~head.offset (_ bv8 64))))))) (forall ((|v_append_#t~ret56.base_17| (_ BitVec 64))) (or (forall ((v_ArrVal_388 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.base| |v_append_#t~ret56.base_17| v_ArrVal_388) append_~head.base) (bvadd append_~head.offset (_ bv8 64))))) (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret56.base_17|))))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd append_~head.offset (_ bv8 64)))) (and (forall ((|v_append_#t~ret56.base_14| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret56.base_14|))) (forall ((v_ArrVal_348 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.offset| |v_append_#t~ret56.base_14| v_ArrVal_348) append_~head.base) .cse0))))) (forall ((|v_append_#t~ret56.base_14| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_append_#t~ret56.base_14|))) (forall ((v_ArrVal_349 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#2.base| |v_append_#t~ret56.base_14| v_ArrVal_349) append_~head.base) .cse0)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_bb0f5550_c5228a38_Treesizes_109_57() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset"),
		};
		final String formulaAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (forall ((v_ArrVal_1473 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv4 64) (select (select (store |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1473) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1473) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (forall ((v_ArrVal_1473 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1474 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv12 64) (select (select (store |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1473) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (select |#length| (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1474) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_bb4eea97_722d756c_Treesizes_322_300() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_test_fun_#t~malloc4#1.base", "ULTIMATE.start_test_fun_#t~malloc5#1.base", "ULTIMATE.start_test_fun_#t~malloc3#1.base", "ULTIMATE.start_test_fun_#t~malloc2#1.base"),
		};
		final String formulaAsString = "(and (or (and (or (and (= (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|) (exists ((v_ArrVal_251 (_ BitVec 1)) (v_ArrVal_250 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_251) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) v_ArrVal_250)))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)))) (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (and (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|) (or (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (exists ((v_ArrVal_250 (_ BitVec 1))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_250) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)))) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (and (exists ((v_ArrVal_250 (_ BitVec 1))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_250) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)))) (= (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|) (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|) (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|) (exists ((v_ArrVal_251 (_ BitVec 1)) (v_ArrVal_250 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv0 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_251) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) v_ArrVal_250)))))) (and (not (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (or (and (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (and (exists ((v_ArrVal_251 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_251) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (not (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|))) (and (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc3#1.base|) (exists ((v_ArrVal_251 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_251) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))) (= (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) |#valid|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))";
		final String expectedResultAsString = "(and (let ((.cse10 (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (.cse14 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1))) (.cse13 (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (.cse12 (select |#valid| |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (let ((.cse1 (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| .cse13) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse12))) (.cse4 (= (store .cse14 |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse12) |#valid|)) (.cse7 (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc4#1.base|))) (.cse8 (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (.cse0 (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|))) (.cse5 (exists ((v_ArrVal_251 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_251) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)))) (.cse2 (not .cse10)) (.cse3 (= (_ bv0 1) (select .cse14 |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (.cse6 (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|))) (or (and .cse0 (or (and .cse1 .cse2 .cse3) (and .cse4 .cse5)) .cse6) (and .cse7 (= |ULTIMATE.start_test_fun_#t~malloc2#1.base| |ULTIMATE.start_test_fun_#t~malloc3#1.base|) .cse4 .cse5) (and .cse8 (let ((.cse9 (exists ((v_ArrVal_250 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_250) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))))) (or (and .cse7 .cse0 .cse1 .cse2 .cse9) (and .cse0 .cse4 (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc3#1.base|) .cse9) (and (exists ((v_ArrVal_251 (_ BitVec 1))) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv0 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_251) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) .cse7 .cse4 .cse10)))) (and .cse7 (not .cse8) .cse0 (let ((.cse11 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))) (or (and (= |#valid| (store (store .cse11 |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse12)) .cse5) (and (= |#valid| (store (store (store .cse11 |ULTIMATE.start_test_fun_#t~malloc3#1.base| .cse13) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| .cse12)) .cse2 .cse3))) (not .cse6))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_bbfe0af2_96049ba3_Treesizes_189_85() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (forall ((v_ArrVal_1543 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1541 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1540 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv12 64) (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1541) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (select |#length| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1543) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv20 64) (select |#length| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)) (forall ((v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1541 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1540 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv4 64) (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1541) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (bvadd (_ bv12 64) (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1541) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) .cse0)) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv20 64) (select |#length| .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_bcba47ab_2c1f2527_Treesizes_73_63() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_new_~p~1#1.base"),
		};
		final String formulaAsString = "(and (or (forall ((|~#c~0.base| (_ BitVec 64))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))))) (forall ((v_arrayElimCell_30 (_ BitVec 64)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ bv1 1)) |ULTIMATE.start_new_~p~1#1.base|)) (_ bv0 1)) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ bv1 1)) v_arrayElimCell_30))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|)))) (forall ((|~#c~0.base| (_ BitVec 64))) (or (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ bv1 1)) |ULTIMATE.start_new_~p~1#1.base|)) (_ bv0 1)) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|)))))))";
		final String expectedResultAsString = "(or (forall ((|~#c~0.base| (_ BitVec 64))) (not (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))))) (and (forall ((v_arrayElimCell_30 (_ BitVec 64)) (|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (let ((.cse0 (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ bv1 1)))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (bvadd (_ bv1 1) (select .cse0 |ULTIMATE.start_new_~p~1#1.base|)) (_ bv0 1)) (= (_ bv0 1) (bvadd (_ bv1 1) (select .cse0 v_arrayElimCell_30))) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|)))) (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23|))) (= (bvadd (_ bv1 1) (select (store |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_23| (_ bv1 1)) |ULTIMATE.start_new_~p~1#1.base|)) (_ bv0 1)) (= (_ bv0 64) |v_ULTIMATE.start_safe_malloc_#res#1.base_23|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_bce55706_a927d32c_Treesizes_51_40() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~data_init~0#1", "ULTIMATE.start_dll_circular_create_~data#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.base", "ULTIMATE.start_dll_circular_create_~last~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~last~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~last~0#1.base|)) (= (select (select |#memory_int#2| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) |ULTIMATE.start_dll_circular_create_~head~0#1.offset|) |ULTIMATE.start_main_~data_init~0#1|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~last~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~data#1| |ULTIMATE.start_main_~data_init~0#1|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~last~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (select (select |#memory_int#2| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) |ULTIMATE.start_dll_circular_create_~head~0#1.offset|) |ULTIMATE.start_main_~data_init~0#1|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_be59295_821e8080_Treesizes_33_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "#StackHeapBarrier"),
		};
		final String formulaAsString = "(and (exists ((|v_node_create_~temp~0#1.base_19| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_node_create_~temp~0#1.base_19|)) (bvult |v_node_create_~temp~0#1.base_19| |#StackHeapBarrier|))) (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (and (= |#valid| (store |old(#valid)| |node_create_~temp~0#1.base| (select |#valid| |node_create_~temp~0#1.base|))) (not (= (_ bv0 64) |node_create_~temp~0#1.base|)) (bvult |node_create_~temp~0#1.base| |#StackHeapBarrier|))) (not (= (_ bv0 64) (bvadd (_ bv1 64) |#StackHeapBarrier|))))";
		final String expectedResultAsString = "(and (exists ((|node_create_~temp~0#1.base| (_ BitVec 64))) (and (= |#valid| (store |old(#valid)| |node_create_~temp~0#1.base| (select |#valid| |node_create_~temp~0#1.base|))) (not (= (_ bv0 64) |node_create_~temp~0#1.base|)) (bvult |node_create_~temp~0#1.base| |#StackHeapBarrier|))) (not (= (_ bv0 64) (bvadd (_ bv1 64) |#StackHeapBarrier|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_be6f3bf3_f75ef263_Treesizes_19_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(or (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (_ bv3 64)))) (exists ((|ULTIMATE.start_CWE690_NULL_Deref_From_Return__char_malloc_67_bad_~data~0#1.base| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__char_malloc_67_bad_~data~0#1.base| (_ bv0 1)) (_ bv3 64))))))";
		final String expectedResultAsString = "(= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (_ bv3 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_bf85d5f4_67b26494_Treesizes_133_50() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~#c~0.base", "~#c~0.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.base", "#memory_$Pointer$#1.offset"),
		};
		final String formulaAsString = "(and (= (select |#length| (select (select |#memory_$Pointer$#1.base| |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))) (_ bv20 64)) (= (_ bv4 64) (select (select |#memory_$Pointer$#1.offset| |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))) (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_25| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_25|))) (forall ((v_ArrVal_1411 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1410 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1405 (_ BitVec 64))) (bvule (bvadd (select (select (store |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_safe_malloc_#res#1.base_25| v_ArrVal_1411) |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|)) (_ bv16 64)) (select (store |#length| |v_ULTIMATE.start_safe_malloc_#res#1.base_25| v_ArrVal_1405) (select (select (store |#memory_$Pointer$#1.base| |v_ULTIMATE.start_safe_malloc_#res#1.base_25| v_ArrVal_1410) |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))))))) (forall ((|v_ULTIMATE.start_safe_malloc_#res#1.base_25| (_ BitVec 64))) (or (forall ((v_ArrVal_1411 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (select (select (store |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_safe_malloc_#res#1.base_25| v_ArrVal_1411) |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|)) (_ bv8 64)) (bvadd (select (select (store |#memory_$Pointer$#1.offset| |v_ULTIMATE.start_safe_malloc_#res#1.base_25| v_ArrVal_1411) |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|)) (_ bv16 64)))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_safe_malloc_#res#1.base_25|))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#1.base| |~#c~0.base|) (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))))))";
		final String expectedResultAsString = "(let ((.cse1 (bvadd (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv16 64)) |~#c~0.offset|))) (let ((.cse0 (select (select |#memory_$Pointer$#1.base| |~#c~0.base|) .cse1))) (and (= (select |#length| .cse0) (_ bv20 64)) (= (_ bv4 64) (select (select |#memory_$Pointer$#1.offset| |~#c~0.base|) .cse1)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |~#c~0.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_c2b7260f_41d0ada5_Treesizes_19_12() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_CWE690_NULL_Deref_From_Return__char_malloc_66_bad_~data~1#1.base_7| (_ BitVec 64)) (|v_ULTIMATE.start_CWE690_NULL_Deref_From_Return__char_malloc_66_bad_~#dataArray~0#1.base_12| (_ BitVec 64))) (or (not (bvule (_ bv1 64) (select |#length| (_ bv1 64)))) (bvule (_ bv2 64) (select (store (store |#length| |v_ULTIMATE.start_CWE690_NULL_Deref_From_Return__char_malloc_66_bad_~#dataArray~0#1.base_12| (_ bv40 64)) |v_ULTIMATE.start_CWE690_NULL_Deref_From_Return__char_malloc_66_bad_~data~1#1.base_7| (_ bv20 64)) (_ bv1 64)))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#length| (_ bv1 64)))) (or (not (bvule (_ bv1 64) .cse0)) (bvule (_ bv2 64) .cse0)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_c618d24f_42d60dbb_Treesizes_200_182() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_test_fun_#t~malloc4#1.base", "ULTIMATE.start_test_fun_#t~malloc5#1.base", "ULTIMATE.start_test_fun_#t~malloc6#1.base", "ULTIMATE.start_test_fun_~c~0#1.base", "ULTIMATE.start_test_fun_#t~malloc2#1.base", "ULTIMATE.start_test_fun_#t~malloc3#1.base"),
		};
		final String formulaAsString = "(and (or (and (exists ((v_ArrVal_389 (_ BitVec 1))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_389) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base|)))) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc6#1.base|))) (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc6#1.base|)) (and (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc6#1.base|))) (exists ((v_ArrVal_389 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_389) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))) (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base|))) (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= |#valid| (store (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc6#1.base|))) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc6#1.base|)) (not (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base|)))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= |ULTIMATE.start_test_fun_~c~0#1.base| |ULTIMATE.start_test_fun_#t~malloc6#1.base|))";
		final String expectedResultAsString = "(let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (let ((.cse8 (store .cse0 |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)))) (let ((.cse7 (store .cse8 |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1))) (.cse4 (select |#valid| |ULTIMATE.start_test_fun_#t~malloc6#1.base|))) (let ((.cse3 (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc6#1.base|)) (.cse2 (= (_ bv0 1) (select .cse8 |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) (.cse1 (= |#valid| (store .cse7 |ULTIMATE.start_test_fun_#t~malloc6#1.base| .cse4))) (.cse5 (= |ULTIMATE.start_test_fun_#t~malloc3#1.base| |ULTIMATE.start_test_fun_#t~malloc5#1.base|)) (.cse6 (= (_ bv0 1) (select .cse7 |ULTIMATE.start_test_fun_#t~malloc6#1.base|)))) (or (and (exists ((v_ArrVal_389 (_ BitVec 1))) (= (_ bv0 1) (select (store (store (store .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_389) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base|))) .cse1 .cse2 .cse3) (and (= |#valid| (store (store (store (store .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc6#1.base| .cse4)) (not .cse3) (not .cse5) .cse2 .cse6) (and .cse1 (exists ((v_ArrVal_389 (_ BitVec 1))) (= (_ bv0 1) (select (store (store .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base| v_ArrVal_389) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc5#1.base|))) .cse5 .cse6))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (= (_ bv0 1) (select .cse0 |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= |ULTIMATE.start_test_fun_~c~0#1.base| |ULTIMATE.start_test_fun_#t~malloc6#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_c64709db_8f317454_Treesizes_45_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (forall ((v_ArrVal_1681 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1681) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_c64709db_e85f84f1_Treesizes_53_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (forall ((v_ArrVal_1681 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1679 (_ BitVec 64))) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base| (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) |ULTIMATE.start_main_~s~0#1.offset| v_ArrVal_1679)) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1681) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_c8d1b0e_d0ea1933_Treesizes_24_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "gf_bs_read_int_#in~bs#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_5| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_5|)))) (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_1| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_1|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |gf_bs_read_int_#in~bs#1.base|))))";
		final String expectedResultAsString = "(or (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |gf_bs_read_int_#in~bs#1.base|))) (forall ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_2| (_ BitVec 64))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~vps#1.base_BEFORE_CALL_2|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ca2bc0e8_de2d3179_Treesizes_67_61() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_test_fun_#t~malloc4#1.base", "ULTIMATE.start_test_fun_#t~malloc3#1.base", "ULTIMATE.start_test_fun_#t~malloc2#1.base"),
		};
		final String formulaAsString = "(and (or (and (= (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |#valid|) (exists ((v_ArrVal_146 (_ BitVec 1))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_146) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|))))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1))) (not (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) (let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)))) (or (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_test_fun_#t~malloc4#1.base|)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| (select |#valid| |ULTIMATE.start_test_fun_#t~malloc2#1.base|)) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1))) (not (= |ULTIMATE.start_test_fun_#t~malloc4#1.base| |ULTIMATE.start_test_fun_#t~malloc2#1.base|))) (and (= (store .cse0 |ULTIMATE.start_test_fun_#t~malloc4#1.base| (_ bv1 1)) |#valid|) (exists ((v_ArrVal_146 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_test_fun_#t~malloc2#1.base| v_ArrVal_146) |ULTIMATE.start_test_fun_#t~malloc3#1.base| (_ bv1 1)) |ULTIMATE.start_test_fun_#t~malloc4#1.base|)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_cd003c3c_410350c3_Treesizes_30_9() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#vps~0#1.base", "ULTIMATE.start_main_~#bs~1#1.base"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_main_old_#valid#1| (store (store |#valid| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv0 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv0 1))) (forall ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_22| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_22|))) (= (store (store (store |#valid| |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_22| (_ bv0 1)) |ULTIMATE.start_main_~#vps~0#1.base| (_ bv0 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv0 1)) |ULTIMATE.start_main_old_#valid#1|))))";
		final String expectedResultAsString = "(= |ULTIMATE.start_main_old_#valid#1| (store (store |#valid| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv0 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv0 1)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_cdfbad1c_cfc96e9b_Treesizes_87_83() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#2"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
		};
		final String formulaAsString = "(and (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (forall ((v_ArrVal_4318 (Array (_ BitVec 64) (_ BitVec 32)))) (= (_ bv0 32) (select (select (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_4318) |ULTIMATE.start_dll_create_~head~0#1.base|) |ULTIMATE.start_dll_create_~head~0#1.offset|)))) (forall ((v_arrayElimCell_96 (_ BitVec 64)) (v_ArrVal_4328 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_4324 (Array (_ BitVec 64) (_ BitVec 32))) (v_arrayElimCell_99 (_ BitVec 64))) (or (= (select (select (store (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_4324) |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_4328) v_arrayElimCell_96) v_arrayElimCell_99) (_ bv0 32)) (= (_ bv0 32) (select v_ArrVal_4328 |ULTIMATE.start_dll_create_~head~0#1.offset|)) (not (= v_ArrVal_4328 (store (select (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_4324) |ULTIMATE.start_dll_create_~head~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (select v_ArrVal_4328 (bvadd (_ bv16 64) |ULTIMATE.start_dll_create_~head~0#1.offset|))))))) (or (forall ((v_arrayElimCell_96 (_ BitVec 64)) (v_ArrVal_4328 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_4324 (Array (_ BitVec 64) (_ BitVec 32))) (v_arrayElimCell_99 (_ BitVec 64))) (or (not (= v_ArrVal_4328 (store v_ArrVal_4324 (bvadd (_ bv16 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (select v_ArrVal_4328 (bvadd (_ bv16 64) |ULTIMATE.start_dll_create_~head~0#1.offset|))))) (= (select (select (store (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_4324) |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_4328) v_arrayElimCell_96) v_arrayElimCell_99) (_ bv0 32)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|))))";
		final String expectedResultAsString = "(let ((.cse1 (bvadd (_ bv16 64) |ULTIMATE.start_dll_create_~head~0#1.offset|)) (.cse2 (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|))) (and (forall ((v_arrayElimCell_96 (_ BitVec 64)) (v_ArrVal_4328 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_4324 (Array (_ BitVec 64) (_ BitVec 32))) (v_arrayElimCell_99 (_ BitVec 64))) (let ((.cse0 (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_4324))) (or (= (select (select (store .cse0 |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_4328) v_arrayElimCell_96) v_arrayElimCell_99) (_ bv0 32)) (= (_ bv0 32) (select v_ArrVal_4328 |ULTIMATE.start_dll_create_~head~0#1.offset|)) (not (= v_ArrVal_4328 (store (select .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|) .cse1 (select v_ArrVal_4328 .cse1))))))) (or (= (select (select |#memory_int#2| |ULTIMATE.start_dll_create_~head~0#1.base|) |ULTIMATE.start_dll_create_~head~0#1.offset|) (_ bv0 32)) .cse2) (or (forall ((v_arrayElimCell_96 (_ BitVec 64)) (v_ArrVal_4328 (Array (_ BitVec 64) (_ BitVec 32))) (v_ArrVal_4324 (Array (_ BitVec 64) (_ BitVec 32))) (v_arrayElimCell_99 (_ BitVec 64))) (or (not (= v_ArrVal_4328 (store v_ArrVal_4324 .cse1 (select v_ArrVal_4328 .cse1)))) (= (select (select (store (store |#memory_int#2| |ULTIMATE.start_dll_create_~new_head~0#1.base| v_ArrVal_4324) |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_4328) v_arrayElimCell_96) v_arrayElimCell_99) (_ bv0 32)))) (not .cse2))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ce2d40de_29d8ab17_Treesizes_9_5() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
		};
		final String formulaAsString = "(forall ((|v_ULTIMATE.start_ec_glob_~#pcre_str~0#1.base_11| (_ BitVec 64))) (bvult (_ bv0 64) (select (store |#length| |v_ULTIMATE.start_ec_glob_~#pcre_str~0#1.base_11| (_ bv80 64)) (_ bv2 64))))";
		final String expectedResultAsString = "(bvult (_ bv0 64) (select |#length| (_ bv2 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ce8d3b48_f75a12b_Treesizes_112_52() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (forall ((v_ArrVal_1678 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1681 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1679 (_ BitVec 64))) (= (select (select (store (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base|) |ULTIMATE.start_dll_create_~new_head~0#1.offset| v_ArrVal_1679)) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1681) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= (_ bv0 64) .cse0)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_cfa759a9_f37f7aa2_Treesizes_98_39() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#vps~0#1.base", "ULTIMATE.start_main_~#bs~1#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base|)) (exists ((|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_7| (_ BitVec 64)) (v_DerPreprocessor_4 (_ BitVec 1)) (|v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#vps~0#1.base_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_20| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ bv0 1)) |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_20| v_DerPreprocessor_4) |v_ULTIMATE.start_main_~#vps~0#1.base_BEFORE_CALL_1|))) (not (= |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_7| |v_ULTIMATE.start_main_~#vps~0#1.base_BEFORE_CALL_1|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ bv0 1)) |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_20| v_DerPreprocessor_4) |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~bs#1.base_BEFORE_CALL_7|))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33|)) (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ bv0 1)) |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_20| (_ bv0 1))) (= (_ bv0 1) (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)) |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ bv0 1)) |v_ULTIMATE.start_gf_hevc_read_vps_bs_internal_~#layer_id_included_flag~0#1.base_20|)))) (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)) |ULTIMATE.start_main_~#bs~1#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#vps~0#1.base|)) (= (_ bv0 1) (select .cse0 |ULTIMATE.start_main_~#bs~1#1.base|)) (exists ((|v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ BitVec 64))) (let ((.cse1 (store .cse0 |ULTIMATE.start_main_~#bs~1#1.base| (_ bv1 1)))) (and (= (_ bv0 1) (select .cse1 |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33|)) (= (store .cse1 |v_ULTIMATE.start_initializeStream_~#bs~0#1.base_33| (_ bv0 1)) |#valid|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_d0158db2_395564e4_Treesizes_56_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (forall ((v_ArrVal_1681 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1681) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64))))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_d11e2852_fef69b1d_Treesizes_15_5() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~i_AB~0"),
		};
		final String formulaAsString = "(forall ((~Bn~0 (_ BitVec 32))) (or (not (bvslt (bvadd (_ bv1 32) ~i_AB~0) ~Bn~0)) (not (bvsge ~Bn~0 (_ bv0 32))) (bvslt (_ bv1 32) ~Bn~0)))";
		final String expectedResultAsString = "(bvsle (_ bv1 32) (bvadd (_ bv1 32) ~i_AB~0))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_d290cbcf_74da84aa_Treesizes_212_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~x~0#1.base", "ULTIMATE.start_main_~x~0#1.offset", "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (forall ((v_ArrVal_1305 (Array (_ BitVec 64) (_ BitVec 64)))) (or (forall ((v_ArrVal_1304 (_ BitVec 64))) (bvule (bvadd (_ bv20 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base| v_ArrVal_1305) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (select |#length| (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base| v_ArrVal_1305) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base| v_ArrVal_1305) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))))) (not (= v_ArrVal_1305 (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) (select v_ArrVal_1305 (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|))))))) (= |ULTIMATE.start_main_~x~0#1.base| |ULTIMATE.start_main_~head~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_main_~x~0#1.offset|) (forall ((v_ArrVal_1305 (Array (_ BitVec 64) (_ BitVec 64)))) (or (not (= v_ArrVal_1305 (store (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) (select v_ArrVal_1305 (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|))))) (forall ((v_ArrVal_1304 (_ BitVec 64))) (bvule (bvadd (_ bv16 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base| v_ArrVal_1305) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (bvadd (_ bv20 64) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~x~0#1.base| v_ArrVal_1305) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)) (select (select (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base| (store (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~x~0#1.base|) (bvadd (_ bv16 64) |ULTIMATE.start_main_~x~0#1.offset|) v_ArrVal_1304)) |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))))))) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_~x~0#1.base| |ULTIMATE.start_main_~head~0#1.base|) (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.offset|) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_main_~x~0#1.offset|) (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) (_ bv0 64))) (= (_ bv20 64) (select |#length| |ULTIMATE.start_main_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_d694acc9_ae61692c_Treesizes_125_50() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64))))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~head~0#1.offset| (_ bv0 64)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (forall ((|ULTIMATE.start_dll_circular_create_~last~0#1.base| (_ BitVec 64)) (v_ArrVal_1492 (Array (_ BitVec 64) (_ BitVec 64)))) (or (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|)) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1492) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~head~0#1.offset| (_ bv0 64)) (not (= .cse0 |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_d71b58b0_9de4d21a_Treesizes_38_19() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base", "#StackHeapBarrier"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (bvult (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |#StackHeapBarrier|) (forall ((v_ArrVal_1671 (Array (_ BitVec 64) (_ BitVec 64)))) (bvult (select (select (store |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) v_ArrVal_1671) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) |#StackHeapBarrier|)) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (bvult .cse0 |#StackHeapBarrier|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_d7b54222_1765aad3_Treesizes_157_57() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (forall ((v_ArrVal_1543 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1541 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1540 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv12 64) (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1541) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (select |#length| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1543) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)) (forall ((v_ArrVal_1542 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1541 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1540 (Array (_ BitVec 64) (_ BitVec 64)))) (bvule (bvadd (_ bv4 64) (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1541) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))) (bvadd (_ bv12 64) (select (select (store (store |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1541) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1540) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1542) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))))";
		final String expectedResultAsString = "(and (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))) (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.offset|) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= (_ bv20 64) (select |#length| |ULTIMATE.start_dll_create_~new_head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_dab16325_7198565a_Treesizes_160_66() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_circular_create_~last~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.offset", "ULTIMATE.start_dll_circular_create_~head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.base", "ULTIMATE.start_dll_circular_create_~new_head~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64))))) (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (not (= |ULTIMATE.start_dll_circular_create_~head~0#1.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~head~0#1.offset| (_ bv0 64)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (or (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64))))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (forall ((v_ArrVal_1490 (Array (_ BitVec 64) (_ BitVec 64))) (|ULTIMATE.start_dll_circular_create_~last~0#1.base| (_ BitVec 64))) (or (= |ULTIMATE.start_dll_circular_create_~last~0#1.base| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|))) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base| v_ArrVal_1490) |ULTIMATE.start_dll_circular_create_~last~0#1.base|) (bvadd |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (bvadd (_ bv4 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (_ bv4 64)))) (and (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.offset|) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~head~0#1.base|))) (= |ULTIMATE.start_dll_circular_create_~head~0#1.offset| (_ bv0 64)) (not (= .cse0 |ULTIMATE.start_dll_circular_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (not (= (_ bv0 64) .cse0)) (not (= (_ bv0 64) |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_circular_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_circular_create_~head~0#1.base|) (= |ULTIMATE.start_dll_circular_create_~last~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_dd401ce7_340e8846_Treesizes_49_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~list~0#1.offset", "ULTIMATE.start_main_~list~0#1.base", "ULTIMATE.start_main_~list2~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_11| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_11|) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_11|) (_ bv8 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~list~0#1.offset|) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|)))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~list~0#1.offset|) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_df411a22_72a91771_Treesizes_18_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#0"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_test_fun_~y_ref~0#1.base", "ULTIMATE.start_test_fun_~y_ref~0#1.offset"),
		};
		final String formulaAsString = "(or (bvsle (select (select |#memory_int#0| |ULTIMATE.start_test_fun_~y_ref~0#1.base|) |ULTIMATE.start_test_fun_~y_ref~0#1.offset|) (_ bv0 32)) (not (bvsle (bvmul (_ bv2 32) (select (select |#memory_int#0| |ULTIMATE.start_test_fun_~y_ref~0#1.base|) |ULTIMATE.start_test_fun_~y_ref~0#1.offset|)) (_ bv0 32))))";
		final String expectedResultAsString = "(bvslt (select (select |#memory_int#0| |ULTIMATE.start_test_fun_~y_ref~0#1.base|) |ULTIMATE.start_test_fun_~y_ref~0#1.offset|) (_ bv1073741824 32))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_df419bc5_7a58b0f2_Treesizes_15_8() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ldv_malloc_#res.base"),
		};
		final String formulaAsString = "(or (not (= (_ bv0 64) |ldv_malloc_#res.base|)) (forall ((|v_ULTIMATE.start_entry_point_~hdev~0#1.base_BEFORE_CALL_8| (_ BitVec 64))) (= (store |#valid| |v_ULTIMATE.start_entry_point_~hdev~0#1.base_BEFORE_CALL_8| (_ bv0 1)) (store |old(#valid)| |v_ULTIMATE.start_entry_point_~hdev~0#1.base_BEFORE_CALL_8| (_ bv0 1)))))";
		final String expectedResultAsString = "(or (not (= (_ bv0 64) |ldv_malloc_#res.base|)) (= |#valid| |old(#valid)|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e085008f_2415e5_Treesizes_22_14() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "#StackHeapBarrier", "ULTIMATE.start_entry_point_~array~0#1.base", "ULTIMATE.start_entry_point_~array~0#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#1.base"),
		};
		final String formulaAsString = "(and (bvult (_ bv0 64) |#StackHeapBarrier|) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.base| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv0 64))) (exists ((|v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_10| (_ BitVec 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.base| |v_ULTIMATE.start_entry_point_~array~0#1.base_BEFORE_CALL_10|) (_ bv0 64)))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|))";
		final String expectedResultAsString = "(and (bvult (_ bv0 64) |#StackHeapBarrier|) (= (_ bv0 64) (select (select |#memory_$Pointer$#1.base| |ULTIMATE.start_entry_point_~array~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_entry_point_~array~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e09e9bca_4a51190d_Treesizes_139_69() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset", "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv8 64) (select |#length| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11| (_ BitVec 64))) (and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)))) (= (select |#length| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|))) (_ bv8 64)) (not (= (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)))) (= (select (select |#memory_$Pointer$#2.offset| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_11|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_10|)) (_ bv0 64)))))";
		final String expectedResultAsString = "(let ((.cse1 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (.cse2 (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (let ((.cse0 (select (select |#memory_$Pointer$#2.base| .cse1) .cse2))) (and (= (_ bv8 64) (select |#length| .cse0)) (not (= .cse1 .cse0)) (not (= (_ bv0 64) .cse0)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| .cse1) .cse2)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e0b8dbce_c58dabde_Treesizes_58_38() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base", "ULTIMATE.start_dll_update_at_#t~mem10#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_update_at_#t~mem10#1.base|) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64))))) (forall ((v_ArrVal_1410 (_ BitVec 1)) (v_ArrVal_1407 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |ULTIMATE.start_main_~s~0#1.base| v_ArrVal_1410) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_update_at_#t~mem10#1.base| v_ArrVal_1407) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))))))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (= .cse0 |ULTIMATE.start_dll_update_at_#t~mem10#1.base|) (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| .cse0))) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e2eec22f_a1dec955_Treesizes_23_21() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "check_~n", "check_~x", "check_~y"),
		};
		final String formulaAsString = "(and (= check_~n (bvadd (_ bv1 32) check_~y)) (not (bvsge (_ bv0 32) check_~y)) (bvslt (bvadd (_ bv1 32) check_~y) (_ bv1073741824 32)) (bvslt (_ bv0 32) (bvadd (_ bv1 32) check_~y)) (= (_ bv0 32) check_~x))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (_ bv1 32) check_~y))) (and (= check_~n .cse0) (not (bvsge (_ bv0 32) check_~y)) (bvslt .cse0 (_ bv1073741824 32)) (bvslt check_~y check_~n) (= (_ bv0 32) check_~x)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e5453086_86c88ce3_Treesizes_30_25() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_getRandomString_~i~1#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_getRandomString_~randomString~1#1.base", "ULTIMATE.start_getRandomString_~randomString~1#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_getRandomString_~randomString~1#1.offset|) (= |ULTIMATE.start_getRandomString_~i~1#1| (_ bv0 32)) (bvule (_ bv1 64) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|)) (exists ((|ULTIMATE.start_getRandomString_~stringSize~0#1| (_ BitVec 32))) (and (not (bvsgt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv500 32))) (not (bvslt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv5 32))) (= ((_ zero_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_getRandomString_~stringSize~0#1|)) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|)))))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_getRandomString_~randomString~1#1.offset|) (= |ULTIMATE.start_getRandomString_~i~1#1| (_ bv0 32)) (exists ((|ULTIMATE.start_getRandomString_~stringSize~0#1| (_ BitVec 32))) (and (not (bvsgt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv500 32))) (not (bvslt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv5 32))) (= ((_ zero_extend 32) (bvadd (_ bv1 32) |ULTIMATE.start_getRandomString_~stringSize~0#1|)) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e5cc63ba_3aabb84a_Treesizes_35_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset"),
		};
		final String formulaAsString = "(and (= (_ bv8 64) (select |#length| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_4| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (= (select |#length| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_5|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_4|)) (_ bv8 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_5|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_4|)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		final String expectedResultAsString = "(and (= (_ bv8 64) (select |#length| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_e7158168_d1cd260_Treesizes_22_16() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "assume_or_exit_~condition", "assume_or_exit_#in~condition"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~path1~0.offset", "~path1~0.base"),
		};
		final String formulaAsString = "(and (exists ((~output_buf~0.base (_ BitVec 64))) (= (_ bv200 64) (select |#length| ~output_buf~0.base))) (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (= assume_or_exit_~condition |assume_or_exit_#in~condition|) (= (_ bv0 64) ~path1~0.offset))";
		final String expectedResultAsString = "(and (= (_ bv200 64) (select |#length| ~path1~0.base)) (not (= (_ bv0 64) ~path1~0.base)) (= assume_or_exit_~condition |assume_or_exit_#in~condition|) (= (_ bv0 64) ~path1~0.offset))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_eb8afbe_9b16fbc7_Treesizes_33_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrcat_~s~0#1.offset", "ULTIMATE.start_cstrcat_~s~0#1.base"),
		};
		final String formulaAsString = "(and (bvule (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|)) (exists ((|v_ULTIMATE.start_main_~length2~0#1_22| (_ BitVec 32))) (and (= (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_22| (_ bv4294967295 32)))) (= (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|) ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_22|)) (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_22| (_ bv2 32))))) (bvule |ULTIMATE.start_cstrcat_~s~0#1.offset| (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|)))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~length2~0#1_22| (_ BitVec 32))) (and (= (bvadd (_ bv1 64) |ULTIMATE.start_cstrcat_~s~0#1.offset|) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length2~0#1_22| (_ bv4294967295 32)))) (= (select |#length| |ULTIMATE.start_cstrcat_~s~0#1.base|) ((_ sign_extend 32) |v_ULTIMATE.start_main_~length2~0#1_22|)) (not (bvslt |v_ULTIMATE.start_main_~length2~0#1_22| (_ bv2 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ebe3f953_7db2277_Treesizes_55_55() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)))) (exists ((|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_3| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_24| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_24|)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_3| (_ bv1073741824 32)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_24|))) (bvslt (_ bv0 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_3|) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_3|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_24|)))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23| (_ BitVec 64)) (|v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2| (_ BitVec 32))) (and (bvslt (_ bv0 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2|) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|))) (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|)) (= (bvmul (_ bv4 64) ((_ zero_extend 32) |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2|)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_23|)) (bvslt |v_ULTIMATE.start_main_~n~0#1_BEFORE_CALL_2| (_ bv1073741824 32)))) (exists ((|v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ BitVec 32)) (|v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|))) (= (bvmul ((_ zero_extend 32) |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7|) (_ bv4 64)) (select |#length| |v_ULTIMATE.start_mkdup_~a#1.base_BEFORE_CALL_22|)) (bvslt |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv1073741824 32)) (bvsge |v_ULTIMATE.start_mkdup_~n#1_BEFORE_CALL_7| (_ bv0 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ecc70d69_77a3fee7_Treesizes_62_38() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~list~0#1.offset", "ULTIMATE.start_main_~list~0#1.base", "ULTIMATE.start_main_~list2~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (not (= |ULTIMATE.start_main_~list~0#1.base| (_ bv0 64))) (exists ((|v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_13| (_ BitVec 64)) (|v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_11| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_13|) (bvadd (_ bv8 64) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_11|))) (not (= |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_13| (_ bv0 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~list~0#1.base_BEFORE_CALL_13|) (bvadd (_ bv8 64) |v_ULTIMATE.start_main_~list~0#1.offset_BEFORE_CALL_11|))))) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (_ bv8 64) |ULTIMATE.start_main_~list~0#1.offset|))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~list~0#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~list2~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~list~0#1.base|) .cse0)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~list~0#1.base|) .cse0)) (not (= |ULTIMATE.start_main_~list~0#1.base| (_ bv0 64))) (not (= |ULTIMATE.start_main_~list~0#1.base| |ULTIMATE.start_main_~list2~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ed2d5fcf_60f3ed2b_Treesizes_76_69() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base", "ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base", "ULTIMATE.start_goodB2G_~#myStruct~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base|))) (not (= (_ bv0 64) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base|)) (or (and (= (_ bv0 1) (select (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|)) (not (= |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base|)) (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base| (select |#valid| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base|)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base| (select |#valid| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|)) |#valid|)) (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base| (select |#valid| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|))) (exists ((v_DerPreprocessor_1 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base| v_DerPreprocessor_1) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base|)))";
		final String expectedResultAsString = "(and (not (= (_ bv0 64) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base|)) (let ((.cse0 (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1))) (.cse1 (select |#valid| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|))) (or (and (= (_ bv0 1) (select .cse0 |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|)) (not (= |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base|)) (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base| (select |#valid| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base|)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base| .cse1) |#valid|)) (and (= |#valid| (store .cse0 |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base| .cse1)) (exists ((v_DerPreprocessor_1 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base| v_DerPreprocessor_1) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base| (_ bv1 1)) |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~#myStruct#1.base|)))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_goodB2G_~#myStruct~0#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_CWE690_NULL_Deref_From_Return__struct_calloc_67b_goodB2GSink_~data~1#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ede950b7_ebb819da_Treesizes_39_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~s~0#1.offset", "ULTIMATE.start_main_~s~0#1.base", "#StackHeapBarrier", "ULTIMATE.start_dll_update_at_#t~mem10#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_update_at_#t~mem10#1.base|) (forall ((v_ArrVal_1671 (Array (_ BitVec 64) (_ BitVec 64)))) (bvult (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_update_at_#t~mem10#1.base| v_ArrVal_1671) |ULTIMATE.start_main_~s~0#1.base|) (bvadd |ULTIMATE.start_main_~s~0#1.offset| (_ bv4 64))) |#StackHeapBarrier|)) (not (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |ULTIMATE.start_main_~s~0#1.base|)) (bvult (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)) |#StackHeapBarrier|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~s~0#1.base|) (_ bv4 64)))) (and (= .cse0 |ULTIMATE.start_dll_update_at_#t~mem10#1.base|) (not (= .cse0 |ULTIMATE.start_main_~s~0#1.base|)) (bvult .cse0 |#StackHeapBarrier|) (= |ULTIMATE.start_main_~s~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ee251055_d9cd4098_Treesizes_167_141() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#ldvarg11~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg11~0#1.base|))) (exists ((|ldv_init_zalloc_#t~malloc72.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ldv_init_zalloc_#t~malloc72.base|))) (not (= (_ bv0 64) |ldv_init_zalloc_#t~malloc72.base|)))) (exists ((|v_ldv_init_zalloc_#t~malloc72.base_34| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg16~0#1.base| (_ BitVec 64)) (|v_ldv_init_zalloc_#t~malloc72.base_36| (_ BitVec 64)) (|v_ldv_init_zalloc_#t~malloc72.base_37| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg5~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg12~0#1.base| (_ BitVec 64))) (and (not (= |v_ldv_init_zalloc_#t~malloc72.base_34| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |v_ldv_init_zalloc_#t~malloc72.base_37| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_34|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_36|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_36|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_34|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg16~0#1.base|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg16~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg5~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg12~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_34|)) (not (= |v_ldv_init_zalloc_#t~malloc72.base_36| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |v_ldv_init_zalloc_#t~malloc72.base_34| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (= (_ bv0 1) (bvadd (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_37|) (_ bv1 1))) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_34|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_34|)))) (exists ((|v_ldv_init_zalloc_#t~malloc72.base_41| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_41|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_41|))))) (exists ((|v_ldv_init_zalloc_#t~malloc72.base_40| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_40|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_40|))))))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg11~0#1.base|))) (exists ((|ldv_init_zalloc_#t~malloc72.base| (_ BitVec 64))) (and (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ldv_init_zalloc_#t~malloc72.base|))) (not (= (_ bv0 64) |ldv_init_zalloc_#t~malloc72.base|)))) (exists ((|v_ldv_init_zalloc_#t~malloc72.base_34| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg16~0#1.base| (_ BitVec 64)) (|v_ldv_init_zalloc_#t~malloc72.base_36| (_ BitVec 64)) (|v_ldv_init_zalloc_#t~malloc72.base_37| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg5~0#1.base| (_ BitVec 64)) (|ULTIMATE.start_main_~#ldvarg12~0#1.base| (_ BitVec 64))) (and (not (= |v_ldv_init_zalloc_#t~malloc72.base_34| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |v_ldv_init_zalloc_#t~malloc72.base_37| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_34|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_36|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_36|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_34|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg16~0#1.base|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg16~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg5~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |ULTIMATE.start_main_~#ldvarg11~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_main_~#ldvarg12~0#1.base|))) (not (= |ULTIMATE.start_main_~#ldvarg11~0#1.base| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_34|)) (not (= |v_ldv_init_zalloc_#t~malloc72.base_36| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |ULTIMATE.start_main_~#ldvarg16~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (not (= |v_ldv_init_zalloc_#t~malloc72.base_34| |ULTIMATE.start_main_~#ldvarg12~0#1.base|)) (= (_ bv0 1) (bvadd (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_37|) (_ bv1 1))) (not (= |ULTIMATE.start_main_~#ldvarg5~0#1.base| |v_ldv_init_zalloc_#t~malloc72.base_37|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |v_ldv_init_zalloc_#t~malloc72.base_34|))) (not (= (_ bv0 64) |v_ldv_init_zalloc_#t~malloc72.base_34|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ef6f25d8_22f4ff13_Treesizes_17_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#ad1~0#1.base", "ULTIMATE.start_main_~#ad1~0#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#ad1~0#1.offset|) (bvule (bvadd (_ bv4 64) (bvmul ((_ sign_extend 32) |ULTIMATE.start_main_~i~0#1|) (_ bv8 64))) (_ bv80 64)) (= (select |#length| |ULTIMATE.start_main_~#ad1~0#1.base|) (_ bv80 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#ad1~0#1.offset|) (bvslt |ULTIMATE.start_main_~i~0#1| (_ bv10 32)) (bvsge |ULTIMATE.start_main_~i~0#1| (_ bv0 32)) (= (select |#length| |ULTIMATE.start_main_~#ad1~0#1.base|) (_ bv80 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ef6f25d8_3f92e47c_Treesizes_26_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_~i~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#ad1~0#1.base", "ULTIMATE.start_main_~#ad1~0#1.offset"),
		};
		final String formulaAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#ad1~0#1.offset|) (exists ((|v_ULTIMATE.start_main_#t~mem7#1_21| (_ BitVec 32))) (and (not (bvslt |ULTIMATE.start_main_~i~0#1| |v_ULTIMATE.start_main_#t~mem7#1_21|)) (bvslt |v_ULTIMATE.start_main_#t~mem7#1_21| (_ bv10 32)) (bvslt (bvadd |ULTIMATE.start_main_~i~0#1| (_ bv4294967295 32)) |v_ULTIMATE.start_main_#t~mem7#1_21|) (bvsge |v_ULTIMATE.start_main_#t~mem7#1_21| (_ bv0 32)))) (= (select |#length| |ULTIMATE.start_main_~#ad1~0#1.base|) (_ bv80 64)))";
		final String expectedResultAsString = "(and (= (_ bv0 64) |ULTIMATE.start_main_~#ad1~0#1.offset|) (bvslt |ULTIMATE.start_main_~i~0#1| (_ bv10 32)) (bvsge |ULTIMATE.start_main_~i~0#1| (_ bv0 32)) (= (select |#length| |ULTIMATE.start_main_~#ad1~0#1.base|) (_ bv80 64)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_efb6664_3fd679ac_Treesizes_45_40() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cstrncmp_~s1#1.base", "ULTIMATE.start_cstrncmp_~s1#1.offset"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#0"),
		};
		final String formulaAsString = "(and (bvule (_ bv2 64) (select |#length| |ULTIMATE.start_cstrncmp_~s1#1.base|)) (not (= (_ bv0 32) ((_ sign_extend 24) ((_ extract 7 0) (select (select |#memory_int#0| |ULTIMATE.start_cstrncmp_~s1#1.base|) (_ bv0 64)))))) (= (_ bv1 64) |ULTIMATE.start_cstrncmp_~s1#1.offset|) (exists ((|v_ULTIMATE.start_main_~length1~0#1_14| (_ BitVec 32))) (and (bvule (bvadd (_ bv1 64) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_14| (_ bv4294967295 32)))) (select |#length| |ULTIMATE.start_cstrncmp_~s1#1.base|)) (= (_ bv0 32) (select (select |#memory_int#0| |ULTIMATE.start_cstrncmp_~s1#1.base|) ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_14| (_ bv4294967295 32))))) (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_14| (_ bv1 32))))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_int#0| |ULTIMATE.start_cstrncmp_~s1#1.base|))) (and (not (= (_ bv0 32) ((_ sign_extend 24) ((_ extract 7 0) (select .cse0 (_ bv0 64)))))) (= (_ bv1 64) |ULTIMATE.start_cstrncmp_~s1#1.offset|) (exists ((|v_ULTIMATE.start_main_~length1~0#1_14| (_ BitVec 32))) (let ((.cse1 ((_ sign_extend 32) (bvadd |v_ULTIMATE.start_main_~length1~0#1_14| (_ bv4294967295 32))))) (and (bvule (bvadd (_ bv1 64) .cse1) (select |#length| |ULTIMATE.start_cstrncmp_~s1#1.base|)) (= (_ bv0 32) (select .cse0 .cse1)) (not (bvslt |v_ULTIMATE.start_main_~length1~0#1_14| (_ bv1 32))))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f03b47b1_85a3d8b5_Treesizes_76_49() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (forall ((v_ArrVal_974 (Array (_ BitVec 64) (_ BitVec 64)))) (not (= (_ bv0 64) (select (select (store |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_974) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f03b47b1_97b7d285_Treesizes_64_49() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~head~0#1.base|) (_ bv4 64)))) (and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (not (= .cse0 |ULTIMATE.start_dll_create_~head~0#1.base|)) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (= (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f12e20f2_b515b0d8_Treesizes_17_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "~output_len~0"),
		};
		final String formulaAsString = "(and (exists ((~path1_len~0 (_ BitVec 32))) (and (not (bvult (_ bv1 64) ((_ sign_extend 32) ~path1_len~0))) (bvugt ((_ sign_extend 32) ~path1_len~0) ~output_len~0))) (exists ((~path2_len~0 (_ BitVec 32))) (bvugt ((_ sign_extend 32) ~path2_len~0) ~output_len~0)))";
		final String expectedResultAsString = "(= (_ bv0 64) ~output_len~0)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f2243a81_6ddcdfbe_Treesizes_14_11() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "~i_4~0", "~break_6~0", "~name_1~0", "~name_2~0"),
		};
		final String formulaAsString = "(and (not (= ~name_1~0 ~name_2~0)) (= (_ bv0 64) (bvmul (_ bv4 64) ((_ sign_extend 32) ~i_4~0))) (= (_ bv0 32) ~break_6~0))";
		final String expectedResultAsString = "(and (not (= ~name_1~0 ~name_2~0)) (= (_ bv0 32) ~i_4~0) (= (_ bv0 32) ~break_6~0))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f4293a8c_f874abd0_Treesizes_14_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cbzero_~length#1"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_13| (_ BitVec 32))) (and (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~n~0#1_13|) |ULTIMATE.start_cbzero_~length#1|) (not (bvsgt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (not (bvslt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32)))))";
		final String expectedResultAsString = "(= (_ bv1 64) |ULTIMATE.start_cbzero_~length#1|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f45c63a7_56228aee_Treesizes_25_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_getRandomString_~stringSize~0#1"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_getRandomString_~randomString~1#1.base", "ULTIMATE.start_getRandomString_~randomString~1#1.offset"),
		};
		final String formulaAsString = "(and (not (bvslt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv0 32))) (= (_ bv0 64) |ULTIMATE.start_getRandomString_~randomString~1#1.offset|) (exists ((safe_calloc_~num (_ BitVec 32))) (= ((_ zero_extend 32) safe_calloc_~num) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|))) (exists ((safe_calloc_~num (_ BitVec 32)) (|v_safe_calloc_#t~malloc4.base_BEFORE_CALL_3| (_ BitVec 64)) (|v_safe_calloc_#in~size_BEFORE_CALL_2| (_ BitVec 32))) (= (select |#length| |v_safe_calloc_#t~malloc4.base_BEFORE_CALL_3|) (bvmul ((_ zero_extend 32) |v_safe_calloc_#in~size_BEFORE_CALL_2|) ((_ zero_extend 32) safe_calloc_~num)))))";
		final String expectedResultAsString = "(and (not (bvslt |ULTIMATE.start_getRandomString_~stringSize~0#1| (_ bv0 32))) (= (_ bv0 64) |ULTIMATE.start_getRandomString_~randomString~1#1.offset|) (exists ((safe_calloc_~num (_ BitVec 32))) (= ((_ zero_extend 32) safe_calloc_~num) (select |#length| |ULTIMATE.start_getRandomString_~randomString~1#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f6769872_bed2cb96_Treesizes_324_292() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "f_#t~malloc2.base", "f_#t~malloc6.base", "f_~k~0.base", "f_#t~malloc4.base", "f_#t~malloc3.base", "f_#t~malloc5.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc2.base|)) (or (and (not (= |f_#t~malloc2.base| |f_#t~malloc5.base|)) (= |#valid| (store (store (store (store (store |old(#valid)| |f_#t~malloc2.base| (select |#valid| |f_#t~malloc2.base|)) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base| (select |#valid| |f_#t~malloc5.base|)) |f_#t~malloc6.base| (select |#valid| |f_#t~malloc6.base|))) (not (= |f_#t~malloc4.base| |f_#t~malloc2.base|)) (not (= |f_#t~malloc2.base| |f_#t~malloc6.base|)) (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc3.base|)) (= (_ bv0 1) (select (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base|)) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc6.base|)) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base|))) (and (= |f_#t~malloc4.base| |f_#t~malloc2.base|) (exists ((v_ArrVal_545 (_ BitVec 1))) (and (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc3.base|)) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base|)))) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc6.base|)) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base|)) (= |#valid| (store (store (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base| (select |#valid| |f_#t~malloc5.base|)) |f_#t~malloc6.base| (select |#valid| |f_#t~malloc6.base|)))) (and (= |f_#t~malloc2.base| |f_#t~malloc6.base|) (or (and (exists ((v_ArrVal_545 (_ BitVec 1))) (and (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc3.base|)) (= (_ bv0 1) (select (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base|)) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base|)) (= (_ bv0 1) (select (store (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc6.base|)))) (not (= |f_#t~malloc5.base| |f_#t~malloc6.base|)) (= |#valid| (store (store (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base| (select |#valid| |f_#t~malloc5.base|)) |f_#t~malloc6.base| (select |#valid| |f_#t~malloc6.base|)))) (and (exists ((v_ArrVal_545 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base|)) (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc3.base|)) (= (_ bv0 1) (select (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base|)))) (= |f_#t~malloc5.base| |f_#t~malloc6.base|) (= |#valid| (store (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc6.base| (select |#valid| |f_#t~malloc6.base|)))))) (and (exists ((v_ArrVal_545 (_ BitVec 1))) (and (= (_ bv0 1) (select (store (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base|)) (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc3.base|)) (= (_ bv0 1) (select (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base|)))) (= |f_#t~malloc2.base| |f_#t~malloc5.base|) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc6.base|)) (= |#valid| (store (store (store (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base| (select |#valid| |f_#t~malloc5.base|)) |f_#t~malloc6.base| (select |#valid| |f_#t~malloc6.base|))))) (= |f_#t~malloc5.base| f_~k~0.base))";
		final String expectedResultAsString = "(and (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc3.base|)) (= (_ bv0 1) (select |old(#valid)| |f_#t~malloc2.base|)) (= |f_#t~malloc5.base| f_~k~0.base) (let ((.cse12 (store |old(#valid)| |f_#t~malloc3.base| (_ bv1 1)))) (let ((.cse5 (select |#valid| |f_#t~malloc5.base|)) (.cse6 (select |#valid| |f_#t~malloc6.base|)) (.cse11 (store .cse12 |f_#t~malloc4.base| (_ bv1 1)))) (let ((.cse0 (= |f_#t~malloc2.base| |f_#t~malloc5.base|)) (.cse7 (= |f_#t~malloc4.base| |f_#t~malloc2.base|)) (.cse2 (= (_ bv0 1) (select .cse11 |f_#t~malloc6.base|))) (.cse9 (= (_ bv0 1) (select .cse11 |f_#t~malloc5.base|))) (.cse4 (= |#valid| (store (store .cse11 |f_#t~malloc5.base| .cse5) |f_#t~malloc6.base| .cse6))) (.cse3 (exists ((v_ArrVal_545 (_ BitVec 1))) (= (_ bv0 1) (select (store (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base|)))) (.cse8 (= |f_#t~malloc2.base| |f_#t~malloc6.base|)) (.cse1 (= (_ bv0 1) (select .cse12 |f_#t~malloc4.base|)))) (or (and .cse0 .cse1 .cse2 .cse3 .cse4) (and (not .cse0) (= |#valid| (store (store (store (store (store |old(#valid)| |f_#t~malloc2.base| (select |#valid| |f_#t~malloc2.base|)) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc5.base| .cse5) |f_#t~malloc6.base| .cse6)) (not .cse7) (not .cse8) .cse1 .cse2 .cse9) (and .cse7 .cse2 .cse9 (exists ((v_ArrVal_545 (_ BitVec 1))) (= (_ bv0 1) (select (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base|))) .cse4) (and (let ((.cse10 (= |f_#t~malloc5.base| |f_#t~malloc6.base|))) (or (and (not .cse10) .cse9 (exists ((v_ArrVal_545 (_ BitVec 1))) (= (_ bv0 1) (select (store (store (store |old(#valid)| |f_#t~malloc2.base| v_ArrVal_545) |f_#t~malloc3.base| (_ bv1 1)) |f_#t~malloc4.base| (_ bv1 1)) |f_#t~malloc6.base|))) .cse4) (and .cse10 .cse3 (= |#valid| (store .cse11 |f_#t~malloc6.base| .cse6))))) .cse8 .cse1))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f874abd0_9ebc177_Treesizes_18_14() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_cbzero_~length#1"),
		};
		final String formulaAsString = "(and (= (_ bv1 64) |ULTIMATE.start_cbzero_~length#1|) (exists ((|v_ULTIMATE.start_main_~n~0#1_13| (_ BitVec 32))) (and (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~n~0#1_13|) |ULTIMATE.start_cbzero_~length#1|) (not (bvsgt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (not (bvslt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~n~0#1_13| (_ BitVec 32))) (and (= ((_ sign_extend 32) |v_ULTIMATE.start_main_~n~0#1_13|) |ULTIMATE.start_cbzero_~length#1|) (not (bvsgt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32))) (not (bvslt |v_ULTIMATE.start_main_~n~0#1_13| (_ bv1 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_f9e30133_584783d9_Treesizes_179_114() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "buildThread1of1ForFork0_~#list~0#1.base", "buildThread1of1ForFork0_append_~plist#1.base", "buildThread1of1ForFork0_~#list~0#1.offset", "buildThread1of1ForFork0_append_~elem~0#1.base", "buildThread1of1ForFork0_append_~plist#1.offset"),
		};
		final String formulaAsString = "(and (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| (_ BitVec 64))) (or (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64)) (v_ArrVal_72 (_ BitVec 1))) (or (not (= (select (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (_ bv0 1))) (forall ((v_ArrVal_75 (_ BitVec 1)) (v_arrayElimCell_10 (_ BitVec 64))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) v_arrayElimCell_10))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) |buildThread1of1ForFork0_append_~elem~0#1.base|))))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|))) (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|))) (or (= |buildThread1of1ForFork0_~#list~0#1.base| |buildThread1of1ForFork0_append_~plist#1.base|) (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| (_ BitVec 64)) (|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64)) (v_ArrVal_75 (_ BitVec 1)) (v_arrayElimCell_10 (_ BitVec 64)) (v_ArrVal_72 (_ BitVec 1))) (or (not (= (select (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (_ bv0 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) v_arrayElimCell_10))) (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|)))) (or (not (= |buildThread1of1ForFork0_~#list~0#1.base| |buildThread1of1ForFork0_append_~plist#1.base|)) (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| (_ BitVec 64)) (|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64)) (v_ArrVal_75 (_ BitVec 1)) (v_ArrVal_72 (_ BitVec 1))) (or (not (= (select (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (_ bv0 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) |buildThread1of1ForFork0_append_~elem~0#1.base|))) (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|))) (not (= |buildThread1of1ForFork0_~#list~0#1.offset| |buildThread1of1ForFork0_append_~plist#1.offset|))) (or (= |buildThread1of1ForFork0_~#list~0#1.offset| |buildThread1of1ForFork0_append_~plist#1.offset|) (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| (_ BitVec 64)) (|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64)) (v_ArrVal_75 (_ BitVec 1)) (v_arrayElimCell_10 (_ BitVec 64)) (v_ArrVal_72 (_ BitVec 1))) (or (not (= (select (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (_ bv0 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8| v_ArrVal_72) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) v_arrayElimCell_10))) (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_8|)))))";
		final String expectedResultAsString = "(let ((.cse1 (= |buildThread1of1ForFork0_~#list~0#1.offset| |buildThread1of1ForFork0_append_~plist#1.offset|)) (.cse3 (= |buildThread1of1ForFork0_~#list~0#1.base| |buildThread1of1ForFork0_append_~plist#1.base|)) (.cse2 (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64)) (v_ArrVal_75 (_ BitVec 1)) (v_arrayElimCell_10 (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) v_arrayElimCell_10))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|))))) (and (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64))) (or (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|))) (forall ((v_ArrVal_75 (_ BitVec 1)) (v_arrayElimCell_10 (_ BitVec 64))) (let ((.cse0 (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select .cse0 |buildThread1of1ForFork0_append_~elem~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select .cse0 v_arrayElimCell_10)))))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|))) (or .cse1 .cse2) (or (not .cse3) (not .cse1) (forall ((|v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| (_ BitVec 64)) (v_ArrVal_75 (_ BitVec 1))) (or (= (_ bv0 1) (bvadd (_ bv1 1) (select (store |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7| v_ArrVal_75) |buildThread1of1ForFork0_append_~elem~0#1.base|))) (not (= (_ bv0 1) (select |#valid| |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|))) (= (_ bv0 64) |v_buildThread1of1ForFork0_safe_malloc_#res#1.base_7|)))) (or .cse3 .cse2)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_fe0c4a8a_92301a04_Treesizes_139_34() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(or (exists ((|v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)) (exists ((|v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ BitVec 64)) (v_DerPreprocessor_7 (_ BitVec 1)) (|v_ULTIMATE.start_goodB2G_~#data~1#1.base_11| (_ BitVec 64)) (v_DerPreprocessor_6 (_ BitVec 1))) (and (= |#valid| (store (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11| (_ bv0 1))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|))) (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11|)) (= (_ bv0 1) (bvadd v_DerPreprocessor_6 (select (store (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11| v_DerPreprocessor_6) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| v_DerPreprocessor_7) |v_ULTIMATE.start_goodB2G_~#data~1#1.base_11|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|)))))) (exists ((|v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)) (exists ((v_prenex_2 (_ BitVec 64)) (v_prenex_1 (_ BitVec 64))) (and (= (_ bv0 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_1 (_ bv0 1)) v_prenex_2 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_2)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| v_prenex_1)) (= |#valid| (store (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_1 (_ bv0 1)) v_prenex_2 (_ bv0 1)) |v_ULTIMATE.start_goodB2G_~data_1~1#1.base_9| (_ bv0 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| v_prenex_2 (_ bv1 1)) v_prenex_1 (_ bv0 1)) v_prenex_2))))))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ BitVec 64)) (|v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ BitVec 64))) (and (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv0 1))) (= (_ bv0 1) (bvadd (_ bv1 1) (select (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11| (_ bv1 1)) |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7| (_ bv0 1)) |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_#t~malloc49#1.base_7|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_goodG2B_~#data~0#1.base_11|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_fefd43d3_d37d5c88_Treesizes_36_19() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Sort, "#length"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset", "ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base"),
		};
		final String formulaAsString = "(and (not (bvult (_ bv1 64) (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|) (_ bv18446744073709551615 64)))) (bvult (_ bv0 64) (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|) (_ bv18446744073709551615 64))) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64)) (exists ((|v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_55| (_ BitVec 64))) (and (not (bvult (_ bv1 64) (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_55|) (_ bv18446744073709551615 64)))) (bvult (_ bv0 64) (bvadd (select |#length| |v_ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base_BEFORE_CALL_55|) (_ bv18446744073709551615 64))))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (select |#length| |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.base|) (_ bv18446744073709551615 64)))) (and (not (bvult (_ bv1 64) .cse0)) (bvult (_ bv0 64) .cse0) (= |ULTIMATE.start_call_cmp_antisymmetry_~buffer_b~0#1.offset| (_ bv0 64))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ffc6efe7_e3fc26ff_Treesizes_126_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (forall ((v_ArrVal_1406 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1407 (Array (_ BitVec 64) (_ BitVec 64)))) (= (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1407) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64))))) (forall ((v_ArrVal_1406 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1407 (Array (_ BitVec 64) (_ BitVec 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (select (select (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1406) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1407) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64)))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_ffc6efe7_eeda5c4b_Treesizes_93_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_dll_create_~new_head~0#1.offset", "ULTIMATE.start_dll_create_~new_head~0#1.base", "ULTIMATE.start_dll_create_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (or (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|)))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (forall ((v_ArrVal_1678 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1681 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_1679 (_ BitVec 64))) (= (select (select (store (store (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base| (store (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base|) |ULTIMATE.start_dll_create_~new_head~0#1.offset| v_ArrVal_1679)) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) v_ArrVal_1681) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))) (select (select (store |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~head~0#1.base| v_ArrVal_1678) |ULTIMATE.start_dll_create_~new_head~0#1.base|) (bvadd |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv4 64))))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| (_ bv0 64))) (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_dll_create_~new_head~0#1.base|) (_ bv4 64)) |ULTIMATE.start_dll_create_~head~0#1.base|) (= |ULTIMATE.start_dll_create_~new_head~0#1.offset| (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_dll_create_~head~0#1.base|)) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~new_head~0#1.base|))) (= (_ bv0 1) (bvadd (_ bv1 1) (select |#valid| |ULTIMATE.start_dll_create_~head~0#1.base|))) (not (= |ULTIMATE.start_dll_create_~new_head~0#1.base| |ULTIMATE.start_dll_create_~head~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}




	@Test
	public void SimplificationOpportunity_Memcleanup_1495185e_7ed247c_Treesizes_39_19() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "max_#in~n.offset", "max_#in~n.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.offset", "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#3.offset| |max_#in~n.base|) (bvadd (_ bv4 64) |max_#in~n.offset|)) (_ bv0 64)) (exists ((|v_max_#in~n.base_BEFORE_CALL_18| (_ BitVec 64)) (|v_max_#in~n.offset_BEFORE_CALL_18| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |v_max_#in~n.base_BEFORE_CALL_18|) (bvadd (_ bv4 64) |v_max_#in~n.offset_BEFORE_CALL_18|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |v_max_#in~n.base_BEFORE_CALL_18|) (bvadd (_ bv4 64) |v_max_#in~n.offset_BEFORE_CALL_18|))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |max_#in~n.base|) (bvadd (_ bv4 64) |max_#in~n.offset|))))";
		final String expectedResultAsString = "(let ((.cse0 (bvadd (_ bv4 64) |max_#in~n.offset|))) (and (= (select (select |#memory_$Pointer$#3.offset| |max_#in~n.base|) .cse0) (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |max_#in~n.base|) .cse0))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_14aa5b41_34ed377b_Treesizes_103_103() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(forall ((v_ArrVal_5595 (_ BitVec 8))) (bvslt (concat (concat (concat ((_ extract 31 24) (bvadd (concat (concat (concat (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv1 32))) ((_ extract 23 16) (bvadd (concat (concat (concat (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv1 32)))) ((_ extract 15 8) (bvadd (concat (concat (concat (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv1 32)))) v_ArrVal_5595) (_ bv1000 32)))";
		final String expectedResultAsString = "(forall ((v_ArrVal_5244 (_ BitVec 8))) (bvslt (concat (let ((.cse0 (bvadd (let ((.cse1 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (concat (concat (concat (select .cse1 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select .cse1 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select .cse1 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select .cse1 |ULTIMATE.start_main_~#i~0#1.offset|))) (_ bv1 32)))) (concat (concat ((_ extract 31 24) .cse0) ((_ extract 23 16) .cse0)) ((_ extract 15 8) .cse0))) v_ArrVal_5244) (_ bv1000 32)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_1cb0f6a3_21276061_Treesizes_37_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#l~0#1.offset", "ULTIMATE.start_main_~new~0#1.offset", "ULTIMATE.start_main_~new~0#1.base", "ULTIMATE.start_main_~#l~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (or (= |ULTIMATE.start_main_~#l~0#1.base| |ULTIMATE.start_main_~new~0#1.base|) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64)))) (exists ((|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|))) (= (_ bv0 64) |ULTIMATE.start_main_~#l~0#1.offset|) (or (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64))) (= |ULTIMATE.start_main_~#l~0#1.base| |ULTIMATE.start_main_~new~0#1.base|)) (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.offset|))";
		final String expectedResultAsString = "(and (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64))) (exists ((|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~new~0#1.base|) (_ bv0 64))) (= (_ bv0 64) |ULTIMATE.start_main_~#l~0#1.offset|) (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_1d862816_9425666e_Treesizes_29_29() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~x~0#1.base", "ULTIMATE.start_main_~x~0#1.offset", "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
		};
		final String formulaAsString = "(and (or (= |ULTIMATE.start_main_~x~0#1.base| |ULTIMATE.start_main_~head~0#1.base|) (forall ((|v_ULTIMATE.start_main_#t~ret4#1.base_14| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret4#1.base_14|))))) (not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~head~0#1.base|))) (or (= |ULTIMATE.start_main_~x~0#1.offset| |ULTIMATE.start_main_~head~0#1.offset|) (forall ((|v_ULTIMATE.start_main_#t~ret4#1.base_14| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret4#1.base_14|))))))";
		final String expectedResultAsString = "(let ((.cse0 (forall ((|v_ULTIMATE.start_main_#t~ret4#1.base_11| (_ BitVec 64))) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret4#1.base_11|)))))) (and (or (= |ULTIMATE.start_main_~x~0#1.base| |ULTIMATE.start_main_~head~0#1.base|) .cse0) (or (= |ULTIMATE.start_main_~x~0#1.offset| |ULTIMATE.start_main_~head~0#1.offset|) .cse0) (not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~head~0#1.base|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_216b48ba_978b2d32_Treesizes_17_17() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~head~0#1.base_31| (_ BitVec 64))) (and (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~head~0#1.base_31| (_ bv0 1))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~head~0#1.base_31|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~head~0#1.base_31|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~head~0#1.base_29| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_main_~head~0#1.base_29|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~head~0#1.base_29|)) (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~head~0#1.base_29| (_ bv0 1)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_30fe49d_96ccbcee_Treesizes_40_40() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#2"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (and (= (select (select |#memory_int#2| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 15 8) (_ bv0 32)) (select (select |#memory_int#2| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|))) (= ((_ extract 31 24) (_ bv0 32)) (select (select |#memory_int#2| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|))) (= (select (select |#memory_int#2| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|) ((_ extract 7 0) (_ bv0 32)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (let ((.cse0 (select |#memory_int#2| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|))) (and (= (select .cse0 |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|) ((_ extract 7 0) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select .cse0 (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (= (select .cse0 (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 15 8) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 23 16) (_ bv0 32))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_40a264f4_38b005b5_Treesizes_53_53() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (and (bvslt (concat (concat (concat (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) (_ bv1000 32)) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 15 8) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 31 24) (_ bv0 32)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (let ((.cse1 (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|))) (let ((.cse0 (select .cse1 (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (.cse2 (select .cse1 (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)))) (and (= .cse0 ((_ extract 31 24) (_ bv0 32))) (bvslt (concat (concat (concat .cse0 (select .cse1 (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) .cse2) (select .cse1 |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) (_ bv1000 32)) (= .cse2 ((_ extract 15 8) (_ bv0 32)))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_40a35dbb_1779e340_Treesizes_18_8() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_1| (_ BitVec 64))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_1|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_1|)))))";
		final String expectedResultAsString = "(not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_4488c485_2c85a4d7_Treesizes_51_51() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (and (bvslt (concat (concat (concat (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) (_ bv10 32)) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|) ((_ extract 7 0) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 31 24) (_ bv0 32)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (let ((.cse2 (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|))) (let ((.cse0 (select .cse2 (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (.cse1 (select .cse2 |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (and (= .cse0 ((_ extract 31 24) (_ bv0 32))) (= .cse1 ((_ extract 7 0) (_ bv0 32))) (bvslt (concat (concat (concat .cse0 (select .cse2 (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (select .cse2 (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) .cse1) (_ bv10 32))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_46973179_7af763d6_Treesizes_4_3() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "alt_malloc_~sz"),
		};
		final String formulaAsString = "(= ((_ zero_extend 32) alt_malloc_~sz) (_ bv52 64))";
		final String expectedResultAsString = "(= alt_malloc_~sz (_ bv52 32))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_4e98e65e_d356b98_Treesizes_105_52() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (bvslt (concat (concat (concat (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv1000 32)) (= ((_ extract 31 24) (_ bv0 32)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (and (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 31 24) (_ bv0 32))) (bvslt (concat (concat (concat (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) (_ bv1000 32)) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 15 8) (_ bv0 32))))))";
		final String expectedResultAsString = "(let ((.cse2 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (let ((.cse0 (select .cse2 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (.cse1 (select .cse2 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)))) (and (= .cse0 ((_ extract 15 8) (_ bv0 32))) (bvslt (concat (concat (concat .cse1 (select .cse2 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) .cse0) (select .cse2 |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv1000 32)) (= ((_ extract 31 24) (_ bv0 32)) .cse1))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_4ff639e9_211fd1ce_Treesizes_33_33() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~null~0#1.base_18| (_ BitVec 64)) (|v_ULTIMATE.start_main_~list~0#1.base_13| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_main_~list~0#1.base_13| |v_ULTIMATE.start_main_~null~0#1.base_18|)) (not (= |v_ULTIMATE.start_main_~list~0#1.base_13| (_ bv0 64))) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~list~0#1.base_13| (_ bv0 1)) |v_ULTIMATE.start_main_~null~0#1.base_18| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~null~0#1.base_18|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~null~0#1.base_18|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~list~0#1.base_13|))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~null~0#1.base_17| (_ BitVec 64)) (|v_ULTIMATE.start_main_~list~0#1.base_13| (_ BitVec 64))) (and (= (store (store |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~list~0#1.base_13| (_ bv0 1)) |v_ULTIMATE.start_main_~null~0#1.base_17| (_ bv0 1)) |#valid|) (not (= |v_ULTIMATE.start_main_~list~0#1.base_13| (_ bv0 64))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~null~0#1.base_17|)) (not (= |v_ULTIMATE.start_main_~list~0#1.base_13| |v_ULTIMATE.start_main_~null~0#1.base_17|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~null~0#1.base_17|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~list~0#1.base_13|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_500238e7_65e1c0dd_Treesizes_101_50() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (= ((_ extract 31 24) (_ bv0 32)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (and (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 31 24) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|) ((_ extract 7 0) (_ bv0 32))) (bvslt (concat (concat (concat (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) (_ bv10 32)))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|) ((_ extract 7 0) (_ bv0 32))) (bvslt (concat (concat (concat (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv10 32)))";
		final String expectedResultAsString = "(let ((.cse2 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (let ((.cse0 (select .cse2 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (.cse1 (select .cse2 |ULTIMATE.start_main_~#i~0#1.offset|))) (and (= ((_ extract 31 24) (_ bv0 32)) .cse0) (= .cse1 ((_ extract 7 0) (_ bv0 32))) (bvslt (concat (concat (concat .cse0 (select .cse2 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select .cse2 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) .cse1) (_ bv10 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_5a691b54_2361dce9_Treesizes_59_37() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~new~0#1.offset", "#StackHeapBarrier", "ULTIMATE.start_main_~new~0#1.base", "ULTIMATE.start_main_~toRemove~0#1.offset", "ULTIMATE.start_main_~#l~0#1.base", "ULTIMATE.start_main_~toRemove~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base", "#memory_$Pointer$#0.offset"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~toRemove~0#1.base|) |ULTIMATE.start_main_~toRemove~0#1.offset|) (_ bv0 64)) (not (= |ULTIMATE.start_main_~#l~0#1.base| |ULTIMATE.start_main_~new~0#1.base|)) (forall ((v_ArrVal_186 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~#l~0#1.base| v_ArrVal_186) |ULTIMATE.start_main_~new~0#1.base|) |ULTIMATE.start_main_~new~0#1.offset|))) (forall ((v_ArrVal_185 (Array (_ BitVec 64) (_ BitVec 64)))) (= (_ bv0 64) (select (select (store |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~#l~0#1.base| v_ArrVal_185) |ULTIMATE.start_main_~new~0#1.base|) |ULTIMATE.start_main_~new~0#1.offset|))) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~new~0#1.base|) |ULTIMATE.start_main_~new~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~new~0#1.base|) |ULTIMATE.start_main_~new~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~toRemove~0#1.base|) |ULTIMATE.start_main_~toRemove~0#1.offset|)) (not (bvult |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|)))";
		final String expectedResultAsString = "(and (= (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~toRemove~0#1.base|) |ULTIMATE.start_main_~toRemove~0#1.offset|) (_ bv0 64)) (not (= |ULTIMATE.start_main_~#l~0#1.base| |ULTIMATE.start_main_~new~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~new~0#1.base|) |ULTIMATE.start_main_~new~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.offset| |ULTIMATE.start_main_~new~0#1.base|) |ULTIMATE.start_main_~new~0#1.offset|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~toRemove~0#1.base|) |ULTIMATE.start_main_~toRemove~0#1.offset|)) (not (bvult |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_6836c928_1b3a88d2_Treesizes_65_65() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(exists ((v_arrayElimCell_26 (_ BitVec 8))) (and (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 31 24) (bvadd (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_26) (_ bv1 32)))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (bvadd (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_26) (_ bv1 32)))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (bvadd (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_26) (_ bv1 32))))))";
		final String expectedResultAsString = "(exists ((v_arrayElimCell_18 (_ BitVec 8))) (let ((.cse1 (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_18))) (.cse0 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (and (= (select .cse0 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) .cse1)) (= ((_ extract 31 24) .cse1) (select .cse0 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (= ((_ extract 15 8) .cse1) (select .cse0 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_70938745_39a2780d_Treesizes_24_24() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_6| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_6|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_6|) (_ bv8 64))) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_6|) (_ bv8 64))))) (= |#valid| |old(#valid)|))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) (= (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|) (_ bv8 64)) (_ bv0 64)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|) (_ bv8 64))))) (= |#valid| |old(#valid)|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_7868c4a8_6dfd82ed_Treesizes_13_6() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "freeList_#in~n.base"),
		};
		final String formulaAsString = "(forall ((v_antiDerIndex_entry0_1 (_ BitVec 64))) (= (_ bv0 1) (bvadd (select (store |old(#valid)| |freeList_#in~n.base| (_ bv0 1)) v_antiDerIndex_entry0_1) (select |#valid| v_antiDerIndex_entry0_1))))";
		final String expectedResultAsString = "(= (store |old(#valid)| |freeList_#in~n.base| (_ bv0 1)) |#valid|)";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_7faff0ab_1b1b329c_Treesizes_16_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (= (_ bv0 32) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|))) (= (_ bv0 32) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)))";
		final String expectedResultAsString = "(= (_ bv0 32) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_82478dd6_20c7d7c2_Treesizes_63_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (and (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 31 24) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 23 16) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 15 8) (_ bv0 32))))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (and (= (select .cse0 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select .cse0 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_82478dd6_4e98e65e_Treesizes_52_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (bvslt (concat (concat (concat (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|)) (_ bv1000 32)) (= ((_ extract 31 24) (_ bv0 32)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (and (= (select .cse0 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select .cse0 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_82478dd6_96ef1c27_Treesizes_67_31() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (= ((_ extract 15 8) (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) ((_ extract 7 0) (_ bv0 32))))) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) ((_ extract 7 0) (_ bv0 32)))))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 31 24) (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) ((_ extract 7 0) (_ bv0 32)))))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (and (= (select .cse0 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select .cse0 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_852b1867_5d3e5383_Treesizes_41_41() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~item~0#1.base", "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base", "ULTIMATE.start_main_~item~0#1.offset"),
		};
		final String formulaAsString = "(and (or (not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~item~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~item~0#1.base|)) (or (forall ((|v_ULTIMATE.start_main_#t~ret4#1.base_15| (_ BitVec 64))) (or (= (_ bv0 64) |v_ULTIMATE.start_main_#t~ret4#1.base_15|) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret4#1.base_15|))))) (= |ULTIMATE.start_main_~head~0#1.base| |ULTIMATE.start_main_~item~0#1.base|)) (or (= |ULTIMATE.start_main_~item~0#1.offset| |ULTIMATE.start_main_~head~0#1.offset|) (forall ((|v_ULTIMATE.start_main_#t~ret4#1.base_15| (_ BitVec 64))) (or (= (_ bv0 64) |v_ULTIMATE.start_main_#t~ret4#1.base_15|) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret4#1.base_15|)))))))";
		final String expectedResultAsString = "(let ((.cse0 (forall ((|v_ULTIMATE.start_main_#t~ret4#1.base_12| (_ BitVec 64))) (or (= (_ bv0 64) |v_ULTIMATE.start_main_#t~ret4#1.base_12|) (not (= (_ bv0 1) (select |#valid| |v_ULTIMATE.start_main_#t~ret4#1.base_12|))))))) (and (or (not (= (_ bv0 1) (select |#valid| |ULTIMATE.start_main_~item~0#1.base|))) (= (_ bv0 64) |ULTIMATE.start_main_~item~0#1.base|)) (or (= |ULTIMATE.start_main_~item~0#1.offset| |ULTIMATE.start_main_~head~0#1.offset|) .cse0) (or (= |ULTIMATE.start_main_~head~0#1.base| |ULTIMATE.start_main_~item~0#1.base|) .cse0)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_86913eae_a16232fc_Treesizes_126_97() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#s~0#1.base| (select |#valid| |ULTIMATE.start_main_~#s~0#1.base|)) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)) (select |#valid| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)))) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|) (select |#valid| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) |#valid|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)))) (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_7| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_7| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_7|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_7|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_7|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_7|)) (_ bv0 64)))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_7|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_7|))))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#s~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))))";
		final String expectedResultAsString = "(let ((.cse1 (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|))) (let ((.cse0 (select (select |#memory_$Pointer$#2.base| .cse1) (_ bv0 64)))) (and (= (store (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#s~0#1.base| (select |#valid| |ULTIMATE.start_main_~#s~0#1.base|)) .cse0 (select |#valid| .cse0)) .cse1 (select |#valid| .cse1)) |#valid|) (not (= (_ bv0 64) .cse0)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| .cse0)) (not (= (_ bv0 64) .cse1)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#s~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| .cse1)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_8d410c4c_1eaa39fd_Treesizes_26_26() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "old(#valid)", "#valid"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= |#valid| |old(#valid)|) (exists ((|v_ULTIMATE.start_main_~bucket~0#1.offset_BEFORE_CALL_6| (_ BitVec 64)) (|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_12| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_12| (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_12|) |v_ULTIMATE.start_main_~bucket~0#1.offset_BEFORE_CALL_6|))) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_12|) |v_ULTIMATE.start_main_~bucket~0#1.offset_BEFORE_CALL_6|))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_12|)))))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_main_~bucket~0#1.offset_BEFORE_CALL_5| (_ BitVec 64)) (|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_10| (_ BitVec 64))) (let ((.cse0 (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_10|) |v_ULTIMATE.start_main_~bucket~0#1.offset_BEFORE_CALL_5|))) (and (not (= .cse0 |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_10|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_10|)) (not (= (_ bv0 64) .cse0))))) (= |#valid| |old(#valid)|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_92c9fe11_a01a097d_Treesizes_28_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~item~0#1.base", "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= |ULTIMATE.start_main_~head~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (not (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.base|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|))) (= |ULTIMATE.start_main_~item~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)))";
		final String expectedResultAsString = "(and (not (= |ULTIMATE.start_main_~head~0#1.base| |ULTIMATE.start_main_~item~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_main_~item~0#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_main_~head~0#1.base|)) (= |ULTIMATE.start_main_~item~0#1.base| (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~head~0#1.base|) |ULTIMATE.start_main_~head~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_9d81b965_204ed2ee_Treesizes_8_8() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#3"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (= (_ bv0 32) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (= (_ bv0 32) (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_9f1e7238_d36f3814_Treesizes_32_32() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
		};
		final String formulaAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2| (_ BitVec 64))) (and (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 23 16) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 15 8) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_2|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_2|)) ((_ extract 31 24) (_ bv0 32)))))";
		final String expectedResultAsString = "(exists ((|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1| (_ BitVec 64))) (let ((.cse0 (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_1|))) (and (= (select .cse0 (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 31 24) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 23 16) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_1|)) ((_ extract 15 8) (_ bv0 32))))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_a913c9eb_1b6f71d5_Treesizes_79_39() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv8Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#i~0#1.base", "ULTIMATE.start_main_~#i~0#1.offset"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_3| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_3| (_ BitVec 64))) (and (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_3|) (bvadd (_ bv3 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_3|)) ((_ extract 31 24) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_3|) (bvadd (_ bv2 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_3|)) ((_ extract 23 16) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_3|) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_3|) ((_ extract 7 0) (_ bv0 32))) (= (select (select |#memory_int#3| |v_ULTIMATE.start_main_~#i~0#1.base_BEFORE_CALL_3|) (bvadd (_ bv1 64) |v_ULTIMATE.start_main_~#i~0#1.offset_BEFORE_CALL_3|)) ((_ extract 15 8) (_ bv0 32))))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (= (select (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|) |ULTIMATE.start_main_~#i~0#1.offset|) ((_ extract 7 0) (_ bv0 32))))";
		final String expectedResultAsString = "(let ((.cse0 (select |#memory_int#3| |ULTIMATE.start_main_~#i~0#1.base|))) (and (= (select .cse0 (bvadd (_ bv1 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 15 8) (_ bv0 32))) (= (select .cse0 (bvadd (_ bv2 64) |ULTIMATE.start_main_~#i~0#1.offset|)) ((_ extract 23 16) (_ bv0 32))) (= ((_ extract 31 24) (_ bv0 32)) (select .cse0 (bvadd (_ bv3 64) |ULTIMATE.start_main_~#i~0#1.offset|))) (= (select .cse0 |ULTIMATE.start_main_~#i~0#1.offset|) ((_ extract 7 0) (_ bv0 32)))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_ad08e96c_c560a1ca_Treesizes_19_15() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~item~0#1.base", "ULTIMATE.start_main_~head~0#1.offset", "ULTIMATE.start_main_#t~ret4#1.base", "ULTIMATE.start_main_~item~0#1.offset", "ULTIMATE.start_main_~head~0#1.base"),
		};
		final String formulaAsString = "(and (= |ULTIMATE.start_main_~item~0#1.offset| |ULTIMATE.start_main_~head~0#1.offset|) (not (= |ULTIMATE.start_main_~item~0#1.base| |ULTIMATE.start_main_#t~ret4#1.base|)) (= |ULTIMATE.start_main_~head~0#1.base| |ULTIMATE.start_main_~item~0#1.base|) (not (= |ULTIMATE.start_main_~head~0#1.base| |ULTIMATE.start_main_#t~ret4#1.base|)) (not (= (_ bv0 64) |ULTIMATE.start_main_#t~ret4#1.base|)))";
		final String expectedResultAsString = "(and (= |ULTIMATE.start_main_~item~0#1.offset| |ULTIMATE.start_main_~head~0#1.offset|) (not (= |ULTIMATE.start_main_~item~0#1.base| |ULTIMATE.start_main_#t~ret4#1.base|)) (= |ULTIMATE.start_main_~head~0#1.base| |ULTIMATE.start_main_~item~0#1.base|) (not (= (_ bv0 64) |ULTIMATE.start_main_#t~ret4#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_b0e2a849_f5977b1_Treesizes_46_46() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort32, "ULTIMATE.start_main_#t~mem4#1"),
		};
		final String formulaAsString = "(exists ((v_arrayElimCell_18 (_ BitVec 8)) (v_arrayElimCell_30 (_ BitVec 8))) (= (concat (concat (concat ((_ extract 31 24) (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_18))) ((_ extract 23 16) (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_18)))) ((_ extract 15 8) (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_18)))) v_arrayElimCell_30) |ULTIMATE.start_main_#t~mem4#1|))";
		final String expectedResultAsString = "(exists ((v_arrayElimCell_22 (_ BitVec 8)) (v_arrayElimCell_18 (_ BitVec 8))) (= (concat (let ((.cse0 (bvadd (_ bv1 32) (concat (concat (concat ((_ extract 31 24) (_ bv0 32)) ((_ extract 23 16) (_ bv0 32))) ((_ extract 15 8) (_ bv0 32))) v_arrayElimCell_18)))) (concat (concat ((_ extract 31 24) .cse0) ((_ extract 23 16) .cse0)) ((_ extract 15 8) .cse0))) v_arrayElimCell_22) |ULTIMATE.start_main_#t~mem4#1|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_bd8bd7f5_e01f1ad6_Treesizes_36_36() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~null~0#1.base"),
		};
		final String formulaAsString = "(and (exists ((|v_ULTIMATE.start_main_~list~0#1.base_15| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_main_~list~0#1.base_15| (_ bv0 64))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~list~0#1.base_15|)) (= (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~null~0#1.base| (select |#valid| |ULTIMATE.start_main_~null~0#1.base|)) |v_ULTIMATE.start_main_~list~0#1.base_15| (_ bv0 1)) |#valid|) (not (= |v_ULTIMATE.start_main_~list~0#1.base_15| |ULTIMATE.start_main_~null~0#1.base|)))) (not (= (_ bv0 64) |ULTIMATE.start_main_~null~0#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~null~0#1.base|)))";
		final String expectedResultAsString = "(and (exists ((|v_ULTIMATE.start_main_~list~0#1.base_13| (_ BitVec 64))) (and (not (= |v_ULTIMATE.start_main_~list~0#1.base_13| (_ bv0 64))) (not (= |v_ULTIMATE.start_main_~list~0#1.base_13| |ULTIMATE.start_main_~null~0#1.base|)) (= |#valid| (store (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~null~0#1.base| (select |#valid| |ULTIMATE.start_main_~null~0#1.base|)) |v_ULTIMATE.start_main_~list~0#1.base_13| (_ bv0 1))) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |v_ULTIMATE.start_main_~list~0#1.base_13|)))) (not (= (_ bv0 64) |ULTIMATE.start_main_~null~0#1.base|)) (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~null~0#1.base|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_bf56122d_39145373_Treesizes_41_20() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#s~0#1.offset", "ULTIMATE.start_main_~#s~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#3.base", "#memory_$Pointer$#3.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)))) (exists ((|v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_3| (_ BitVec 64)) (|v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_3| (_ BitVec 64))) (and (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_3|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_3|)) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |v_ULTIMATE.start_main_~#s~0#1.base_BEFORE_CALL_3|) |v_ULTIMATE.start_main_~#s~0#1.offset_BEFORE_CALL_3|)) (_ bv0 64)))))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		final String expectedResultAsString = "(and (not (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| (select (select |#memory_$Pointer$#3.base| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)) (_ bv0 64)))) (= (_ bv0 64) (select (select |#memory_$Pointer$#3.offset| |ULTIMATE.start_main_~#s~0#1.base|) |ULTIMATE.start_main_~#s~0#1.offset|)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_cffa367b_3f59e264_Treesizes_71_51() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#l~0#1.offset", "#StackHeapBarrier", "ULTIMATE.start_main_~current~0#1.base", "ULTIMATE.start_main_~new~0#1.offset", "ULTIMATE.start_main_~new~0#1.base", "ULTIMATE.start_main_~#l~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#0.base"),
		};
		final String formulaAsString = "(and (exists ((|#StackHeapBarrier| (_ BitVec 64))) (and (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (bvult (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~#l~0#1.base|) |ULTIMATE.start_main_~#l~0#1.offset|) |#StackHeapBarrier|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|))) (= |ULTIMATE.start_main_~current~0#1.base| (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~#l~0#1.base|) |ULTIMATE.start_main_~#l~0#1.offset|)) (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (not (= (_ bv0 64) (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~#l~0#1.base|) |ULTIMATE.start_main_~#l~0#1.offset|))) (forall ((|v_ULTIMATE.start_main_~new~0#1.base_16| (_ BitVec 64)) (v_ArrVal_245 (Array (_ BitVec 64) (_ BitVec 64))) (v_ArrVal_244 (Array (_ BitVec 64) (_ BitVec 64)))) (or (not (= (_ bv0 64) (select (select (store (store |#memory_$Pointer$#0.base| |v_ULTIMATE.start_main_~new~0#1.base_16| v_ArrVal_244) |ULTIMATE.start_main_~new~0#1.base| v_ArrVal_245) |ULTIMATE.start_main_~#l~0#1.base|) |ULTIMATE.start_main_~#l~0#1.offset|))) (not (bvult |v_ULTIMATE.start_main_~new~0#1.base_16| |#StackHeapBarrier|)))) (bvult (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~#l~0#1.base|) |ULTIMATE.start_main_~#l~0#1.offset|) |#StackHeapBarrier|) (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.offset|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|) (not (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.base|)))";
		final String expectedResultAsString = "(let ((.cse0 (select (select |#memory_$Pointer$#0.base| |ULTIMATE.start_main_~#l~0#1.base|) |ULTIMATE.start_main_~#l~0#1.offset|))) (and (= |ULTIMATE.start_main_~current~0#1.base| .cse0) (bvult |ULTIMATE.start_main_~new~0#1.base| |#StackHeapBarrier|) (exists ((v_subst_13 (_ BitVec 64))) (and (bvugt |ULTIMATE.start_main_~#l~0#1.base| v_subst_13) (bvult |ULTIMATE.start_main_~new~0#1.base| v_subst_13) (bvult .cse0 v_subst_13))) (not (= (_ bv0 64) .cse0)) (bvult .cse0 |#StackHeapBarrier|) (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.offset|) (bvugt |ULTIMATE.start_main_~#l~0#1.base| |#StackHeapBarrier|) (not (= (_ bv0 64) |ULTIMATE.start_main_~new~0#1.base|))))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_d6a4fe7e_d29f8b62_Treesizes_199_22() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~bcki~0#1.offset", "ULTIMATE.start_main_~bcki~0#1.base"),
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv64Sort, "#memory_$Pointer$#2.offset", "#memory_$Pointer$#2.base"),
		};
		final String formulaAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~bcki~0#1.base|) (_ bv8 64)) (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_main_~bcki~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~bcki~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~bcki~0#1.offset|) (or (exists ((|v_ULTIMATE.start_main_~bcki~0#1.base_39| (_ BitVec 64))) (and (exists ((|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (exists ((v_DerPreprocessor_3 (Array (_ BitVec 64) (_ BitVec 64)))) (= v_DerPreprocessor_3 (select (store (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bcki~0#1.base_39| v_DerPreprocessor_3) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5| (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) |v_ULTIMATE.start_main_~bcki~0#1.base_39|))) (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)))) (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_~bcki~0#1.base_39|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bcki~0#1.base_39|)))) (exists ((|v_ULTIMATE.start_main_~bcki~0#1.base_39| (_ BitVec 64))) (and (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_~bcki~0#1.base_39|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bcki~0#1.base_39|)) (exists ((|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (exists ((v_DerPreprocessor_3 (Array (_ BitVec 64) (_ BitVec 64))) (|v_ULTIMATE.start_main_#t~ret5#1.base_12| (_ BitVec 64))) (and (= (_ bv0 64) (select (select (store (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bcki~0#1.base_39| v_DerPreprocessor_3) |v_ULTIMATE.start_main_#t~ret5#1.base_12| (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_#t~ret5#1.base_12|)) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|) (_ bv8 64))) (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_#t~ret5#1.base_12|)) (= (select (store (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bcki~0#1.base_39| v_DerPreprocessor_3) |v_ULTIMATE.start_main_#t~ret5#1.base_12| (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_#t~ret5#1.base_12|)) |v_ULTIMATE.start_main_~bcki~0#1.base_39|) v_DerPreprocessor_3))) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|) (_ bv8 64))))))) (exists ((|v_ULTIMATE.start_main_~bcki~0#1.base_39| (_ BitVec 64))) (and (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_~bcki~0#1.base_39|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bcki~0#1.base_39|)) (exists ((|v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5| (_ BitVec 64))) (and (exists ((v_DerPreprocessor_3 (Array (_ BitVec 64) (_ BitVec 64)))) (= v_DerPreprocessor_3 (select (store (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bcki~0#1.base_39| v_DerPreprocessor_3) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5| (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) |v_ULTIMATE.start_main_~bcki~0#1.base_39|))) (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|)) (= (select (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bucket~0#1.base_BEFORE_CALL_5|) (_ bv8 64)) (_ bv0 64)))))) (exists ((|v_ULTIMATE.start_main_~bcki~0#1.base_39| (_ BitVec 64))) (and (exists ((v_DerPreprocessor_3 (Array (_ BitVec 64) (_ BitVec 64))) (|v_ULTIMATE.start_main_#t~ret5#1.base_12| (_ BitVec 64))) (and (= (_ bv0 64) (select (select (store (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bcki~0#1.base_39| v_DerPreprocessor_3) |v_ULTIMATE.start_main_#t~ret5#1.base_12| (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_#t~ret5#1.base_12|)) |v_ULTIMATE.start_main_~bcki~0#1.base_39|) (_ bv8 64))) (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_#t~ret5#1.base_12|)) (= (select (store (store |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_~bcki~0#1.base_39| v_DerPreprocessor_3) |v_ULTIMATE.start_main_#t~ret5#1.base_12| (select |#memory_$Pointer$#2.offset| |v_ULTIMATE.start_main_#t~ret5#1.base_12|)) |v_ULTIMATE.start_main_~bcki~0#1.base_39|) v_DerPreprocessor_3))) (not (= |ULTIMATE.start_main_~bcki~0#1.base| |v_ULTIMATE.start_main_~bcki~0#1.base_39|)) (not (= (_ bv0 64) |v_ULTIMATE.start_main_~bcki~0#1.base_39|))))))";
		final String expectedResultAsString = "(and (= (select (select |#memory_$Pointer$#2.base| |ULTIMATE.start_main_~bcki~0#1.base|) (_ bv8 64)) (_ bv0 64)) (not (= (_ bv0 64) |ULTIMATE.start_main_~bcki~0#1.base|)) (= (_ bv0 64) (select (select |#memory_$Pointer$#2.offset| |ULTIMATE.start_main_~bcki~0#1.base|) (_ bv8 64))) (= (_ bv0 64) |ULTIMATE.start_main_~bcki~0#1.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_dde8175e_abcc5c29_Treesizes_14_6() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv1Sort, "ULTIMATE.start_main_old_#valid#1", "#valid"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "ULTIMATE.start_main_~#l~0#1.base"),
		};
		final String formulaAsString = "(and (= (_ bv0 1) (select |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#l~0#1.base|)) (= |#valid| (store |ULTIMATE.start_main_old_#valid#1| |ULTIMATE.start_main_~#l~0#1.base| (select |#valid| |ULTIMATE.start_main_~#l~0#1.base|))))";
		final String expectedResultAsString = "(= |ULTIMATE.start_main_old_#valid#1| (store |#valid| |ULTIMATE.start_main_~#l~0#1.base| (_ bv0 1)))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}


	@Test
	public void SimplificationOpportunity_Memcleanup_ffff91a1_91e11325_Treesizes_7_7() {
		final FunDecl[] funDecls = new FunDecl[] {
			new FunDecl(QuantifierEliminationTest::getArrayBv64Bv64Bv32Sort, "#memory_int#3"),
			new FunDecl(QuantifierEliminationTest::getBitvectorSort64, "max_#in~n.offset", "max_#in~n.base"),
		};
		final String formulaAsString = "(= (_ bv2147483648 32) (select (select |#memory_int#3| |max_#in~n.base|) |max_#in~n.offset|))";
		final String expectedResultAsString = "(bvsge (_ bv2147483648 32) (select (select |#memory_int#3| |max_#in~n.base|) |max_#in~n.offset|))";
		SimplificationTest.runSimplificationTest(funDecls, formulaAsString, expectedResultAsString, SIMPLIFICATION_TECHNIQUE, mServices, mLogger, mMgdScript, mCsvWriter);
	}




	// @formatter:on
}
