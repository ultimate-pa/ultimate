/*
 * Copyright (C) 2024 Dominik Klumpp (klumpp@informatik.uni-freiburg.de)
 * Copyright (C) 2024 University of Freiburg
 *
 * This file is part of the ULTIMATE Regression Test Library.
 *
 * The ULTIMATE Regression Test Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Regression Test Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Regression Test Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Regression Test Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Regression Test Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.regressiontest.generic;

import java.util.Collection;

import de.uni_freiburg.informatik.ultimate.test.AbstractModelCheckerTestSuite;
import de.uni_freiburg.informatik.ultimate.test.UltimateRunDefinition;
import de.uni_freiburg.informatik.ultimate.test.UltimateTestCase;
import de.uni_freiburg.informatik.ultimate.test.decider.ITestResultDecider;
import de.uni_freiburg.informatik.ultimate.test.decider.SafetyCheckTestResultDecider;
import de.uni_freiburg.informatik.ultimate.test.decider.SvcompTestResultDeciderUnreachCall;
import de.uni_freiburg.informatik.ultimate.test.reporting.IIncrementalLog;
import de.uni_freiburg.informatik.ultimate.test.reporting.ITestSummary;
import de.uni_freiburg.informatik.ultimate.test.util.UltimateRunDefinitionGenerator;

/**
 * @author klumpp@informatik.uni-freiburg.de
 *
 */
public class BicontextualCommutativityAfaTestSuite extends AbstractModelCheckerTestSuite {
	private static final int TIMEOUT = 60; // seconds

	private static final String TOOLCHAIN_C = "AutomizerCInline.xml";
	private static final String TOOLCHAIN_BPL = "AutomizerBplInline.xml";

	// @formatter:off
	private static final String[] BASE_SETTINGS = {
		// "gemcutter/NewStatesSleepUncond.epf", // enable for comparison
		"gemcutter/BicontextualCommutativityAFA.epf"
	};
	// @formatter:on

	// @formatter:off
	private static final String[] BENCHMARKS_BPL = {
		"examples/concurrent/bpl/regression/"
	};
	private static final String[] BENCHMARKS_C = {
		"examples/svcomp/pthread/"
	};
	// @formatter:on

	@Override
	protected ITestResultDecider constructITestResultDecider(final UltimateRunDefinition urd) {
		if (urd.selectPrimaryInputFile().getName().endsWith(".bpl")) {
			return new SafetyCheckTestResultDecider(urd, false);
		}
		return new SvcompTestResultDeciderUnreachCall(urd, false);
	}

	@Override
	protected ITestSummary[] constructTestSummaries() {
		return new ITestSummary[0];
	}

	@Override
	protected IIncrementalLog[] constructIncrementalLog() {
		return new IIncrementalLog[0];
	}

	@Override
	public long getTimeout() {
		return TIMEOUT * 1000L;
	}

	@Override
	public Collection<UltimateTestCase> createTestCases() {
		for (final var setting : BASE_SETTINGS) {
			addTestCase(UltimateRunDefinitionGenerator.getRunDefinitionFromTrunk(BENCHMARKS_C, new String[] { ".c" },
					setting, TOOLCHAIN_C, getTimeout()));
			addTestCase(UltimateRunDefinitionGenerator.getRunDefinitionFromTrunk(BENCHMARKS_BPL,
					new String[] { ".bpl" }, setting, TOOLCHAIN_BPL, getTimeout()));
		}
		return super.createTestCases();
	}
}
