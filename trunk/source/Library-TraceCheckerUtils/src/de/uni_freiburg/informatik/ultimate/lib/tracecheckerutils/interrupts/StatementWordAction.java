/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts;

import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IInternalAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormulaUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;

public class StatementWordAction implements IInternalAction {

	private static final SimplificationTechnique SIMPLIFICATION_TECHNIQUE = SimplificationTechnique.SIMPLIFY_DDA;

	private static final boolean ENABLE_AUXVAR_ELIMINATION = false;

	private final IUltimateServiceProvider mServices;
	private final ILogger mLogger;
	private final ManagedScript mManagedScript;

	private final String mPrecedingProcedure;

	private final String mSucceedingProcedure;

	private final UnmodifiableTransFormula mTransFormula;

	public StatementWordAction(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript script, final UnmodifiableTransFormula transFormula, final String precedingProcedure,
			final String succeedingProcedure) {
		mLogger = logger;
		mServices = services;
		mManagedScript = script;

		mPrecedingProcedure = precedingProcedure;
		mSucceedingProcedure = succeedingProcedure;
		mTransFormula = transFormula;
	}

	public StatementWordAction(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript script, final Set<List<IAction>> transitionBranches, final String precedingProcedure,
			final String succeedingProcedure) {
		mLogger = logger;
		mServices = services;
		mManagedScript = script;

		mPrecedingProcedure = precedingProcedure;
		mSucceedingProcedure = succeedingProcedure;
		mTransFormula = constructBranchesTransFormula(transitionBranches);
	}

	private UnmodifiableTransFormula constructBranchesTransFormula(final Set<List<IAction>> transitionBranches) {
		final var sequentialCompositionSet = transitionBranches.stream()
				.map(actionList -> actionList.stream().map(a -> a.getTransformula()).collect(Collectors.toList()))
				.map(formulaList -> TransFormulaUtils.sequentialComposition(mLogger, mServices, mManagedScript, false,
						ENABLE_AUXVAR_ELIMINATION, false, SIMPLIFICATION_TECHNIQUE, formulaList))
				.toArray(UnmodifiableTransFormula[]::new);
		return TransFormulaUtils.parallelComposition(mLogger, mServices, mManagedScript, null, false, true,
				sequentialCompositionSet);

	}

	@Override
	public String getPrecedingProcedure() {
		return mPrecedingProcedure;
	}

	@Override
	public String getSucceedingProcedure() {
		return mSucceedingProcedure;
	}

	@Override
	public UnmodifiableTransFormula getTransformula() {
		return mTransFormula;
	}

}
