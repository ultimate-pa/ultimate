/*
 * Copyright (C) 2013-2015 Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 * Copyright (C) 2012-2015 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2012-2015 Oday Jubran
 * Copyright (C) 2015 University of Freiburg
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

import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.Assignments;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Model;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Create a script that connects to an external SMT solver. The solver must be SMTLIB-2 compliant and expect commands on
 * standard input. It must return its output on standard output.
 *
 * Some commands are only partially supported. For example getProof does not return a useful proof object. Also
 * commands, for which the output format is not fully specified, e.g. (get-model), may not return useful return values.
 *
 * @author Oday Jubran
 * @author Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 */
public class Scriptor extends NoopScript {

	protected Executor mExecutor;
	private LBool mStatus = LBool.UNKNOWN;
	// Logic, options and infos as sent, so that a restarted solver can be set up the same way; see restartAndReplay.
	private final List<String> mSetupCommands = new ArrayList<>();

	/**
	 * Create a script connecting to an external SMT solver.
	 *
	 * @param command
	 *            the command that starts the external SMT solver. The solver is expected to read smtlib 2 commands on
	 *            stdin.
	 * @param services
	 * @param fullPathOfDumpedLogFile
	 *            null if we should not dump the script to a file or a path to a file
	 * @throws IOExceptionO
	 *             If the solver is not installed
	 */
	public Scriptor(final String command, final ILogger logger, final IUltimateServiceProvider services,
			final String solverName, final String fullPathOfDumpedLogFile) throws IOException {
		mExecutor = new Executor(command, this, logger, services, solverName, fullPathOfDumpedLogFile);
		super.setOption(":print-success", true);
	}

	@Override
	public void setLogic(final Logics logic) throws UnsupportedOperationException, SMTLIBException {
		super.setLogic(logic);
		sendSetupCommand(SmtCommandUtils.SetLogicCommand.buildString(logic.name()));
	}

	@Override
	public void setOption(final String opt, final Object value) throws UnsupportedOperationException, SMTLIBException {
		if (!opt.equals(":print-success")) {
			sendSetupCommand(SmtCommandUtils.SetOptionCommand.buildString(opt, value));
		}
	}

	@Override
	public void setInfo(final String info, final Object value) {
		sendSetupCommand(SmtCommandUtils.SetInfoCommand.buildString(info, value));
	}

	private void sendSetupCommand(final String command) {
		mExecutor.input(command);
		mExecutor.parseSuccess();
		mSetupCommands.add(command);
	}

	@Override
	public void declareSort(final String sort, final int arity) throws SMTLIBException {
		super.declareSort(sort, arity);
		mExecutor.input(SmtCommandUtils.DeclareSortCommand.buildString(sort, arity));
		mExecutor.parseSuccess();
	}

	@Override
	public void defineSort(final String sort, final Sort[] sortParams, final Sort definition) throws SMTLIBException {
		super.defineSort(sort, sortParams, definition);
		mExecutor.input(SmtCommandUtils.DefineSortCommand.buildString(sort, sortParams, definition));
		mExecutor.parseSuccess();
	}

	@Override
	public void declareFun(final String fun, final Sort[] paramSorts, final Sort resultSort) throws SMTLIBException {
		super.declareFun(fun, paramSorts, resultSort);

		mExecutor.input(SmtCommandUtils.DeclareFunCommand.buildString(fun, paramSorts, resultSort));
		mExecutor.parseSuccess();
	}

	@Override
	public void defineFun(final String fun, final TermVariable[] params, final Sort resultSort, final Term definition)
			throws SMTLIBException {
		super.defineFun(fun, params, resultSort, definition);
		mExecutor.prepare(definition);
		mExecutor.input((out, pt) -> SmtCommandUtils.DefineFunCommand.write(out, pt, fun, params, resultSort,
				definition));
		mExecutor.parseSuccess();
	}

	@Override
	public void push(final int levels) throws SMTLIBException {
		super.push(levels);
		mExecutor.input("(push " + levels + ")");
		mExecutor.parseSuccess();
	}

	@Override
	public void pop(final int levels) throws SMTLIBException {
		super.pop(levels);
		mExecutor.input("(pop " + levels + ")");
		mExecutor.parseSuccess();
		mStatus = LBool.UNKNOWN;
	}

	@Override
	public LBool assertTerm(final Term term) throws SMTLIBException {
		final Term letted = mExecutor.prepareLetted(term);
		mExecutor.input((out, pt) -> SmtCommandUtils.AssertCommand.writeLetted(out, pt, letted));
		mExecutor.parseSuccess();
		mStatus = LBool.UNKNOWN;
		return LBool.UNKNOWN;
	}

	@Override
	public LBool checkSat() throws SMTLIBException {
		mExecutor.beginQuery();
		try {
			mExecutor.input(SmtCommandUtils.CheckSatCommand.buildString());
			mStatus = mExecutor.parseCheckSatResult();
		} finally {
			mExecutor.endQuery();
		}
		return mStatus;
	}

	/**
	 * Cancels a running {@link #checkSat()}, which then returns {@code unknown}, or fails if the solver had to be
	 * killed; see {@link Executor#interrupt(long)}. May be called from any thread.
	 *
	 * @param graceMillis
	 *            how long to wait for the check-sat to end before killing the solver, or negative to never kill it
	 * @return whether a check-sat was running and got the signal
	 */
	public boolean interrupt(final long graceMillis) {
		return mExecutor.interrupt(graceMillis);
	}

	/**
	 * @return whether the last {@link #checkSat()} was interrupted
	 */
	public boolean wasInterrupted() {
		return mExecutor.wasInterrupted();
	}

	/**
	 * @return whether the solver was killed during the last {@link #checkSat()}, see {@link #interrupt(long)}
	 */
	public boolean wasKilled() {
		return mExecutor.wasKilled();
	}

	/**
	 * @return whether the solver process is still running
	 */
	public boolean isSolverAlive() {
		return mExecutor.isAlive();
	}

	// ----------------------------------------------------------------------------------------------------------------
	// Restart, for a solver that died of an interrupt that arrived after its answer. Self-contained: removing it
	// leaves only mSetupCommands without a reader.
	// ----------------------------------------------------------------------------------------------------------------

	/**
	 * Starts the solver process anew, sets it up as the old one was, and sends {@code declarations}, which have to
	 * bring it back to the declarations and the stack of this script. Assertions are not restored.
	 *
	 * @param declarations
	 *            SMT-LIB commands (declarations, definitions, push), in order
	 */
	public void restartAndReplay(final List<String> declarations) {
		restartAndReplayCommands(declarations.stream().<SmtCommandWriter> map(command -> (out, pt) -> out.append(command))
				.toList());
	}

	/**
	 * Like {@link #restartAndReplay(List)}, but streams the commands, so that no large definition has to be built as a
	 * {@link String}.
	 *
	 * @param declarations
	 *            SMT-LIB commands (declarations, definitions, push), in order
	 */
	public void restartAndReplayCommands(final List<SmtCommandWriter> declarations) {
		try {
			mExecutor.reset();
		} catch (final IOException e) {
			throw new SMTLIBException("could not restart the solver", e);
		}
		for (final String command : mSetupCommands) {
			mExecutor.input(command);
			mExecutor.parseSuccess();
		}
		for (final SmtCommandWriter command : declarations) {
			mExecutor.input(command);
			mExecutor.parseSuccess();
		}
		mStatus = LBool.UNKNOWN;
	}

	@Override
	public LBool checkSatAssuming(final Term... assumptions) throws SMTLIBException {
		mExecutor.prepare(assumptions);
		mExecutor.input((out, pt) -> SmtCommandUtils.CheckSatAssumingCommand.write(out, pt, assumptions));
		mStatus = mExecutor.parseCheckSatResult();
		return mStatus;
	}

	@Override
	public Term[] getAssertions() throws SMTLIBException {
		mExecutor.input("(get-assertions)");
		return mExecutor.parseGetAssertionsResult();
	}

	/** Proofs are not supported, since they are not standardized **/
	@Override
	public Term getProof() throws SMTLIBException, UnsupportedOperationException {
		throw new UnsupportedOperationException("Proofs are not supported");
	}

	@Override
	public Term[] getUnsatCore() throws SMTLIBException, UnsupportedOperationException {
		mExecutor.input(SmtCommandUtils.GetUnsatCoreCommand.buildString());
		return mExecutor.parseGetUnsatCoreResult();
	}

	@Override
	public Map<Term, Term> getValue(final Term[] terms) throws SMTLIBException, UnsupportedOperationException {
		for (final Term t : terms) {
			if (!t.getSort().isNumericSort() && t.getSort() != getTheory().getBooleanSort()
					&& !t.getSort().getRealSort().getName().equals("BitVec")
					&& !t.getSort().getRealSort().getName().equals("FloatingPoint")) {
				throw new UnsupportedOperationException("Cannot provide value for term " + t.toStringDirect()
						+ " of sort " + t.getSort().getRealSort());
			}
		}
		mExecutor.prepare(terms);
		mExecutor.input((out, pt) -> SmtCommandUtils.GetValueCommand.write(out, pt, terms));
		return mExecutor.parseGetValueResult();
	}

	@Override
	public Assignments getAssignment() throws SMTLIBException, UnsupportedOperationException {
		mExecutor.input("(get-assignment)");
		return mExecutor.parseGetAssignmentResult();
	}

	@Override
	public Object getOption(final String opt) throws UnsupportedOperationException {
		mExecutor.input("(get-option " + opt + ")");
		return mExecutor.parseGetOptionResult();
	}

	@Override
	public Object getInfo(final String info) throws UnsupportedOperationException {
		mExecutor.input("(get-info " + info + ")");
		final Object[] result = mExecutor.parseGetInfoResult();
		if (result.length == 1) {
			return result[0];
		}
		return result;
	}

	@Override
	public void exit() {
		mExecutor.exit();

	}

	@Override
	public Term simplify(final Term term) throws SMTLIBException {
		final Term letted = mExecutor.prepareLetted(term);
		mExecutor.input((out, pt) -> {
			out.append("(simplify ");
			SmtCommandWriter.append(out, pt, letted);
			out.append(")");
		});
		return mExecutor.parseTerm();
	}

	@Override
	public void reset() {
		super.reset();
		try {
			mExecutor.reset();
		} catch (final IOException e) {
			// this should only happen if the solver executable is removed
			// between creating executor and calling reset.
			e.printStackTrace();
		}
		mStatus = LBool.UNKNOWN;
	}

	@Override
	public Model getModel() throws SMTLIBException, UnsupportedOperationException {
		mExecutor.input("(get-model)");
		return mExecutor.parseGetModelResult();
	}

	/** This method is used in the output parser, to support (get-info :status) **/
	public LBool getStatus() {
		return mStatus;
	}

}
