/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE CACSL2BoogieTranslator plug-in.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE CACSL2BoogieTranslator plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE CACSL2BoogieTranslator plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE CACSL2BoogieTranslator plug-in grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.chandler;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.stream.Collectors;

import org.eclipse.cdt.core.dom.ast.IASTNode;

import de.uni_freiburg.informatik.ultimate.boogie.DeclarationInformation;
import de.uni_freiburg.informatik.ultimate.boogie.ExpressionFactory;
import de.uni_freiburg.informatik.ultimate.boogie.StatementFactory;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssumeStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression.Operator;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ForkStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.HavocStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.JoinStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Label;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LeftHandSide;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LoopInvariantSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedAttribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.PrimitiveType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Specification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.WhileStatement;
import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieType;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.LocationFactory;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.CHandler;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.TranslationSettings;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.expressiontranslation.ExpressionTranslation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptBoundary;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptAnnotation.ISRLocation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.InterruptTranslationMode;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.function.InterruptFunctionHandler;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.function.InterruptMaskingFunction;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.function.InterruptServiceFunction;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.irq.InterruptRequest;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.irq.InterruptRequestHandler;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.AuxVarInfo;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.AuxVarInfoBuilder;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.c.CPrimitive;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.c.CPrimitive.CPrimitives;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.result.ExpressionResultBuilder;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.util.SFO;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;

/**
 * Transform an Interrupt-driven program into a thread-based program by either introducing one thread for each ISR
 * (realization 1), introducing only one thread that handles all ISR (realization 2) or introducing one thread per ISR
 * and also adding fork and join statements for the corresponding thread to the ISR enabled/disabled methods. This is
 * done by post-processing the Boogie unit and adding additional declarations and annotating existing procedures with
 * auxiliary code.
 */
public class InterruptPostProcessor implements IPostProcessor {

	private final ILogger mLogger;

	private final ProcedureManager mProcedureManager;

	private final CHandler mCHandler;

	private final AuxVarInfoBuilder mAuxVarInfoBuilder;

	private final ExpressionTranslation mExpressionTranslation;

	private final ILocation mIgnoreLoc = LocationFactory.createIgnoreCLocation();

	private final InterruptTranslationMode mTranslationMode;
	private final boolean mAnnotateInterrupts;

	private final String mEntryFunction;

	private final InterruptFunctionHandler mInterruptFuncHandler;

	private final InterruptRequestHandler mIrqHandler;

	private Map<Integer, Procedure> mThreadProcedures = null;

	private final List<Procedure> mCreatedImplementations = new ArrayList<>();

	private final List<Statement> mAdditionalInitializations = new ArrayList<>();

	public InterruptPostProcessor(final ILogger logger, final TranslationSettings settings,
			final ProcedureManager procedureManager, final CHandler chandler, final AuxVarInfoBuilder auxVarInfoBuilder,
			final ExpressionTranslation expressionTranslation, final InterruptFunctionHandler interruptFuncHandler,
			final InterruptRequestHandler irqHandler) {
		mLogger = logger;
		mProcedureManager = procedureManager;
		mCHandler = chandler;
		mAuxVarInfoBuilder = auxVarInfoBuilder;
		mExpressionTranslation = expressionTranslation;
		mTranslationMode = settings.interruptTranslationMode();
		mAnnotateInterrupts = settings.annotateInterrupts();
		mEntryFunction = settings.getEntryFunction();
		mInterruptFuncHandler = interruptFuncHandler;
		mIrqHandler = irqHandler;
	}

	@Override
	public List<Declaration> postProcess(final ILocation loc, final IASTNode hook,
			final List<Statement> additionalInitializations) {

		if (mTranslationMode == InterruptTranslationMode.NONE) {
			return List.of();
		}

		final ArrayList<Declaration> decl = new ArrayList<>();

		// Get main procedure implementation of program
		final Procedure mainProcedure;
		if (!mEntryFunction.equals(SFO.EMPTY) && mProcedureManager.hasProcedure(mEntryFunction)) {
			mainProcedure = mProcedureManager.getProcedureImplementation(mEntryFunction);
		} else {
			// Abort interrupt post processing if there is no main function
			return List.of();
		}
		if (mainProcedure == null || mainProcedure.getBody() == null) {
			mLogger.warn("Entry function %s has no implementation, skipping interrupt post processing", mEntryFunction);
			return List.of();
		}

		final var isrs = mInterruptFuncHandler.getIsrs();
		if (isrs.isEmpty()) {
			return List.of();
		}

		mLogger.info("Verify Interrupt-Driven Program with %d interrupt service routines",
				mInterruptFuncHandler.getIsrs().size());

		// Construct thread procedures for each ISR (stored for later use in fork/join)
		mThreadProcedures = constructThreadProcedures(isrs);
		final var threadProcedures = mThreadProcedures.values().stream().filter(java.util.Objects::nonNull).distinct()
				.collect(Collectors.toList());
		decl.addAll(threadProcedures);

		// Resolve masking functions to (irqNum, procedures) pairs, expanding AllInterrupts references.
		// Multiple masking functions can target the same IRQ, so we collect a list of procedures per IRQ.
		final Map<Integer, List<Procedure>> reqEnableFuncs =
				resolveMaskingFunctionProcedures(InterruptMaskingFunction.Operation.ENABLE);
		final Map<Integer, List<Procedure>> reqDisableFuncs =
				resolveMaskingFunctionProcedures(InterruptMaskingFunction.Operation.DISABLE);

		if (!(mTranslationMode == InterruptTranslationMode.ONE_THREAD_PER_ISR_FORK_JOIN)) {
			// In non-fork-join modes, add fork statements to the main procedure
			addForksToProcedure(mainProcedure, threadProcedures);

			// In non-fork-join modes, just add the enabled flag assignment
			annotateMaskingProcedures(reqEnableFuncs, isrs, true);
			annotateMaskingProcedures(reqDisableFuncs, isrs, false);
		} else {
			// In fork-join mode, the enabled flag assignment is included inside the fork/join if-blocks to ensure
			// correct ordering: set the flag BEFORE fork (so the thread enters its while loop) and BEFORE join (so
			// the thread can exit its while loop).
			addForksToRequestEnable(reqEnableFuncs);
			addJoinsToRequestDisable(reqDisableFuncs, reqEnableFuncs);
		}

		// Add interrupt enabled variable declarations (one per ISR)
		for (final var isr : isrs) {
			decl.add(constructEnabledDeclaration(getIrqNum(isr)));
		}

		// Add initialization statements (set all enabled variables to false)
		final var initLhs = isrs.stream().map(isr -> constructEnabledLhs(getIrqNum(isr))).collect(Collectors.toList());
		mAdditionalInitializations.add(constructAuxVarEnabledInitializations(initLhs));

		// Add implementations created for declared-but-not-defined masking functions
		decl.addAll(mCreatedImplementations);

		return decl;
	}

	private void addForksToProcedure(final Procedure mainProcedure, final List<Procedure> threadProcedures) {
		final List<Statement> newBlock = new ArrayList<>();
		for (final Procedure threadProc : threadProcedures) {
			final int irqNum = findIrqNumForThread(threadProc);
			newBlock.addAll(constructForkStatements(mainProcedure, List.of(threadProc), -irqNum));
		}
		final var body = mainProcedure.getBody();
		newBlock.addAll(Arrays.asList(body.getBlock()));
		body.setBlock(newBlock.toArray(new Statement[0]));
	}

	private void addForksToRequestEnable(final Map<Integer, List<Procedure>> intEnabledProcedures) {
		for (final Entry<Integer, List<Procedure>> entry : intEnabledProcedures.entrySet()) {
			final var irq = entry.getKey();
			final var procedures = entry.getValue();

			final var threadProc = mThreadProcedures.get(irq);
			if (threadProc == null) {
				continue;
			}

			final var thrNum = -irq;
			final var enabledExpr = constructEnabledExpression(irq);
			final var enabledLhs = constructEnabledLhs(irq);
			for (final var proc : procedures) {
				// Register the enabled variable in the procedure's modifies clause
				mProcedureManager.getProcedureInfo(proc.getIdentifier()).addModifiedGlobal(enabledLhs);
				final List<Statement> fork = constructForkStatements(proc, List.of(threadProc), thrNum);
				// Set enabled = true BEFORE fork so the thread enters its while loop
				final var enabledAssignment = StatementFactory.constructSingleAssignmentStatement(mIgnoreLoc,
						enabledLhs, ExpressionFactory.createBooleanLiteral(mIgnoreLoc, true));
				final var ifBody = new ArrayList<Statement>();
				ifBody.add(enabledAssignment);
				ifBody.addAll(fork);
				final var ifStmt = constructForkIfStatement(enabledExpr, ifBody, true);
				final var newBlock = new ArrayList<>(List.of(ifStmt));
				final var body = proc.getBody();
				newBlock.addAll(Arrays.asList(body.getBlock()));
				body.setBlock(newBlock.toArray(new Statement[0]));
			}
		}
	}

	private void addJoinsToRequestDisable(final Map<Integer, List<Procedure>> intDisabledProcedures,
			final Map<Integer, List<Procedure>> intEnabledProcedures) {
		for (final Entry<Integer, List<Procedure>> entry : intDisabledProcedures.entrySet()) {
			final var irq = entry.getKey();
			final var procedures = entry.getValue();

			if (!mThreadProcedures.containsKey(irq)) {
				continue;
			}

			// Only add a join if at least one fork (enable function) exists for this IRQ.
			// Without a prior fork, joining the thread would lead to errors.
			if (!intEnabledProcedures.containsKey(irq)) {
				continue;
			}

			final var enabledExpr = constructEnabledExpression(irq);
			final var enabledLhs = constructEnabledLhs(irq);
			for (final var proc : procedures) {
				// Register the enabled variable in the procedure's modifies clause
				mProcedureManager.getProcedureInfo(proc.getIdentifier()).addModifiedGlobal(enabledLhs);
				// Set enabled = false BEFORE join so the thread can exit its while loop
				final var enabledAssignment = StatementFactory.constructSingleAssignmentStatement(mIgnoreLoc,
						enabledLhs, ExpressionFactory.createBooleanLiteral(mIgnoreLoc, false));
				final List<Statement> join = constructJoinStatement(proc, -irq);
				final var ifBody = new ArrayList<Statement>();
				ifBody.add(enabledAssignment);
				ifBody.addAll(join);
				final var ifStmt = constructForkIfStatement(enabledExpr, ifBody, false);
				final var newBlock = new ArrayList<>(List.of(ifStmt));
				final var body = proc.getBody();
				newBlock.addAll(Arrays.asList(body.getBlock()));
				body.setBlock(newBlock.toArray(new Statement[0]));
			}
		}
	}

	private List<Statement> constructForkStatements(final Procedure mainProcedure,
			final List<Procedure> threadProcedures, final Integer threadNum) {
		mProcedureManager.beginProcedureScope(mCHandler,
				mProcedureManager.getProcedureInfo(mainProcedure.getIdentifier()));
		assert threadNum <= 0;
		final var forkStatements = new ArrayList<Statement>();
		final String threadNumString = String.valueOf(threadNum);
		final var threadId = ExpressionFactory.createIntegerLiteral(mIgnoreLoc, threadNumString);
		for (final Procedure procedure : threadProcedures) {
			final var fs = new ForkStatement(mIgnoreLoc, new Expression[] { threadId }, procedure.getIdentifier(),
					new Expression[0]);
			forkStatements.add(fs);
			mProcedureManager.registerForkStatement(fs);
		}
		mProcedureManager.endProcedureScope(mCHandler);
		return forkStatements;
	}

	private List<Statement> constructJoinStatement(final Procedure mainProcedure, final int threadNum) {
		mProcedureManager.beginProcedureScope(mCHandler,
				mProcedureManager.getProcedureInfo(mainProcedure.getIdentifier()));
		assert threadNum <= 0;
		final var joinStatements = new ArrayList<Statement>();
		final String threadNumString = String.valueOf(threadNum);
		final var threadId = ExpressionFactory.createIntegerLiteral(mIgnoreLoc, threadNumString);
		final var js = new JoinStatement(mIgnoreLoc, new Expression[] { threadId }, new VariableLHS[0]);
		joinStatements.add(js);
		mProcedureManager.endProcedureScope(mCHandler);
		return joinStatements;
	}

	private Statement constructForkIfStatement(final Expression conditionExpr, final List<Statement> statements,
			final boolean negated) {
		Expression condition = conditionExpr;
		if (negated) {
			condition = ExpressionFactory.constructUnaryExpression(mIgnoreLoc,
					de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression.Operator.LOGICNEG, conditionExpr);
		}
		return StatementFactory.constructIfStatement(mIgnoreLoc, condition, statements);
	}

	private Statement constructAuxVarEnabledInitializations(final Collection<VariableLHS> leftHandSides) {
		final Expression assignment = ExpressionFactory.createBooleanLiteral(mIgnoreLoc, false);
		final Expression[] assignments = new Expression[leftHandSides.size()];
		Arrays.fill(assignments, assignment);
		return StatementFactory.constructAssignmentStatement(mIgnoreLoc, leftHandSides.toArray(new LeftHandSide[0]),
				assignments);
	}

	private void annotateMaskingProcedures(final Map<Integer, List<Procedure>> maskingProcedures,
			final List<InterruptServiceFunction> isrs, final boolean enabled) {
		if (maskingProcedures == null) {
			return;
		}

		final String funcOp = enabled ? "enable" : "disable";

		// Group all ISR enabled flag LHSs by their masking procedure so that all flags for the same
		// procedure (e.g., a disable_all function) are wrapped in a single atomic block.
		final Map<Procedure, List<VariableLHS>> procToLhs = new HashMap<>();
		for (final var isr : isrs) {
			final var irqNum = getIrqNum(isr);
			final var irqName = getIrqName(isr);

			final var maskingProcs = maskingProcedures.get(irqNum);
			if (maskingProcs == null || maskingProcs.isEmpty()) {
				mLogger.warn(String.format("There exists no IRQ %s function for ISR '%s'", funcOp, irqName));
				continue;
			}

			mLogger.info(String.format("Adding IRQ %s function for ISR '%s'", funcOp, irqName));
			final var lhs = constructEnabledLhs(irqNum);
			for (final var maskingProc : maskingProcs) {
				procToLhs.computeIfAbsent(maskingProc, k -> new ArrayList<>()).add(lhs);
			}
		}

		for (final Entry<Procedure, List<VariableLHS>> entry : procToLhs.entrySet()) {
			annotateAuxVarAssignment(entry.getKey(), enabled, entry.getValue());
		}
	}

	private Map<Integer, List<Procedure>>
			resolveMaskingFunctionProcedures(final InterruptMaskingFunction.Operation op) {
		final var result = new HashMap<Integer, List<Procedure>>();

		for (final var func : mInterruptFuncHandler.getFunctions(InterruptMaskingFunction.class)) {
			if (func.getOperation() != op) {
				continue;
			}

			final var irqRefs = func.getIrqReference().resolve(mIrqHandler);
			if (irqRefs == null) {
				continue;
			}

			final var procName = func.getProcedure().getIdentifier();
			final var impl = ensureImplementation(procName);
			for (final InterruptRequest irq : irqRefs) {
				result.computeIfAbsent(irq.getNum(), k -> new ArrayList<>()).add(impl);
			}
		}

		return result;
	}

	/**
	 * Ensures that the procedure with the given name has an implementation (body).
	 *
	 * If the function was declared but not defined, a minimal empty-body implementation is created and stored. The
	 * created implementation is also added to {@link #mCreatedImplementations} so it can be returned by
	 * {@link #postProcess}.
	 *
	 * @return Implementation (body) of the specified procedure.
	 */
	private Procedure ensureImplementation(final String procName) {
		final var procInfo = mProcedureManager.getProcedureInfo(procName);
		final var existingImpl = procInfo.getImplementation();

		if (existingImpl != null) {
			return existingImpl;
		}

		// Create a minimal implementation for a declared-but-not-defined function
		final var decl = procInfo.getDeclaration();
		mProcedureManager.beginProcedureScope(mCHandler, procInfo);
		final var body =
				mProcedureManager.constructBody(mIgnoreLoc, new VariableDeclaration[0], new Statement[0], procName);
		mProcedureManager.endProcedureScope(mCHandler);

		final var impl = new Procedure(mIgnoreLoc, decl.getAttributes(), procName, decl.getTypeParams(),
				decl.getInParams(), decl.getOutParams(), null, body);
		procInfo.setImplementation(impl);
		mCreatedImplementations.add(impl);
		return impl;
	}

	private void annotateAuxVarAssignment(final Procedure intEnableProcedure, final boolean newValue,
			final Collection<VariableLHS> intEnabledLhs) {
		if (intEnableProcedure == null) {
			return;
		}

		mProcedureManager.beginProcedureScope(mCHandler,
				mProcedureManager.getProcedureInfo(intEnableProcedure.getIdentifier()));
		final var body = intEnableProcedure.getBody();
		final var block = body.getBlock();
		final List<Statement> assignmentStatements =
				intEnabledLhs.stream()
						.map(i -> StatementFactory.constructSingleAssignmentStatement(mIgnoreLoc, i,
								ExpressionFactory.createBooleanLiteral(mIgnoreLoc, newValue)))
						.collect(Collectors.toList());
		// Only the ISR enabled flag assignments are wrapped in an atomic block.
		// Existing statements of the masking function are kept as-is and the atomic block is appended.
		final var atomicAssignments = StatementFactory.constructAtomicStatement(mIgnoreLoc, assignmentStatements);
		final var newBlock = new ArrayList<>(Arrays.asList(block));
		newBlock.add(atomicAssignments);
		final var newBody = mProcedureManager.constructBody(mIgnoreLoc, new VariableDeclaration[0],
				newBlock.toArray(new Statement[0]), intEnableProcedure.getIdentifier());
		body.setBlock(newBody.getBlock());
		mProcedureManager.endProcedureScope(mCHandler);
	}

	private Map<Integer, Procedure> constructThreadProcedures(final List<InterruptServiceFunction> isrs) {
		final var result = new HashMap<Integer, Procedure>();

		mLogger.info(String.format("Translation of interrupt-driven program with realization %d: %s",
				mTranslationMode.getNum(), mTranslationMode.getDesc()));

		switch (mTranslationMode) {
		case ONE_THREAD_PER_ISR:
			for (final var isr : isrs) {
				result.put(getIrqNum(isr), constructOneThreadPerIsr(isr));
			}
			break;
		case ALL_ISR_IN_ONE_THREAD:
			final var allThreadProc = constructOneThreadForAllIsrs(isrs);
			for (final var isr : isrs) {
				result.put(getIrqNum(isr), allThreadProc);
			}
			break;
		case ONE_THREAD_PER_ISR_FORK_JOIN:
			for (final var isr : isrs) {
				result.put(getIrqNum(isr), constructOneThreadPerIsrForkJoin(isr));
			}
			break;
		default:
			throw new UnsupportedOperationException(String.format("Interrupt translation mode %d (%s) is not supported",
					mTranslationMode.getNum(), mTranslationMode.getDesc()));
		}

		return result;
	}

	// Realization 1
	private Procedure constructOneThreadPerIsr(final InterruptServiceFunction isr) {
		final int irqNum = getIrqNum(isr);
		final String procName = constructThreadName(irqNum, isr.getProcedure().getIdentifier());

		mLogger.info(String.format("Adding auxilliary ISR-thread function '%s' for IRQ '%s'", procName,
				isr.getIrqReference().getIrq().getName()));

		final var declaration = new Procedure(mIgnoreLoc, new Attribute[0], procName, new String[0], new VarList[0],
				new VarList[0], new Specification[0], null);

		mProcedureManager.beginCustomProcedure(mCHandler, mIgnoreLoc, procName, declaration);
		final ExpressionResultBuilder builder = new ExpressionResultBuilder();
		final var whileStmt = constructIsrWhileLoop(isr);
		builder.addStatement(whileStmt);
		final var body = mProcedureManager.constructBody(mIgnoreLoc,
				builder.getDeclarations().toArray(new VariableDeclaration[builder.getDeclarations().size()]),
				builder.getStatements().toArray(new Statement[builder.getStatements().size()]), procName);
		mProcedureManager.endCustomProcedure(mCHandler, procName);

		return new Procedure(mIgnoreLoc, new Attribute[0], procName, new String[0], new VarList[0], new VarList[0],
				null, body);
	}

	// Realization 2
	private Procedure constructOneThreadForAllIsrs(final List<InterruptServiceFunction> isrs) {
		final var procName = constructThreadName("all");

		mLogger.info(String.format("Adding auxilliary ISR-thread function '%s' for all IRQs", procName));

		final var declaration = new Procedure(mIgnoreLoc, new Attribute[0], procName, new String[0], new VarList[0],
				new VarList[0], new Specification[0], null);

		mProcedureManager.beginCustomProcedure(mCHandler, mIgnoreLoc, procName, declaration);
		final ExpressionResultBuilder builder = new ExpressionResultBuilder();
		final var nondetVarInfo = getHavocAuxVar(builder);
		final var whileStmt = constructAllIsrWhileLoop(isrs, nondetVarInfo);
		builder.addStatement(whileStmt);
		final var body = mProcedureManager.constructBody(mIgnoreLoc,
				builder.getDeclarations().toArray(new VariableDeclaration[builder.getDeclarations().size()]),
				builder.getStatements().toArray(new Statement[builder.getStatements().size()]), procName);
		mProcedureManager.endCustomProcedure(mCHandler, procName);

		return new Procedure(mIgnoreLoc, new Attribute[0], procName, new String[0], new VarList[0], new VarList[0],
				null, body);
	}

	// Realization 3
	private Procedure constructOneThreadPerIsrForkJoin(final InterruptServiceFunction isr) {
		final int irqNum = getIrqNum(isr);
		final String procName = constructThreadName(irqNum, isr.getProcedure().getIdentifier());

		mLogger.info(String.format("Adding auxilliary ISR-thread function '%s' for IRQ '%s' (fork-join)", procName,
				isr.getIrqReference().getIrq().getName()));

		final var declaration = new Procedure(mIgnoreLoc, new Attribute[0], procName, new String[0], new VarList[0],
				new VarList[0], new Specification[0], null);

		mProcedureManager.beginCustomProcedure(mCHandler, mIgnoreLoc, procName, declaration);
		final ExpressionResultBuilder builder = new ExpressionResultBuilder();
		final var whileStmt = constructForkJoinIsrWhileLoop(isr);
		builder.addStatement(whileStmt);
		final var body = mProcedureManager.constructBody(mIgnoreLoc,
				builder.getDeclarations().toArray(new VariableDeclaration[builder.getDeclarations().size()]),
				builder.getStatements().toArray(new Statement[builder.getStatements().size()]), procName);
		mProcedureManager.endCustomProcedure(mCHandler, procName);

		return new Procedure(mIgnoreLoc, new Attribute[0], procName, new String[0], new VarList[0], new VarList[0],
				null, body);
	}

	private AuxVarInfo getHavocAuxVar(final ExpressionResultBuilder builder) {
		final CPrimitive cType = new CPrimitive(CPrimitives.BOOL);
		final AuxVarInfo auxvarinfo = mAuxVarInfoBuilder.constructAuxVarInfo(mIgnoreLoc, cType, SFO.AUXVAR.NONDET);
		builder.addAuxVarWithDeclaration(auxvarinfo);
		builder.addStatements(getHavocBoolStatements(auxvarinfo));

		return auxvarinfo;
	}

	private List<Statement> getHavocBoolStatements(final AuxVarInfo auxvarinfo) {
		final CPrimitive cType = new CPrimitive(CPrimitives.BOOL);
		final var statements = new ArrayList<Statement>();
		statements.add(new HavocStatement(mIgnoreLoc, new VariableLHS[] { auxvarinfo.getLhs() }));

		final Expression isZero =
				ExpressionFactory.newBinaryExpression(mIgnoreLoc, Operator.COMPEQ, auxvarinfo.getExp(),
						mExpressionTranslation.constructLiteralForIntegerType(mIgnoreLoc, cType, BigInteger.ZERO));
		final Expression isOne = ExpressionFactory.newBinaryExpression(mIgnoreLoc, Operator.COMPEQ, auxvarinfo.getExp(),
				mExpressionTranslation.constructLiteralForIntegerType(mIgnoreLoc, cType, BigInteger.ONE));
		statements.add(new AssumeStatement(mIgnoreLoc, ExpressionFactory.or(mIgnoreLoc, List.of(isZero, isOne))));
		return statements;
	}

	private Statement constructIsrWhileLoop(final InterruptServiceFunction isr) {
		final int irqNum = getIrqNum(isr);
		final var enabledExpr = constructEnabledExpression(irqNum);
		final var ifStmt = getIfStatement(isr, enabledExpr);
		final var block = getIsrBlock(ifStmt, isr);
		final var alwaysTrue = ExpressionFactory.createBooleanLiteral(mIgnoreLoc, true);
		return new WhileStatement(mIgnoreLoc, alwaysTrue, new LoopInvariantSpecification[0], block);
	}

	private Statement constructForkJoinIsrWhileLoop(final InterruptServiceFunction isr) {
		final int irqNum = getIrqNum(isr);
		final var enabledExpr = constructEnabledExpression(irqNum);
		final var ifStmt = getIfStatement(isr, enabledExpr);
		final var block = getIsrBlock(ifStmt, isr);
		// This guard controls the thread's lifetime. Only the inner dispatch starts the ISR.
		return new WhileStatement(mIgnoreLoc, enabledExpr, new LoopInvariantSpecification[0], block);
	}

	private Statement constructAllIsrWhileLoop(final List<InterruptServiceFunction> isrs, final AuxVarInfo auxVarInfo) {
		final var atomicStatements = new ArrayList<Statement>();
		for (final var isr : isrs) {
			final var ifStatements = new ArrayList<Statement>();
			final var boolHavoc = getHavocBoolStatements(auxVarInfo);
			ifStatements.addAll(boolHavoc);
			final var enabledExpression = constructEnabledExpressionForRealization2(getIrqNum(isr), auxVarInfo);
			ifStatements.add(getIfStatement(isr, enabledExpression));
			final var block = getIsrBlock(ifStatements, isr);
			atomicStatements.addAll(block);
		}
		final var alwaysTrue = ExpressionFactory.createBooleanLiteral(mIgnoreLoc, true);
		return new WhileStatement(mIgnoreLoc, alwaysTrue, new LoopInvariantSpecification[0],
				atomicStatements.toArray(new Statement[0]));
	}

	private List<Statement> getIsrBlock(final List<Statement> ifStatements, final InterruptServiceFunction isr) {
		if (mAnnotateInterrupts) {
			return ifStatements;
		}

		return List.of(StatementFactory.constructAtomicStatement(mIgnoreLoc, ifStatements));
	}

	private Statement[] getIsrBlock(final Statement ifStatement, final InterruptServiceFunction isr) {
		if (mAnnotateInterrupts) {
			return new Statement[] { ifStatement };
		}

		return new Statement[] { StatementFactory.constructAtomicStatement(mIgnoreLoc, List.of(ifStatement)) };
	}

	private Statement getIfStatement(final InterruptServiceFunction isr, final Expression enabledExpr) {
		final var then = StatementFactory.constructCallStatement(mIgnoreLoc, false, new VariableLHS[0],
				isr.getProcedure().getIdentifier(), new Expression[0]);
		if (usesIcfgInterruptBoundaries()) {
			final var completion = new AssumeStatement(mIgnoreLoc,
					new NamedAttribute[] { new NamedAttribute(mIgnoreLoc, "isr_completion", new Expression[0]) },
					ExpressionFactory.createBooleanLiteral(mIgnoreLoc, true));
			new InterruptBoundary(InterruptBoundary.Kind.COMPLETION, isr).annotate(completion);
			final var dispatch = StatementFactory.constructIfStatement(mIgnoreLoc, enabledExpr,
					new Statement[] { then, completion }, new Statement[0]);
			new InterruptBoundary(InterruptBoundary.Kind.DISPATCH, isr).annotate(dispatch);
			return dispatch;
		}
		if (mAnnotateInterrupts) {
			mLogger.info("Add interrupt labels to call of function: " + isr.getProcedure().getIdentifier());
			final var ifStmt = StatementFactory.constructIfStatement(mIgnoreLoc, enabledExpr,
					labelIsrStatement(then, isr), new Statement[0]);
			new InterruptAnnotation(ISRLocation.ENTRY, isr).annotate(ifStmt);
			return ifStmt;
		}
		return StatementFactory.constructIfStatement(mIgnoreLoc, enabledExpr, new Statement[] { then },
				new Statement[0]);
	}

	private Statement[] labelIsrStatement(final Statement isrStatement, final InterruptServiceFunction isr) {
		final String irqNum = Integer.toString(getIrqNum(isr));
		final String irqName = getIrqName(isr);
		final var labelName = "~isr" + irqNum;
		final var isrNumAttribute = new NamedAttribute(mIgnoreLoc, irqNum, new Expression[0]);
		final var isrNameAttribute = new NamedAttribute(mIgnoreLoc, irqName, new Expression[0]);
		final var isrAttribute = new NamedAttribute(mIgnoreLoc, "isr_label", new Expression[0]);
		final var entryAttribute = new NamedAttribute(mIgnoreLoc, "entry", new Expression[0]);
		final var exitAttribute = new NamedAttribute(mIgnoreLoc, "exit", new Expression[0]);
		final var entryLabel = new Label(mIgnoreLoc, labelName + "Entry",
				new NamedAttribute[] { isrAttribute, entryAttribute, isrNumAttribute, isrNameAttribute });
		final var exitLabel = new Label(mIgnoreLoc, labelName + "Exit",
				new NamedAttribute[] { isrAttribute, exitAttribute, isrNumAttribute, isrNameAttribute });
		return new Statement[] { entryLabel, isrStatement, exitLabel };
	}

	private static String constructThreadName(final String identifier) {
		return "#isr_" + identifier + "_thread";
	}

	private static String constructThreadName(final int irqNum, final String procIdentifier) {
		return "#isr_" + irqNum + "_" + procIdentifier + "_thread";
	}

	private static int getIrqNum(final InterruptServiceFunction isr) {
		return isr.getIrqReference().getIrq().getNum();
	}

	private static String getIrqName(final InterruptServiceFunction isr) {
		return isr.getIrqReference().getIrq().getName();
	}

	/**
	 * Finds the IRQ number associated with the given thread procedure by looking up the procedure in
	 * {@link #mThreadProcedures}.
	 */
	private int findIrqNumForThread(final Procedure threadProc) {
		for (final Entry<Integer, Procedure> entry : mThreadProcedures.entrySet()) {
			if (java.util.Objects.equals(entry.getValue(), threadProc)) {
				return entry.getKey();
			}
		}
		throw new IllegalArgumentException("No IRQ number found for thread procedure " + threadProc.getIdentifier());
	}

	private boolean usesIcfgInterruptBoundaries() {
		return mAnnotateInterrupts && (mTranslationMode == InterruptTranslationMode.ONE_THREAD_PER_ISR
				|| mTranslationMode == InterruptTranslationMode.ONE_THREAD_PER_ISR_FORK_JOIN);
	}

	/** Records the ISR wrapper templates on the generated Boogie unit. */
	public void annotateInterruptWrappers(final Unit unit) {
		if (usesIcfgInterruptBoundaries() && mThreadProcedures != null) {
			final var wrappers = mThreadProcedures.values().stream().map(Procedure::getIdentifier)
					.collect(Collectors.toSet());
			new InterruptBoundary.Wrappers(wrappers).annotate(unit);
		}
	}

	private static String constructEnabledVarName(final int irqNum) {
		return InterruptBoundary.enabledVariable(irqNum);
	}

	private Expression constructEnabledExpression(final int irqNum) {
		return ExpressionFactory.constructIdentifierExpression(mIgnoreLoc, BoogieType.TYPE_BOOL,
				constructEnabledVarName(irqNum), DeclarationInformation.DECLARATIONINFO_GLOBAL);
	}

	private VariableLHS constructEnabledLhs(final int irqNum) {
		return ExpressionFactory.constructVariableLHS(mIgnoreLoc, BoogieType.TYPE_BOOL, constructEnabledVarName(irqNum),
				DeclarationInformation.DECLARATIONINFO_GLOBAL);
	}

	private VariableDeclaration constructEnabledDeclaration(final int irqNum) {
		final var varName = constructEnabledVarName(irqNum);
		final var astType = new PrimitiveType(mIgnoreLoc, "bool");
		return new VariableDeclaration(mIgnoreLoc, new Attribute[0],
				new VarList[] { new VarList(mIgnoreLoc, new String[] { varName }, astType) });
	}

	private Expression constructEnabledExpressionForRealization2(final int irqNum, final AuxVarInfo auxVarInfo) {
		final CPrimitive cType = new CPrimitive(CPrimitives.BOOL);
		final Expression isOne = ExpressionFactory.newBinaryExpression(mIgnoreLoc, Operator.COMPEQ, auxVarInfo.getExp(),
				mExpressionTranslation.constructLiteralForIntegerType(mIgnoreLoc, cType, BigInteger.ONE));
		return ExpressionFactory.and(mIgnoreLoc, List.of(constructEnabledExpression(irqNum), isOne));
	}

	public List<Statement> getAdditionalInitializations() {
		return mAdditionalInitializations;
	}
}
