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

package de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.library;

import java.math.BigInteger;
import java.util.Collection;
import java.util.List;

import org.eclipse.cdt.core.dom.ast.IASTFunctionCallExpression;
import org.eclipse.cdt.core.dom.ast.IASTInitializerClause;

import de.uni_freiburg.informatik.ultimate.boogie.DeclarationInformation;
import de.uni_freiburg.informatik.ultimate.boogie.ExpressionFactory;
import de.uni_freiburg.informatik.ultimate.boogie.StatementFactory;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression.Operator;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieType;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.IDispatcher;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.chandler.StaticObjectsHandler;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.chandler.TypeSizes;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.SetPriorityAnnotation;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.irq.InterruptRequestHandler;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.AuxVarInfoBuilder;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.c.CPrimitive;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.container.c.CPrimitive.CPrimitives;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.exception.UnsupportedSyntaxException;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.result.ExpressionResult;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.result.ExpressionResultBuilder;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.result.ExpressionResultTransformer;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.util.SFO.AUXVAR;
import de.uni_freiburg.informatik.ultimate.cdt.translation.interfaces.handler.ITypeHandler;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;

/** Models built-in C functions provided by Ultimate. */
public final class UltimateBuiltInFunctions implements ILibraryModel {
	private static final String PRIORITIES = "#priorities";
	private static final CPrimitive INT = new CPrimitive(CPrimitives.INT);

	private final FunctionModelHelper mHelper;
	private final ExpressionResultTransformer mExprResultTransformer;
	private final AuxVarInfoBuilder mAuxVarInfoBuilder;
	private final StaticObjectsHandler mStaticObjectsHandler;
	private final BoogieType mPrioritiesType;
	private final TypeSizes mTypeSizes;
	private final InterruptRequestHandler mIrqHandler;
	private boolean mDeclaredPriorities;

	public UltimateBuiltInFunctions(final FunctionModelHelper helper, final ExpressionResultTransformer transformer,
			final AuxVarInfoBuilder auxVarInfoBuilder, final StaticObjectsHandler staticObjectsHandler,
			final ITypeHandler typeHandler, final TypeSizes typeSizes, final InterruptRequestHandler irqHandler) {
		mHelper = helper;
		mExprResultTransformer = transformer;
		mAuxVarInfoBuilder = auxVarInfoBuilder;
		mStaticObjectsHandler = staticObjectsHandler;
		mTypeSizes = typeSizes;
		mIrqHandler = irqHandler;
		final BoogieType intType = typeHandler.getBoogieTypeForCType(INT);
		mPrioritiesType = BoogieType.createArrayType(0, new BoogieType[] { intType }, intType);
	}

	@Override
	public Collection<FunctionModel> getFunctionModels() {
		return List.of(new FunctionModel("__ULTIMATE_set_priority", this::handleSetPriority));
	}

	private ExpressionResult handleSetPriority(final IDispatcher main, final IASTFunctionCallExpression node,
			final ILocation loc, final String name) {
		final IASTInitializerClause[] arguments = node.getArguments();
		mHelper.checkArguments(loc, 2, name, arguments);
		final ExpressionResult irq = translateIntArgument(main, loc, arguments[0]);
		final ExpressionResult priority = translateIntArgument(main, loc, arguments[1]);
		final Expression priorityValue = priority.getLrValue().getValue();
		final BigInteger constantPriority = mTypeSizes.extractIntegerValue(priorityValue, INT);
		if (constantPriority == null) {
			throw new UnsupportedSyntaxException(loc, "Interrupt priority must fold to a constant integer");
		}

		final var builder = new ExpressionResultBuilder().addAllExceptLrValue(irq);
		Expression irqValue = mapIrqToIndex(loc, irq.getLrValue().getValue());
		final BigInteger constantIrqIndex = mTypeSizes.extractIntegerValue(irqValue, INT);
		if (!priority.getStatements().isEmpty()) {
			// Capture the IRQ before evaluating any side effects of the second argument.
			final var savedIrq = mAuxVarInfoBuilder.constructAuxVarInfo(loc, INT, AUXVAR.FUNCTION_ARGUMENT);
			builder.addAuxVarWithDeclaration(savedIrq);
			builder.addStatementAndAnnotateOverapprox(
					StatementFactory.constructSingleAssignmentStatement(loc, savedIrq.getLhs(), irqValue));
			irqValue = savedIrq.getExp();
		}
		builder.addAllExceptLrValue(priority);

		if (!mDeclaredPriorities) {
			final var array = new VarList(loc, new String[] { PRIORITIES }, mPrioritiesType.toASTType(loc));
			mStaticObjectsHandler.addGlobalVarDeclarationWithoutCDeclaration(
					new VariableDeclaration(loc, new Attribute[0], new VarList[] { array }));
			mDeclaredPriorities = true;
		}
		final var priorities = ExpressionFactory.constructVariableLHS(loc, mPrioritiesType, PRIORITIES,
				DeclarationInformation.DECLARATIONINFO_GLOBAL);
		final var element = ExpressionFactory.constructNestedArrayLHS(loc, priorities, new Expression[] { irqValue });
		final var assignment = StatementFactory.constructSingleAssignmentStatement(loc, element, priorityValue);
		new SetPriorityAnnotation(irqValue, constantPriority, constantIrqIndex).annotate(assignment);
		return builder.addStatementAndAnnotateOverapprox(assignment).build();
	}

	private ExpressionResult translateIntArgument(final IDispatcher main, final ILocation loc,
			final IASTInitializerClause argument) {
		final ExpressionResult value =
				mExprResultTransformer.transformDispatchDecaySwitchRexBoolToInt(main, loc, argument);
		return mExprResultTransformer.performImplicitConversion(value, INT, loc);
	}

	private Expression mapIrqToIndex(final ILocation loc, final Expression irqValue) {
		// During the pre-run the registry is not built yet. Programs with only symbolic ACSL IRQs
		// can continue to use numeric indices directly.
		if (mIrqHandler == null || mIrqHandler.getIrqsByCValue().isEmpty()) {
			return irqValue;
		}
		final var mapping = mIrqHandler.getIrqsByCValue();
		final BigInteger constantValue = mTypeSizes.extractIntegerValue(irqValue, INT);
		if (constantValue != null) {
			final var irq = mapping.get(constantValue);
			return constructIndexLiteral(loc, irq == null ? InterruptRequestHandler.UNKNOWN_IRQ_INDEX : irq.getNum());
		}
		Expression index = constructIndexLiteral(loc, InterruptRequestHandler.UNKNOWN_IRQ_INDEX);
		for (final var entry : mapping.entrySet()) {
			final var cValue = mTypeSizes.constructLiteralForIntegerType(loc, INT, entry.getKey());
			final var matches = ExpressionFactory.newBinaryExpression(loc, Operator.COMPEQ, irqValue, cValue);
			index = ExpressionFactory.constructIfThenElseExpression(loc, matches,
					constructIndexLiteral(loc, entry.getValue().getNum()), index);
		}
		return index;
	}

	private Expression constructIndexLiteral(final ILocation loc, final int index) {
		return mTypeSizes.constructLiteralForIntegerType(loc, INT, BigInteger.valueOf(index));
	}
}
