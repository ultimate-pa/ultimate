/*
 * Copyright (C) 2025 Peter Ritter
 *
 * This file is part of the ULTIMATE LlvmirToBoogie plug-in.
 * It is used to monitor the parsing of LLVM IR files and to translate them into a Boogie AST.
 *
 * The ULTIMATE LlvmirToBoogie plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE LlvmirToBoogie plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE LlvmirToBoogie plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE LlvmirToBoogie plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE LlvmirToBoogie plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.instructions;

import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.declarations.ProcedureDeclarationBuilder.constructSpecFromIdentifier;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.declarations.VariableDeclarationBuilder.constructVarDecFromString;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.declarations.VariableDeclarationBuilder.constructVarDecFromTypeContext;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.ADDRESS_IDENTIFIER;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.MEMORY_IDENTIFIER;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.constructExpressionFromValue;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.constructSignedExpression;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.getBitLengthFromType;

import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayAccessExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssignmentStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression.Operator;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IfThenElseExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IntegerLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LeftHandSide;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.lib.llvmir.LLVMIRParser;
import de.uni_freiburg.informatik.ultimate.lib.llvmir.LlvmirLocation;
import de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.Result;
import de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.DataLayout;

/**
 * Builders for the Boogie statements of memory instructions of LLVM-IR (load, alloca and store).
 *
 * All methods only work on their parameters and do not access any state of the translation.
 */
public final class MemoryInstructionHandler {

	private MemoryInstructionHandler() {
		// utility class, not meant to be instantiated
	}

	/**
	 * Constructs the local variable and the assignment for a load instruction.
	 *
	 * The value at the address of the pointer is read from the memory. Values of type i1 are stored as 0 and 1, so they
	 * are converted back to a boolean.
	 *
	 * @param result
	 *            The result to which the local variable and the assignment are added.
	 * @param instructionType
	 *            The value instruction context from the LLVM IR parse tree.
	 * @param identifier
	 *            The identifier of the local variable that receives the result.
	 * @param location
	 *            The location in the source code where this instruction is defined.
	 */
	public static void handleLoadInst(final Result result, final LLVMIRParser.ValueInstructionContext instructionType,
			final String identifier, final LlvmirLocation location) {
		final LLVMIRParser.TypeContext variableType = instructionType.loadInst().type();
		result.addFuncLocalVar(constructVarDecFromTypeContext(variableType, identifier, location));
		Expression valueExpr = constructMemoryRead(
				constructExpressionFromValue(instructionType.loadInst().typeValue().value(),
						instructionType.loadInst().typeValue().firstClassType().concreteType(), location, false),
				location);

		if (variableType.getText().equals("i1")) {
			valueExpr = new BinaryExpression(location, Operator.COMPNEQ, valueExpr, new IntegerLiteral(location, "0"));
		}

		final AssignmentStatement assignment = new AssignmentStatement(location,
				new LeftHandSide[] { new VariableLHS(location, identifier) }, new Expression[] { valueExpr });
		result.addFuncBlock(assignment);
	}

	/**
	 * Constructs the local variable for an alloca instruction.
	 *
	 * The variable receives a new address in the memory.
	 *
	 * @param result
	 *            The result to which the local variable is added.
	 * @param instructionType
	 *            The value instruction context from the LLVM IR parse tree.
	 * @param identifier
	 *            The identifier of the local variable that receives the result.
	 * @param location
	 *            The location in the source code where this instruction is defined.
	 * @param dataLayout
	 *            The data layout that computes the sizes of the types.
	 */
	public static void handleAllocaInst(final Result result, final LLVMIRParser.ValueInstructionContext instructionType,
			final String identifier, final LlvmirLocation location, final DataLayout dataLayout) {
		result.addFuncLocalVar(constructVarDecFromString("int", identifier, location));
		final int size = dataLayout.getTypeSize(instructionType.allocaInst().type());
		addAllocationStatements(result, new IntegerLiteral(location, String.valueOf(size)), identifier, location);
	}

	/**
	 * Constructs the assignment for a store instruction.
	 *
	 * The value is written into the memory at the address of the pointer, and the memory is added to the modified
	 * global variables of the result. Values of type i1 are stored as 1 and 0.
	 *
	 * @param ctx
	 *            The parse tree context for the store instruction.
	 * @param location
	 *            The location in the source code where this instruction is defined.
	 * @return A Result object containing the AssignmentStatement.
	 */
	public static Result handleStoreInst(final LLVMIRParser.StoreInstContext ctx, final LlvmirLocation location) {
		final Result result = new Result();
		Expression valueExpr = constructExpressionFromValue(ctx.typeValue(0).value(),
				ctx.typeValue(0).firstClassType().concreteType(), location, false);

		if (ctx.typeValue(0).firstClassType().getText().equals("i1")) {
			valueExpr = new IfThenElseExpression(location, valueExpr, new IntegerLiteral(location, "1"),
					new IntegerLiteral(location, "0"));
		}

		final LeftHandSide lhs = constructMemoryWrite(constructExpressionFromValue(ctx.typeValue(1).value(),
				ctx.typeValue(1).firstClassType().concreteType(), location, false), location);
		result.addFuncModifiedGlobalVar(constructSpecFromIdentifier(MEMORY_IDENTIFIER, location));
		final AssignmentStatement assignment =
				new AssignmentStatement(location, new LeftHandSide[] { lhs }, new Expression[] { valueExpr });
		result.addFuncBlock(assignment);

		return result;
	}

	/**
	 * Constructs the local variable and the assignment for a getelementptr instruction.
	 * 
	 * The first index steps over whole elements of the given type. Every further index steps into the current type: for
	 * a struct it selects a field and adds its offset, for an array it steps over whole elements. Indices of arrays are
	 * interpreted as signed values.
	 * 
	 * @param result
	 *            The result to which the local variable and the assignment are added.
	 * @param instructionType
	 *            The value instruction context from the LLVM-IR parse tree.
	 * @param identifier
	 *            The identifier of the local variable that receives the address.
	 * @param location
	 *            The location in the source code where this instruction is defined.
	 * @param dataLayout
	 *            The data layout that computes the sizes of the types.
	 */
	public static void handleGetElementPtrInst(final Result result,
			final LLVMIRParser.ValueInstructionContext instructionType, final String identifier,
			final LlvmirLocation location, final DataLayout dataLayout) {
		final LLVMIRParser.GetElementPtrInstContext getElementPtrInst = instructionType.getElementPtrInst();
		result.addFuncLocalVar(constructVarDecFromString("int", identifier, location));
		final LLVMIRParser.TypeValueContext pointer = getElementPtrInst.typeValue(0);
		Expression addressExpr =
				constructExpressionFromValue(pointer.value(), pointer.firstClassType().concreteType(), location, false);

		LLVMIRParser.TypeContext currentType = getElementPtrInst.type();
		for (int i = 1; i < getElementPtrInst.typeValue().size(); i++) {
			final LLVMIRParser.TypeValueContext index = getElementPtrInst.typeValue(i);
			final LLVMIRParser.TypeContext resolved = dataLayout.resolveNamedType(currentType);
			final Expression offsetExpr;
			if (i > 1 && resolved.structType() != null) {
				final int fieldIndex = Integer.parseInt(index.value().getText());
				offsetExpr =
						new IntegerLiteral(location, String.valueOf(dataLayout.getFieldOffset(resolved, fieldIndex)));
				currentType = resolved.structType().type(fieldIndex);
			} else {
				if (i > 1) {
					currentType = resolved.arrayType().type();
				}
				final LLVMIRParser.ConcreteTypeContext indexType = index.firstClassType().concreteType();
				final Expression indexExpr = constructExpressionFromValue(index.value(), indexType, location, false);
				offsetExpr = new BinaryExpression(location, Operator.ARITHMUL,
						constructSignedExpression(indexExpr, getBitLengthFromType(indexType), location),
						new IntegerLiteral(location, String.valueOf(dataLayout.getTypeSize(currentType))));
			}
			addressExpr = new BinaryExpression(location, Operator.ARITHPLUS, addressExpr, offsetExpr);
		}

		result.addFuncBlock(new AssignmentStatement(location,
				new LeftHandSide[] { new VariableLHS(location, identifier) }, new Expression[] { addressExpr }));
	}

	/**
	 * Adds the statements for an allocation. The variable receives the next free address, which is advanced by the
	 * given size.
	 * 
	 * @param result
	 *            The result to which the statements are added.
	 * @param sizeExpr
	 *            The size of the allocated memory in bytes.
	 * @param identifier
	 *            The identifier of the variable that receives the address.
	 * @param location
	 *            The location in the source code where the instruction is defined.
	 */
	public static void addAllocationStatements(final Result result, final Expression sizeExpr, final String identifier,
			final LlvmirLocation location) {
		final AssignmentStatement resultAssignment =
				new AssignmentStatement(location, new LeftHandSide[] { new VariableLHS(location, identifier) },
						new Expression[] { new IdentifierExpression(location, ADDRESS_IDENTIFIER) });
		result.addFuncBlock(resultAssignment);

		final BinaryExpression newAddressExpr = new BinaryExpression(location, Operator.ARITHPLUS,
				new IdentifierExpression(location, ADDRESS_IDENTIFIER), sizeExpr);
		final AssignmentStatement addressAssignment =
				new AssignmentStatement(location, new LeftHandSide[] { new VariableLHS(location, ADDRESS_IDENTIFIER) },
						new Expression[] { newAddressExpr });
		result.addFuncBlock(addressAssignment);
		result.addFuncModifiedGlobalVar(constructSpecFromIdentifier(ADDRESS_IDENTIFIER, location));
	}

	/**
	 * Constructs the expression that reads the memory at the given adress.
	 * 
	 * @param addressExpr
	 *            The address that is read.
	 * @param location
	 *            The location in the source code where the instruction is defined.
	 * @return THe expression aux#memory[adress]
	 */
	private static Expression constructMemoryRead(final Expression addressExpr, final LlvmirLocation location) {
		return new ArrayAccessExpression(location, new IdentifierExpression(location, MEMORY_IDENTIFIER),
				new Expression[] { addressExpr });
	}

	/**
	 * Constructs the memory at the given adress as the target of an assignment.
	 * 
	 * @param addressExpr
	 *            The address that is written.
	 * @param location
	 *            The location in the source code where the instruction is defined.
	 * @return The left-hand side aux#memory[address]
	 */
	public static LeftHandSide constructMemoryWrite(final Expression addressExpr, final LlvmirLocation location) {
		return new ArrayLHS(location, new VariableLHS(location, MEMORY_IDENTIFIER), new Expression[] { addressExpr });
	}
}