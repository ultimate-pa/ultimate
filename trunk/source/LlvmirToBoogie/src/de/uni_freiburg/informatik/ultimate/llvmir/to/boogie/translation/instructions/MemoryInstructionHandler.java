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
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.getTypeSize;
import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.unifyIdentifier;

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
	 * If the pointer is a local variable, the value at its address is read from the memory. Global integer variables
	 * are still read directly.
	 *
	 * @param result
	 *            The result to which the local variable and the assignment are added.
	 * @param instructionType
	 *            The value instruction context from the LLVM IR parse tree.
	 * @param identifier
	 *            The identifier of the local variable that receives the result.
	 * @param location
	 *            The location in the source code where this instruction is defined.
	 * @throws AssertionError
	 *             if the loaded value is not a variable.
	 */
	public static void handleLoadInst(final Result result, final LLVMIRParser.ValueInstructionContext instructionType,
			final String identifier, final LlvmirLocation location) {
		final LLVMIRParser.TypeContext variableType = instructionType.loadInst().type();
		result.addFuncLocalVar(constructVarDecFromTypeContext(variableType, identifier, location));
		Expression valueExpr;

		if (instructionType.loadInst().typeValue().value().LocalIdent() != null) {
			valueExpr = constructMemoryRead(
					constructExpressionFromValue(instructionType.loadInst().typeValue().value(),
							instructionType.loadInst().typeValue().firstClassType().concreteType(), location, false),
					location);
			if (variableType.getText().equals("i1")) {
				valueExpr =
						new BinaryExpression(location, Operator.COMPNEQ, valueExpr, new IntegerLiteral(location, "0"));
			}
		} else if (instructionType.loadInst().typeValue().value().constant() != null) {
			valueExpr = new IdentifierExpression(location,
					unifyIdentifier(instructionType.loadInst().typeValue().value().constant().GlobalIdent().getText()));
		} else {
			throw new AssertionError("Something went wrong while parsing the load instruction.");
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
	 */
	public static void handleAllocaInst(final Result result, final LLVMIRParser.ValueInstructionContext instructionType,
			final String identifier, final LlvmirLocation location) {
		result.addFuncLocalVar(constructVarDecFromString("int", identifier, location));
		final int size = getTypeSize(instructionType.allocaInst().type());
		addAllocationStatements(result, new IntegerLiteral(location, String.valueOf(size)), identifier, location);
	}

	/**
	 * Constructs the assignment for a store instruction.
	 *
	 * If the pointer is a local variable, the value is written to the memory at its address and the memory is added to
	 * the modified global variables of the result. Global integer variables are still assigned directly and added to
	 * the modified global variables of the result.
	 *
	 * @param ctx
	 *            The parse tree context for the store instruction.
	 * @param location
	 *            The location in the source code where this instruction is defined.
	 * @return A Result object containing the AssignmentStatement.
	 * @throws AssertionError
	 *             if the target of the store instruction is not a variable.
	 */
	public static Result handleStoreInst(final LLVMIRParser.StoreInstContext ctx, final LlvmirLocation location) {
		final Result result = new Result();
		Expression valueExpr = constructExpressionFromValue(ctx.typeValue(0).value(),
				ctx.typeValue(0).firstClassType().concreteType(), location, false);
		final LeftHandSide lhs;

		if (ctx.typeValue(1).value().LocalIdent() != null) {
			lhs = constructMemoryWrite(constructExpressionFromValue(ctx.typeValue(1).value(),
					ctx.typeValue(1).firstClassType().concreteType(), location, false), location);
			if (ctx.typeValue(0).firstClassType().getText().equals("i1")) {
				valueExpr = new IfThenElseExpression(location, valueExpr, new IntegerLiteral(location, "1"),
						new IntegerLiteral(location, "0"));
			}
			result.addFuncModifiedGlobalVar(constructSpecFromIdentifier(MEMORY_IDENTIFIER, location));
		} else if (ctx.typeValue(1).value().constant() != null) {
			final String identifier = unifyIdentifier(ctx.typeValue(1).value().constant().GlobalIdent().getText());
			lhs = new VariableLHS(location, identifier);
			result.addFuncModifiedGlobalVar(constructSpecFromIdentifier(identifier, location));
		} else {
			throw new AssertionError("Something went wrong while parsing the store instruction:");
		}

		final AssignmentStatement assignment =
				new AssignmentStatement(location, new LeftHandSide[] { lhs }, new Expression[] { valueExpr });
		result.addFuncBlock(assignment);

		return result;
	}

	/**
	 * Adds the statements for an allocation. The variables receives the next free address, which is advanced by the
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
	private static LeftHandSide constructMemoryWrite(final Expression addressExpr, final LlvmirLocation location) {
		return new ArrayLHS(location, new VariableLHS(location, MEMORY_IDENTIFIER), new Expression[] { addressExpr });
	}
}