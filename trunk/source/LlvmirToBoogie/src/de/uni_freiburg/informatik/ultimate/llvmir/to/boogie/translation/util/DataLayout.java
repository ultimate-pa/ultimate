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
package de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util;

import static de.uni_freiburg.informatik.ultimate.llvmir.to.boogie.translation.util.BoogieExpressionHelper.getBitLengthFromType;

import java.util.HashMap;
import java.util.List;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.lib.llvmir.LLVMIRParser;

/**
 * Computes the sizes, alignments and field offsets of LLVM-IR types in bytes.
 */
public final class DataLayout {

	private final Map<String, LLVMIRParser.TypeContext> mNamedTypes = new HashMap<>();

	/**
	 * Registers a named type, so that its size can be computed when the name is used.
	 *
	 * @param typeDef
	 *            The parse tree context for the type definition.
	 */
	public void addTypeDef(final LLVMIRParser.TypeDefContext typeDef) {
		mNamedTypes.put(typeDef.LocalIdent().getText(), typeDef.type());
	}

	/**
	 * Computes the size of a type in bytes, including the padding of structs.
	 *
	 * @param type
	 *            The type.
	 * @return The size in bytes.
	 * @throws AssertionError
	 *             if the size of the type cannot be computed yet.
	 */
	public int getTypeSize(final LLVMIRParser.TypeContext type) throws AssertionError {
		final LLVMIRParser.TypeContext resolved = resolveNamedType(type);
		if (resolved.intType() != null) {
			return getAlignment(resolved);
		} else if (resolved.opaquePointerType() != null) {
			return 8;
		} else if (resolved.arrayType() != null) {
			final int length = Integer.parseInt(resolved.arrayType().IntLit().getText());
			return length * getTypeSize(resolved.arrayType().type());
		} else if (resolved.structType() != null) {
			final List<LLVMIRParser.TypeContext> fields = resolved.structType().type();
			final int lastIndex = fields.size() - 1;
			final int end = getFieldOffset(resolved, lastIndex) + getTypeSize(fields.get(lastIndex));
			return alignTo(end, getAlignment(resolved));
		}
		throw new AssertionError("The size of the type " + type.getText() + " cannot be computed yet.");
	}

	/**
	 * Computes the alignment of a type in bytes: values of the type are stored at addresses divisible by it.
	 *
	 * @param type
	 *            The type.
	 * @return The alignment in bytes.
	 * @throws AssertionError
	 *             if the alignment of the type cannot be computed yet.
	 */
	public int getAlignment(final LLVMIRParser.TypeContext type) throws AssertionError {
		final LLVMIRParser.TypeContext resolved = resolveNamedType(type);
		if (resolved.intType() != null) {
			final int bytes = (getBitLengthFromType(resolved) + 7) / 8;
			int alignment = 1;
			while (alignment < bytes) {
				alignment *= 2;
			}
			return alignment;
		} else if (resolved.opaquePointerType() != null) {
			return 8;
		} else if (resolved.arrayType() != null) {
			return getAlignment(resolved.arrayType().type());
		} else if (resolved.structType() != null) {
			int alignment = 1;
			for (final LLVMIRParser.TypeContext field : resolved.structType().type()) {
				alignment = Math.max(alignment, getAlignment(field));
			}
			return alignment;
		}
		throw new AssertionError("The alignment of the type " + type.getText() + " cannot be computed yet.");
	}

	/**
	 * Computes the offset of a field of a struct in bytes, counted from the start of the struct.
	 *
	 * @param type
	 *            The struct type.
	 * @param fieldIndex
	 *            The index of the field, starting at 0.
	 * @return The offset in bytes.
	 */
	public int getFieldOffset(final LLVMIRParser.TypeContext type, final int fieldIndex) {
		final List<LLVMIRParser.TypeContext> fields = resolveNamedType(type).structType().type();
		int offset = 0;
		for (int i = 0; i < fieldIndex; i++) {
			offset = alignTo(offset, getAlignment(fields.get(i))) + getTypeSize(fields.get(i));
		}
		return alignTo(offset, getAlignment(fields.get(fieldIndex)));
	}

	/**
	 * Replaces a named type by its definition, other types are returned unchanged.
	 *
	 * @param type
	 *            The type.
	 * @return The definition of the named type, or the type itself.
	 */
	public  LLVMIRParser.TypeContext resolveNamedType(final LLVMIRParser.TypeContext type) {
		if (type.namedType() == null) {
			return type;
		}
		return mNamedTypes.get(type.namedType().LocalIdent().getText());
	}

	/**
	 * Rounds a value up to the next multiple of the alignment.
	 *
	 * @param value
	 *            The value.
	 * @param alignment
	 *            The alignment.
	 * @return The smallest multiple of the alignment that is not smaller than the value.
	 */
	private static int alignTo(final int value, final int alignment) {
		return (value + alignment - 1) / alignment * alignment;
	}
}