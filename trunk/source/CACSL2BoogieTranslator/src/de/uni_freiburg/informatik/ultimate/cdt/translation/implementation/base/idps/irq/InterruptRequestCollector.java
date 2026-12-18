/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE CACSL2BoogieTranslator plug-in.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is free software: you can redistribute it and/or modify it under the
 * terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3 of the
 * License, or (at your option) any later version.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is distributed in the hope that it will be useful, but WITHOUT ANY
 * WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License along with the ULTIMATE
 * CACSL2BoogieTranslator plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7: If you modify the ULTIMATE CACSL2BoogieTranslator plug-in,
 * or any covered work, by linking or combining it with Eclipse RCP (or a modified version of Eclipse RCP), containing
 * parts covered by the terms of the Eclipse Public License, the licensors of the ULTIMATE CACSL2BoogieTranslator
 * plug-in grant you additional permission to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.irq;

import java.util.List;

import de.uni_freiburg.informatik.ultimate.cdt.decorator.DecoratedUnit;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.FlatSymbolTable;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.LocationFactory;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.chandler.TypeSizes;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.exception.IncorrectSyntaxException;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.Contract;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptMasking;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptPriorityGet;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptPrioritySet;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptServiceRoutine;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.StringLiteral;

/** Collects interrupt declarations from ACSL contracts using the C symbols evaluated during the pre-run. */
public final class InterruptRequestCollector {

	private InterruptRequestCollector() {
		// Utility class
	}

	/**
	 * Collects named IRQs before translating any calls. The pre-run has already evaluated the C enum constants.
	 */
	public static InterruptRequestHandler collect(final List<DecoratedUnit> units,
			final FlatSymbolTable symbols, final TypeSizes typeSizes, final LocationFactory locationFactory) {
		final var handler = new InterruptRequestHandler();
		for (final var unit : units) {
			for (final var node : unit.getRootNode()) {
				if (!(node.getAcslNode() instanceof final Contract contract) || contract.getInterruptStmt() == null) {
					continue;
				}
				final var hook = node.getParent().getCNode();
				for (final var stmt : contract.getInterruptStmt()) {
					final var reference = switch (stmt) {
					case final InterruptServiceRoutine isr -> isr.getIdentifier();
					case final InterruptMasking masking -> masking.getIdentifier();
					case final InterruptPriorityGet get -> get.getIdentifier();
					case final InterruptPrioritySet set -> set.getIdentifier();
					};
					if (!(reference instanceof final StringLiteral identifier)) {
						continue;
					}
					final String name = identifier.getValue();
					final String cName = symbols.applyMultiparseRenaming(hook.getContainingFilename(), name);
					final var symbol = symbols.findCSymbol(hook, cName);
					if (symbol == null) {
						handler.register(name);
						continue;
					}
					final var loc = locationFactory.createACSLLocation(identifier);
					final var type = symbol.getCType().getUnderlyingType();
					final var value = type.isIntegerType()
							? typeSizes.extractIntegerValue(symbol.getConstantValue(), type) : null;
					if (value == null) {
						throw new IncorrectSyntaxException(loc, "Incorrect interrupt identifier: " + name);
					}
					if (!handler.register(name, value)) {
						throw new IncorrectSyntaxException(loc,
								"Conflicting interrupt identifier '" + name + "' for C value " + value);
					}
				}
			}
		}
		return handler;
	}
}
