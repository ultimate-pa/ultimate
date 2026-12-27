/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ECAToBoogie plug-in.
 *
 * The ULTIMATE ECAToBoogie plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ECAToBoogie plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ECAToBoogie plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ECAToBoogie plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ECAToBoogie plug-in grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.eca2boogie;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.ExpressionFactory;
import de.uni_freiburg.informatik.ultimate.boogie.StatementFactory;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression.Operator;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.boogie.typechecker.VariableInfo;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.eca.parser.EcaStatus;
import de.uni_freiburg.informatik.ultimate.eca2boogie.EcaBoogieSymbolTable.ActionStatus;

/** Lowers source status comparisons and generates updates to the two Boolean status bits. */
final class EcaBoogieStatusEncoding extends BoogieTransformer {
	private final EcaBoogieSymbolTable mSymbols;

	EcaBoogieStatusEncoding(final EcaBoogieSymbolTable symbols) {
		mSymbols = symbols;
	}

	void addInitialization(final EcaBoogieProcedureBuilder target) {
		for (final ActionStatus status : mSymbols.getActionStatuses()) {
			target.addStatement(assign(status, false, false, target.getLocation()));
		}
	}

	Statement assign(final ActionStatus status, final boolean active, final boolean done, final ILocation location) {
		return StatementFactory.constructAssignmentStatement(location,
				new VariableLHS[] { mSymbols.lhs(status.active(), location), mSymbols.lhs(status.done(), location) },
				new Expression[] { ExpressionFactory.createBooleanLiteral(location, active),
						ExpressionFactory.createBooleanLiteral(location, done) });
	}

	@Override
	protected Expression processExpression(final Expression expression) {
		if (expression instanceof final BinaryExpression binary
				&& (binary.getOperator() == Operator.COMPEQ || binary.getOperator() == Operator.COMPNEQ)
				&& binary.getLeft() instanceof final IdentifierExpression left
				&& binary.getRight() instanceof final IdentifierExpression right) {
			final ILocation location = EcaBoogieSymbolTable.sourceOrDefault(binary.getLocation());
			final Expression match = statusEquality(left.getIdentifier(), right.getIdentifier(), location);
			if (match != null) {
				return binary.getOperator() == Operator.COMPEQ ? match : not(match, location);
			}
		}
		return super.processExpression(expression);
	}

	private Expression statusEquality(final String left, final String right, final ILocation location) {
		final var leftStatus = mSymbols.lookupActionStatus(left);
		final var rightStatus = mSymbols.lookupActionStatus(right);
		if (leftStatus.isPresent() && rightStatus.isPresent()) {
			// Comparing two action names compares both properties. A literal selects a property below.
			final ActionStatus lhs = leftStatus.orElseThrow();
			final ActionStatus rhs = rightStatus.orElseThrow();
			return and(equal(lhs.active(), rhs.active(), location), equal(lhs.done(), rhs.done(), location), location);
		}
		if (leftStatus.isPresent() && EcaStatus.isLiteral(right)) {
			return matches(leftStatus.orElseThrow(), EcaStatus.valueOf(right), location);
		}
		if (rightStatus.isPresent() && EcaStatus.isLiteral(left)) {
			return matches(rightStatus.orElseThrow(), EcaStatus.valueOf(left), location);
		}
		if (EcaStatus.isLiteral(left) && EcaStatus.isLiteral(right)) {
			return ExpressionFactory.createBooleanLiteral(location, left.equals(right));
		}
		return null;
	}

	private Expression matches(final ActionStatus status, final EcaStatus literal, final ILocation location) {
		final Expression active = mSymbols.identifier(status.active(), location);
		final Expression done = mSymbols.identifier(status.done(), location);
		return switch (literal) {
		case ACTIVE -> active;
		case DONE -> done;
		case ACTIVE_DONE -> and(active, done, location);
		case PENDING -> and(not(active, location), not(done, location), location);
		};
	}

	private Expression equal(final VariableInfo left, final VariableInfo right, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, Operator.COMPEQ, mSymbols.identifier(left, location),
				mSymbols.identifier(right, location));
	}

	private static Expression and(final Expression left, final Expression right, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, Operator.LOGICAND, left, right);
	}

	private static Expression not(final Expression operand, final ILocation location) {
		return ExpressionFactory.constructUnaryExpression(location, UnaryExpression.Operator.LOGICNEG, operand);
	}
}
