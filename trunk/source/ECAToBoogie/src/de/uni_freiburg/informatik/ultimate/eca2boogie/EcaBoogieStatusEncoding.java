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
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression.Operator;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.eca.parser.EcaStatus;
import de.uni_freiburg.informatik.ultimate.eca2boogie.EcaBoogieSymbolTable.ActionStatus;

/** Encodes action status as a count of active invocations and a Boolean completion flag. */
final class EcaBoogieStatusEncoding extends BoogieTransformer {
	private final EcaBoogieSymbolTable mSymbols;

	EcaBoogieStatusEncoding(final EcaBoogieSymbolTable symbols) {
		mSymbols = symbols;
	}

	void addInitialization(final EcaBoogieProcedureBuilder target) {
		final ILocation location = target.getLocation();
		for (final ActionStatus status : mSymbols.getActionStatuses()) {
			target.addStatement(assign(status, ExpressionFactory.createIntegerLiteral(location, "0"), false, location));
		}
	}

	Statement activate(final ActionStatus status, final ILocation location) {
		return StatementFactory.constructSingleAssignmentStatement(location, mSymbols.lhs(status.active(), location),
				changeCount(status, Operator.ARITHPLUS, location));
	}

	Statement complete(final ActionStatus status, final ILocation location) {
		return assign(status, changeCount(status, Operator.ARITHMINUS, location), true, location);
	}

	private Expression changeCount(final ActionStatus status, final Operator operator, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, operator, mSymbols.identifier(status.active(), location),
				ExpressionFactory.createIntegerLiteral(location, "1"));
	}

	private Statement assign(final ActionStatus status, final Expression count, final boolean done,
			final ILocation location) {
		return StatementFactory.constructAssignmentStatement(location,
				new VariableLHS[] { mSymbols.lhs(status.active(), location), mSymbols.lhs(status.done(), location) },
				new Expression[] { count, ExpressionFactory.createBooleanLiteral(location, done) });
	}

	@Override
	protected Expression processExpression(final Expression expression) {
		if (expression instanceof final BinaryExpression binary
				&& (binary.getOperator() == Operator.COMPEQ || binary.getOperator() == Operator.COMPNEQ)
				&& binary.getLeft() instanceof final IdentifierExpression left
				&& binary.getRight() instanceof final IdentifierExpression right) {
			final ILocation location = EcaBoogieSymbolTable.sourceOrDefault(binary.getLocation());
			final Expression match = statusComparison(left.getIdentifier(), right.getIdentifier(),
					binary.getOperator() == Operator.COMPNEQ, location);
			if (match != null) {
				return match;
			}
		}
		return super.processExpression(expression);
	}

	private Expression statusComparison(final String left, final String right, final boolean negated,
			final ILocation location) {
		final var leftStatus = mSymbols.lookupActionStatus(left);
		final var rightStatus = mSymbols.lookupActionStatus(right);
		if (leftStatus.isPresent() && rightStatus.isPresent()) {
			// Comparing two action names compares both properties. A literal selects a property below.
			final ActionStatus lhs = leftStatus.orElseThrow();
			final ActionStatus rhs = rightStatus.orElseThrow();
			final Expression sameActivity = ExpressionFactory.newBinaryExpression(location, Operator.COMPEQ,
					testCount(lhs, Operator.COMPGT, location), testCount(rhs, Operator.COMPGT, location));
			final Expression sameCompletion = ExpressionFactory.newBinaryExpression(location, Operator.COMPEQ,
					mSymbols.identifier(lhs.done(), location), mSymbols.identifier(rhs.done(), location));
			final Expression match = and(sameActivity, sameCompletion, location);
			return negated ? not(match, location) : match;
		}
		if (leftStatus.isPresent() && EcaStatus.isLiteral(right)) {
			return matches(leftStatus.orElseThrow(), EcaStatus.valueOf(right), negated, location);
		}
		if (rightStatus.isPresent() && EcaStatus.isLiteral(left)) {
			return matches(rightStatus.orElseThrow(), EcaStatus.valueOf(left), negated, location);
		}
		if (EcaStatus.isLiteral(left) && EcaStatus.isLiteral(right)) {
			return ExpressionFactory.createBooleanLiteral(location, left.equals(right) != negated);
		}
		return null;
	}

	private Expression matches(final ActionStatus status, final EcaStatus literal, final boolean negated,
			final ILocation location) {
		final Expression active = testCount(status, Operator.COMPGT, location);
		final Expression inactive = testCount(status, Operator.COMPEQ, location);
		final Expression done = mSymbols.identifier(status.done(), location);
		return switch (literal) {
		case ACTIVE -> negated ? inactive : active;
		case DONE -> negated ? not(done, location) : done;
		case ACTIVE_DONE -> negated ? or(inactive, not(done, location), location) : and(active, done, location);
		case PENDING -> negated ? or(active, done, location) : and(inactive, not(done, location), location);
		};
	}

	private Expression testCount(final ActionStatus status, final Operator operator, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, operator, mSymbols.identifier(status.active(), location),
				ExpressionFactory.createIntegerLiteral(location, "0"));
	}

	private static Expression and(final Expression left, final Expression right, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, Operator.LOGICAND, left, right);
	}

	private static Expression or(final Expression left, final Expression right, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, Operator.LOGICOR, left, right);
	}

	private static Expression not(final Expression operand, final ILocation location) {
		return ExpressionFactory.constructUnaryExpression(location, UnaryExpression.Operator.LOGICNEG, operand);
	}
}
