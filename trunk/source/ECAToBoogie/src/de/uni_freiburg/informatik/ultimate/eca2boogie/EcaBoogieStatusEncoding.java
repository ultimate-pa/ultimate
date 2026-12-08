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
		return ExpressionFactory.newBinaryExpression(location, Operator.COMPEQ,
				mSymbols.identifier(left, location), mSymbols.identifier(right, location));
	}

	private static Expression and(final Expression left, final Expression right, final ILocation location) {
		return ExpressionFactory.newBinaryExpression(location, Operator.LOGICAND, left, right);
	}

	private static Expression not(final Expression operand, final ILocation location) {
		return ExpressionFactory.constructUnaryExpression(location, UnaryExpression.Operator.LOGICNEG, operand);
	}
}
