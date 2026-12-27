/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ECAParser plug-in.
 *
 * The ULTIMATE ECAParser plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ECAParser plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ECAParser plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ECAParser plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ECAParser plug-in grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.eca.parser;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BooleanLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IntegerLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.output.BoogiePrettyPrinter;
import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieType;
import de.uni_freiburg.informatik.ultimate.boogie.typechecker.ITypeErrorReporter;
import de.uni_freiburg.informatik.ultimate.boogie.typechecker.TypeCheckHelper;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.AtomicRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.BooleanDeclaration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.CompositeRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.ContinuousUntilAction;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.Declaration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaAction;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaFile;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EventDeclaration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.ExternalEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.ExternalEventDeclaration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.FalseEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.IntegerDeclaration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.InternalEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.InternalEventDeclaration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.RecurringUntilAction;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.TrueExternalEvent;

/**
 * A small type checker for the eca language which is applied on an EcaFile after parsing. Rejects Boogie-reserved and
 * duplicate declarations, checks that named events have the required internal or external kind and that actions refer
 * to declared internal events. Conditions must be Boolean: ordinary variables retain their declared types, internal
 * action names have type status, and external event names are forbidden. The four reserved status constants also have
 * type status. Boogie's type-checking helpers check the permitted expressions; event-occurrence flags are not condition
 * variables.
 */
public final class EcaTypeChecker {
	// Keep aligned with BoogiePLParser's Boogie.flex. Source identifiers are emitted unchanged into Boogie.
	private static final Set<String> BOOGIE_KEYWORDS = Set.of("type", "const", "function", "axiom", "var", "procedure",
			"implementation", "finite", "unique", "complete", "returns", "where", "free", "ensures", "requires",
			"modifies", "invariant", "assume", "assert", "havoc", "async", "call", "fork", "join", "if", "then", "else",
			"while", "break", "return", "goto", "atomic", "assign", "old", "forall", "exists", "bool", "int", "real",
			"false", "true");

	public record Diagnostic(ILocation location, String message) {
		@Override
		public String toString() {
			if (location == null) {
				return message;
			}
			return location.getFileName() + ":" + location.getStartLine() + ": " + message;
		}
	}

	private final Map<String, Declaration> mDeclarations = new HashMap<>();
	private final List<Diagnostic> mDiagnostics = new ArrayList<>();

	public List<Diagnostic> check(final EcaFile file) {
		Objects.requireNonNull(file);
		mDeclarations.clear();
		mDiagnostics.clear();
		for (final Declaration declaration : file.getDeclarations()) {
			// Store declarations in a symbol table and throw type error if there are duplicate declarations
			final String name = declaration.getName();
			if (EcaStatus.isLiteral(name)) {
				error(declaration.getLocation(), "Reserved status constant '" + name + "' cannot be declared");
			}
			if (BOOGIE_KEYWORDS.contains(name) || name.matches("bv(0|[1-9][0-9]*)")) {
				error(declaration.getLocation(), "Identifier '" + name
						+ "' is reserved by Boogie and cannot be used as an ECA declaration name");
			}
			final Declaration previous = mDeclarations.putIfAbsent(name, declaration);
			if (previous != null) {
				error(declaration.getLocation(), "Duplicate declaration of '" + name + "'");
			}
		}
		for (final EcaRule rule : file.getRules()) {
			// Check each rule
			checkRule(rule);
		}
		return List.copyOf(mDiagnostics);
	}

	private void checkRule(final EcaRule rule) {
		switch (rule) {
		case final CompositeRule composite -> {
			for (final EcaRule child : composite.getChildRules()) {
				// If all child rules are correctly typed, the composite rule is correctly typed
				checkRule(child);
			}
		}
		case final AtomicRule atomic -> {
			// In atomic rules event, condition, and action must be correctly typed
			checkEvent(atomic.getEvent(), false);
			checkAction(atomic.getAction());
			final BoogieType conditionType = typeOf(atomic.getCondition());
			if (!BoogieType.TYPE_ERROR.equals(conditionType) && !BoogieType.TYPE_BOOL.equals(conditionType)) {
				// Conditions must be boolean expressions
				error(atomic.getCondition().getLocation(),
						"Condition '" + BoogiePrettyPrinter.print(atomic.getCondition())
								+ "' must have Boolean type, but has type " + conditionType);
			}
		}
		}
	}

	private void checkAction(final EcaAction action) {
		final String name = action.getActionId().getName();
		if (!(mDeclarations.get(name) instanceof InternalEventDeclaration)) {
			// Actions must be internal events
			error(action.getActionId().getLocation(), "Action '" + name + "' must name a declared internal event");
		}
		if (action instanceof final ContinuousUntilAction continuous) {
			checkEvent(continuous.getUntilEvent(), true);
		} else if (action instanceof final RecurringUntilAction recurring) {
			checkEvent(recurring.getUntilEvent(), true);
		}
	}

	private void checkEvent(final EcaEvent event, final boolean terminationEvent) {
		if (event instanceof final InternalEvent internal) {
			checkNamedEvent(internal.getActionId().getName(), InternalEventDeclaration.class, event.getLocation());
		} else if (event instanceof final ExternalEvent external) {
			checkNamedEvent(external.getActionId().getName(), ExternalEventDeclaration.class, event.getLocation());
		} else if (event instanceof FalseEvent && !terminationEvent) {
			// False events are only permitted in until to model non-terminating continuous actions
			error(event.getLocation(), "false is only permitted as an until event");
		} else if (!(event instanceof TrueExternalEvent) && !(event instanceof FalseEvent)) {
			error(event.getLocation(), "Unsupported ECA event");
		}
	}

	private void checkNamedEvent(final String name, final Class<? extends EventDeclaration> expectedKind,
			final ILocation location) {
		final Declaration declaration = mDeclarations.get(name);
		if (!expectedKind.isInstance(declaration)) {
			final String kind = expectedKind == InternalEventDeclaration.class ? "intern" : "extern";
			error(location, "Event '" + name + "' must be declared " + kind);
		}
	}

	private BoogieType typeOf(final Expression expression) {
		final BoogieType type;
		switch (expression) {
		case final IntegerLiteral ignored -> type = BoogieType.TYPE_INT;
		case final BooleanLiteral ignored -> type = BoogieType.TYPE_BOOL;
		case final IdentifierExpression identifier -> type = typeOfIdentifier(identifier);
		case final UnaryExpression unary -> type = typeOfUnary(unary);
		case final BinaryExpression binary -> type = typeOfBinary(binary);
		default -> {
			error(expression.getLocation(), "Expression form is not allowed in ECA conditions");
			type = BoogieType.TYPE_ERROR;
		}
		}
		expression.setType(type);
		return type;
	}

	private BoogieType typeOfIdentifier(final IdentifierExpression identifier) {
		final String name = identifier.getIdentifier();
		if (EcaStatus.isLiteral(name)) {
			return EcaStatus.TYPE;
		}
		return switch (mDeclarations.get(name)) {
		case final IntegerDeclaration ignored -> BoogieType.TYPE_INT;
		case final BooleanDeclaration ignored -> BoogieType.TYPE_BOOL;
		case final InternalEventDeclaration ignored -> EcaStatus.TYPE;
		case final ExternalEventDeclaration ignored -> {
			error(identifier.getLocation(), "External event '" + name
					+ "' is not allowed in conditions; only internal action names have a status");
			yield BoogieType.TYPE_ERROR;
		}
		case null -> {
			error(identifier.getLocation(), "Undeclared identifier '" + name + "' in condition");
			yield BoogieType.TYPE_ERROR;
		}
		default -> {
			error(identifier.getLocation(), "Identifier '" + name + "' cannot be used in a condition");
			yield BoogieType.TYPE_ERROR;
		}
		};
	}

	private BoogieType typeOfUnary(final UnaryExpression unary) {
		final BoogieType operandType = typeOf(unary.getExpr());
		if (unary.getOperator() != UnaryExpression.Operator.LOGICNEG) {
			// Negation is the only unary operator
			error(unary.getLocation(), "Unary operator is not allowed in ECA conditions");
			return BoogieType.TYPE_ERROR;
		}
		final int previousErrors = mDiagnostics.size();
		final BoogieType result = TypeCheckHelper.typeCheckUnaryExpression(unary.getOperator(), operandType,
				reporter(unary, operandType));
		return BoogieType.TYPE_ERROR.equals(operandType) || mDiagnostics.size() != previousErrors
				? BoogieType.TYPE_ERROR
				: result;
	}

	private BoogieType typeOfBinary(final BinaryExpression binary) {
		final BoogieType leftType = typeOf(binary.getLeft());
		final BoogieType rightType = typeOf(binary.getRight());
		if (!isAllowedBinOp(binary.getOperator())) {
			error(binary.getLocation(), "Binary operator is not allowed in ECA conditions");
			return BoogieType.TYPE_ERROR;
		}
		if (binary.getOperator() == BinaryExpression.Operator.ARITHMUL && !(binary.getLeft() instanceof IntegerLiteral)
				&& !(binary.getRight() instanceof IntegerLiteral)) {
			// One side of the multiplication must be an integer constant
			error(binary.getLocation(), "Multiplication requires an integer literal operand");
			return BoogieType.TYPE_ERROR;
		}
		final int previousErrors = mDiagnostics.size();
		final BoogieType result = TypeCheckHelper.typeCheckBinaryExpression(binary.getOperator(), leftType, rightType,
				reporter(binary, leftType, rightType));
		return BoogieType.TYPE_ERROR.equals(leftType) || BoogieType.TYPE_ERROR.equals(rightType)
				|| mDiagnostics.size() != previousErrors ? BoogieType.TYPE_ERROR : result;
	}

	private static boolean isAllowedBinOp(final BinaryExpression.Operator operator) {
		return switch (operator) {
		case LOGICIMPLIES, LOGICAND, LOGICOR, COMPLT, COMPGT, COMPLEQ, COMPGEQ, COMPEQ, COMPNEQ, ARITHPLUS, ARITHMINUS,
				ARITHMUL -> true;
		default -> false;
		};
	}

	private ITypeErrorReporter<String> reporter(final UnaryExpression unary, final BoogieType operandType) {
		return ignored -> error(unary.getLocation(),
				"Operator '!' requires a Boolean operand in '" + BoogiePrettyPrinter.print(unary) + "', but '"
						+ BoogiePrettyPrinter.print(unary.getExpr()) + "' has type " + operandType);
	}

	private ITypeErrorReporter<String> reporter(final BinaryExpression binary, final BoogieType leftType,
			final BoogieType rightType) {
		return ignored -> {
			final String operator;
			final String requiredTypes;
			switch (binary.getOperator()) {
			case ARITHPLUS -> {
				operator = "+";
				requiredTypes = "integer operands";
			}
			case ARITHMINUS -> {
				operator = "-";
				requiredTypes = "integer operands";
			}
			case ARITHMUL -> {
				operator = "*";
				requiredTypes = "integer operands";
			}
			case COMPLT -> {
				operator = "<";
				requiredTypes = "integer operands";
			}
			case COMPGT -> {
				operator = ">";
				requiredTypes = "integer operands";
			}
			case COMPLEQ -> {
				operator = "<=";
				requiredTypes = "integer operands";
			}
			case COMPGEQ -> {
				operator = ">=";
				requiredTypes = "integer operands";
			}
			case LOGICAND -> {
				operator = "&&";
				requiredTypes = "Boolean operands";
			}
			case LOGICOR -> {
				operator = "||";
				requiredTypes = "Boolean operands";
			}
			case LOGICIMPLIES -> {
				operator = "==>";
				requiredTypes = "Boolean operands";
			}
			case COMPEQ -> {
				operator = "==";
				requiredTypes = "operands of the same type (both integer, both Boolean, or both status)";
			}
			case COMPNEQ -> {
				operator = "!=";
				requiredTypes = "operands of the same type (both integer, both Boolean, or both status)";
			}
			default -> throw new IllegalStateException("Unexpected ECA operator: " + binary.getOperator());
			}
			error(binary.getLocation(), "Operator '" + operator + "' requires " + requiredTypes + " in '"
					+ BoogiePrettyPrinter.print(binary) + "', but left operand '"
					+ BoogiePrettyPrinter.print(binary.getLeft()) + "' has type " + leftType + " and right operand '"
					+ BoogiePrettyPrinter.print(binary.getRight()) + "' has type " + rightType);
		};
	}

	private void error(final ILocation location, final String message) {
		mDiagnostics.add(new Diagnostic(location, message));
	}
}
