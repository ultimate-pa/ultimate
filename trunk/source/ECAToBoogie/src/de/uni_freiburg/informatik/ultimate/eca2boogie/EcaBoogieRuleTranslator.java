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

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Objects;

import de.uni_freiburg.informatik.ultimate.boogie.ExpressionFactory;
import de.uni_freiburg.informatik.ultimate.boogie.StatementFactory;
import de.uni_freiburg.informatik.ultimate.boogie.annotation.BoogieSourceOrigin;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ForkStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.JoinStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LoopInvariantSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.WhileStatement;
import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieType;
import de.uni_freiburg.informatik.ultimate.boogie.typechecker.VariableInfo;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.AtomicRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.CompositeRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaRule;

/**
 * Translates the parser's rule tree into parameterless procedures. The outermost sequence on a path repeats as a unit,
 * and each descendant executes once per invocation. Outside sequences, atomic rules remain persistent.
 */
public final class EcaBoogieRuleTranslator {
	private final EcaBoogieSymbolTable mSymbols;
	private final EcaBoogieEventEncoding mEvents;
	private final EcaBoogieStatusEncoding mStatuses;
	private final VariableInfo mTime;
	private int mNextRule;
	private int mNextThread = 1;

	public EcaBoogieRuleTranslator(final EcaBoogieSymbolTable symbols, final EcaBoogieEventEncoding events,
			final VariableInfo time) {
		mSymbols = Objects.requireNonNull(symbols);
		mEvents = Objects.requireNonNull(events);
		mStatuses = new EcaBoogieStatusEncoding(symbols);
		mTime = Objects.requireNonNull(time);
		if (!BoogieType.TYPE_INT.equals(time.getType()) || symbols.lookupGlobal(time.getName()).orElse(null) != time) {
			throw new IllegalArgumentException("The rule clock must be a registered global integer");
		}
	}

	/** Builds the rule procedures and returns one fork per top-level rule, to execute once after initialization. */
	public List<Statement> translateAndFork(final List<EcaRule> rules) {
		final List<Statement> forks = new ArrayList<>();
		for (final EcaRule rule : List.copyOf(rules)) {
			final String id = buildRule(rule, false);
			forks.add(new BoogieSourceOrigin(rule.getLocation(), id, "fork", null)
					.annotate(fork(id, EcaBoogieSymbolTable.sourceOrDefault(rule.getLocation()))));
		}
		return List.copyOf(forks);
	}

	private String buildRule(final EcaRule rule, final boolean inSequence) {
		final String id = "eca$rule$" + mNextRule++;
		mSymbols.registerRuleProcedure(rule, id);
		final ILocation location = EcaBoogieSymbolTable.sourceOrDefault(rule.getLocation());
		final EcaBoogieProcedureBuilder target = new EcaBoogieProcedureBuilder(id, mSymbols, location);
		switch (rule) {
		case final AtomicRule atomic -> buildAtomicRule(atomic, target, inSequence);
		case final CompositeRule composite -> {
			final boolean childrenInSequence =
					inSequence || composite.getRuleType() == CompositeRule.RuleType.SEQUENTIAL;
			final List<String> children = Arrays.stream(composite.getChildRules())
					.map(child -> buildRule(child, childrenInSequence)).toList();
			if (children.isEmpty()) {
				throw new IllegalArgumentException("A composite ECA rule must have children");
			}
			switch (composite.getRuleType()) {
			case SEQUENTIAL -> {
				final List<Statement> calls = children.stream()
						.map(child -> new BoogieSourceOrigin(rule.getLocation(), id, "sequenceCall", child)
								.annotate(call(child, location)))
						.toList();
				if (inSequence) {
					target.addStatements(calls);
				} else {
					target.addStatement(repeat(calls, location));
				}
			}
			case PARALLEL -> {
				final List<ForkStatement> forks =
						children.stream().map(child -> new BoogieSourceOrigin(rule.getLocation(), id, "fork", child)
								.annotate(fork(child, location))).toList();
				forks.forEach(target::addStatement);
				if (inSequence) {
					// Joining before returning permits reuse of the static thread IDs in the next iteration.
					for (final ForkStatement fork : forks) {
						target.addStatement(
								new BoogieSourceOrigin(rule.getLocation(), id, "join", fork.getProcedureName())
										.annotate(new JoinStatement(location, fork.getThreadID(), new VariableLHS[0])));
					}
				}
			}
			case ROR -> target.addStatement(choice(children, 0, location, rule.getLocation(), id));
			}
		}
		}
		EcaBoogieOrigins.annotate(new BoogieSourceOrigin(rule.getLocation(), id, "rule", null), target.build());
		return id;
	}

	private void buildAtomicRule(final AtomicRule rule, final EcaBoogieProcedureBuilder target,
			final boolean inSequence) {
		final ILocation location = target.getLocation();
		// Fresh locals cannot shadow globals referenced by the condition.
		final VariableInfo seen = target.createAuxiliary("eventSeen", BoogieType.TYPE_BOOL, location);
		final VariableInfo startTime = target.createAuxiliary("startTime", BoogieType.TYPE_INT, location);
		final VariableInfo conditionHolds = target.createAuxiliary("conditionHolds", BoogieType.TYPE_BOOL, location);
		final String id = target.getProcedureId();
		final List<Statement> iteration = new ArrayList<>();
		final var trigger = new BoogieSourceOrigin(rule.getEvent().getLocation(), id, "trigger", null);
		final var condition = new BoogieSourceOrigin(rule.getCondition().getLocation(), id, "condition", null);
		iteration
				.add(trigger.annotate(assign(seen, ExpressionFactory.createBooleanLiteral(location, false), location)));
		iteration.add(waitForEvent(rule, seen, startTime, conditionHolds, location, trigger, condition));
		final List<Statement> action =
				new EcaBoogieActionTranslator(mSymbols, mEvents, mTime).translate(rule.getAction(), startTime, target);
		EcaBoogieOrigins.annotate(new BoogieSourceOrigin(rule.getAction().getLocation(), id, "action", null), action);
		iteration.add(condition.annotate(StatementFactory.constructIfStatement(location,
				mSymbols.identifier(conditionHolds, location), action.toArray(Statement[]::new), new Statement[0])));
		if (inSequence) {
			target.addStatements(iteration);
		} else {
			target.addStatement(repeat(iteration, location));
		}
	}

	private Statement waitForEvent(final AtomicRule rule, final VariableInfo seen, final VariableInfo startTime,
			final VariableInfo conditionHolds, final ILocation location, final BoogieSourceOrigin trigger,
			final BoogieSourceOrigin condition) {
		final Statement observe = StatementFactory.constructIfStatement(location, mEvents.condition(rule.getEvent()),
				new Statement[] { assign(seen, ExpressionFactory.createBooleanLiteral(location, true), location),
						assign(startTime, mSymbols.identifier(mTime, location), location),
						condition.annotate(
								assign(conditionHolds, mStatuses.processExpression(rule.getCondition()), location)) },
				new Statement[0]);
		final Statement wait = loop(negate(mSymbols.identifier(seen, location), location),
				List.of(StatementFactory.constructAtomicStatement(location, List.of(observe))), location);
		EcaBoogieOrigins.annotate(trigger, List.of(wait));
		return wait;
	}

	private Statement choice(final List<String> children, final int index, final ILocation location,
			final ILocation source, final String id) {
		final String child = children.get(index);
		final Statement branch = new BoogieSourceOrigin(source, id, "choice", child).annotate(call(child, location));
		if (index == children.size() - 1) {
			return branch;
		}
		return new BoogieSourceOrigin(source, id, "choice", null).annotate(StatementFactory.constructIfStatement(
				location, ExpressionFactory.constructBooleanWildCardExpression(location), new Statement[] { branch },
				new Statement[] { choice(children, index + 1, location, source, id) }));
	}

	private Statement call(final String id, final ILocation location) {
		return StatementFactory.constructCallStatement(location, false, new VariableLHS[0], id, new Expression[0]);
	}

	private ForkStatement fork(final String id, final ILocation location) {
		return new ForkStatement(location,
				new Expression[] { ExpressionFactory.createIntegerLiteral(location, Integer.toString(mNextThread++)) },
				id, new Expression[0]);
	}

	private Statement assign(final VariableInfo variable, final Expression value, final ILocation location) {
		return StatementFactory.constructSingleAssignmentStatement(location, mSymbols.lhs(variable, location), value);
	}

	private static UnaryExpression negate(final Expression expression, final ILocation location) {
		// Retain an explicit negation for event-wait guards, including constant guards.
		return new UnaryExpression(location, BoogieType.TYPE_BOOL, UnaryExpression.Operator.LOGICNEG, expression);
	}

	private static WhileStatement loop(final Expression condition, final List<Statement> body,
			final ILocation location) {
		return new WhileStatement(location, condition, new LoopInvariantSpecification[0],
				body.toArray(Statement[]::new));
	}

	private static WhileStatement repeat(final List<Statement> body, final ILocation location) {
		return loop(ExpressionFactory.createBooleanLiteral(location, true), body, location);
	}
}
