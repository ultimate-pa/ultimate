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

import java.util.LinkedHashSet;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.eca.parser.EcaStatus;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.AtomicRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.CompositeRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.ContinuousUntilAction;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaAction;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaFile;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.EcaRule;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.ExternalEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.InternalEvent;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.RecurringUntilAction;

/**
 * Extract and store names used in the ECA rules categorizing them into action names, condition names, and event names.
 */
final class EcaBoogieUsageAnalysis extends BoogieVisitor {
	private final Set<String> mConditions = new LinkedHashSet<>();
	private final Set<String> mEvents = new LinkedHashSet<>();
	private final Set<String> mActions = new LinkedHashSet<>();

	static EcaBoogieUsageAnalysis analyze(final EcaFile file) {
		final EcaBoogieUsageAnalysis usage = new EcaBoogieUsageAnalysis();
		file.getRules().forEach(usage::rule);
		return usage;
	}

	Set<String> conditionNames() {
		return Set.copyOf(mConditions);
	}

	Set<String> eventNames() {
		return Set.copyOf(mEvents);
	}

	Set<String> actionNames() {
		return Set.copyOf(mActions);
	}

	private void rule(final EcaRule rule) {
		if (rule instanceof final CompositeRule composite) {
			for (final EcaRule child : composite.getChildRules()) {
				rule(child);
			}
			return;
		}
		final AtomicRule atomic = (AtomicRule) rule;
		event(atomic.getEvent());
		condition(atomic.getCondition());
		final EcaAction action = atomic.getAction();
		mActions.add(action.getActionId().getName());
		mEvents.add(action.getActionId().getName());
		if (action instanceof final ContinuousUntilAction until) {
			event(until.getUntilEvent());
		} else if (action instanceof final RecurringUntilAction until) {
			event(until.getUntilEvent());
		}
	}

	private void event(final EcaEvent event) {
		if (event instanceof final InternalEvent internal) {
			mEvents.add(internal.getActionId().getName());
		} else if (event instanceof final ExternalEvent external) {
			mEvents.add(external.getActionId().getName());
		}
	}

	private void condition(final Expression expression) {
		processExpression(expression);
	}

	@Override
	protected void visit(final IdentifierExpression expression) {
		if (!EcaStatus.isLiteral(expression.getIdentifier())) {
			mConditions.add(expression.getIdentifier());
		}
	}
}
