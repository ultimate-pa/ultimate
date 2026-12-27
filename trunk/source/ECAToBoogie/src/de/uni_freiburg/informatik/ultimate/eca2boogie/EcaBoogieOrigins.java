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
import de.uni_freiburg.informatik.ultimate.boogie.annotation.BoogieSourceOrigin;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;

/** Fills in origins for generated statement trees while preserving more specific annotations. */
final class EcaBoogieOrigins extends BoogieTransformer {
	private final BoogieSourceOrigin mOrigin;

	private EcaBoogieOrigins(final BoogieSourceOrigin origin) {
		mOrigin = origin;
	}

	static void annotate(final BoogieSourceOrigin origin, final Iterable<Statement> statements) {
		final var annotator = new EcaBoogieOrigins(origin);
		statements.forEach(annotator::processStatement);
	}

	static void annotate(final BoogieSourceOrigin origin, final Procedure procedure) {
		final var annotator = new EcaBoogieOrigins(origin);
		origin.annotate(procedure);
		for (final var variable : procedure.getBody().getLocalVars()) {
			origin.annotate(variable);
		}
		for (final var statement : procedure.getBody().getBlock()) {
			annotator.processStatement(statement);
		}
	}

	@Override
	protected Statement processStatement(final Statement statement) {
		mOrigin.annotate(statement);
		return super.processStatement(statement);
	}
}
