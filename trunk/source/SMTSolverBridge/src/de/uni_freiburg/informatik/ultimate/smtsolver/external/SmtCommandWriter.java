/*
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 * Copyright (C) 2026 LMU Munich
 *
 * This file is part of the ULTIMATE SMTSolverBridge.
 *
 * The ULTIMATE SMTSolverBridge is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SMTSolverBridge is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SMTSolverBridge. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SMTSolverBridge, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SMTSolverBridge grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.smtsolver.external;

import java.io.IOException;

import de.uni_freiburg.informatik.ultimate.logic.FormulaLet;
import de.uni_freiburg.informatik.ultimate.logic.PrintTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Writes one SMT-LIB command, without the line break after it. {@link Executor#input(SmtCommandWriter)} streams the
 * command into the solver, so that a command with a large term is never built as a {@link String}; a {@link String}
 * could not even hold the command for a term whose text is longer than 2^31 characters.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
@FunctionalInterface
public interface SmtCommandWriter {

	/**
	 * Writes the command.
	 *
	 * @param out
	 *            where the command goes
	 * @param printer
	 *            prints the terms and sorts of the command
	 * @throws IOException
	 *             if {@code out} throws one
	 */
	void write(Appendable out, PrintTerm printer) throws IOException;

	/**
	 * Writes {@code term} with lets for the subterms that occur more than once, as {@link Term#toString()} does.
	 */
	static void appendLetted(final Appendable out, final PrintTerm printer, final Term term) throws IOException {
		append(out, printer, new FormulaLet().let(term));
	}

	/**
	 * Writes {@code term} as it is, as {@link Term#toStringDirect()} does.
	 */
	static void append(final Appendable out, final PrintTerm printer, final Term term) throws IOException {
		try {
			printer.append(out, term);
		} catch (final RuntimeException e) {
			// PrintTerm wraps the IOException of its Appendable
			if (e.getCause() instanceof IOException) {
				throw (IOException) e.getCause();
			}
			throw e;
		}
	}

	/**
	 * @return the command as Ultimate prints it
	 */
	static String toString(final SmtCommandWriter command) {
		final StringBuilder sb = new StringBuilder();
		try {
			command.write(sb, new PrintTerm());
		} catch (final IOException e) {
			throw new AssertionError("a StringBuilder does not throw IOExceptions", e);
		}
		return sb.toString();
	}
}
