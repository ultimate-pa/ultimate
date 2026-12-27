/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE BoogiePrinter plug-in.
 *
 * The ULTIMATE BoogiePrinter plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE BoogiePrinter plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE BoogiePrinter plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE BoogiePrinter plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE BoogiePrinter plug-in grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.boogie.printer;

import java.nio.file.Path;

import de.uni_freiburg.informatik.ultimate.core.model.results.IResultWithSeverity;

/** Reports the artifacts produced by a source-mapped Boogie print. */
public record BoogieSourceMapResult(Path boogieFile, Path mapFile, int mappingCount) implements IResultWithSeverity {
	@Override
	public String getPlugin() {
		return Activator.PLUGIN_ID;
	}

	@Override
	public Severity getSeverity() {
		return Severity.INFO;
	}

	@Override
	public String getShortDescription() {
		return "Boogie source map generated";
	}

	@Override
	public String getLongDescription() {
		return "Boogie file: " + boogieFile + System.lineSeparator() + "Source map (JSON): " + mapFile
				+ System.lineSeparator() + "Mappings: " + mappingCount;
	}
}
