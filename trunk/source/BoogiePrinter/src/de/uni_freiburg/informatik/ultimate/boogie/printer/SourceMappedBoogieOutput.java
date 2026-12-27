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

import java.io.FilterWriter;
import java.io.IOException;
import java.io.PrintWriter;
import java.io.Writer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;

import de.uni_freiburg.informatik.ultimate.boogie.annotation.BoogieSourceOrigin;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.output.BoogieOutput;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;

/** Prints the usual Boogie text and records the lines actually emitted for each annotated node. */
final class SourceMappedBoogieOutput extends BoogieOutput {
	private record Mapping(int startLine, int endLine, BoogieSourceOrigin origin) {
	}

	private final LineWriter mLines;
	private final List<Mapping> mMappings = new ArrayList<>();

	SourceMappedBoogieOutput(final Writer output) {
		this(new LineWriter(output));
	}

	private SourceMappedBoogieOutput(final LineWriter output) {
		super(new PrintWriter(output));
		mLines = output;
	}

	@Override
	public void printStatement(final Statement statement, final String indent) {
		final int start = mLines.mLine;
		super.printStatement(statement, indent);
		record(statement, start);
	}

	@Override
	public void printProcedure(final Procedure procedure) {
		final int start = mLines.mLine;
		super.printProcedure(procedure);
		record(procedure, start);
	}

	@Override
	public void printVariableDeclaration(final VariableDeclaration declaration, final String indent) {
		final int start = mLines.mLine;
		super.printVariableDeclaration(declaration, indent);
		record(declaration, start);
	}

	private void record(final BoogieASTNode node, final int startLine) {
		final var origin = BoogieSourceOrigin.getAnnotation(node);
		if (origin != null && mLines.mLastContentLine >= startLine) {
			mMappings.add(new Mapping(startLine, mLines.mLastContentLine, origin));
		}
	}

	/** Ranges are one-based and inclusive. On overlap, consumers should select the smallest containing range. */
	BoogieSourceMapResult writeMap(final Path boogieFile, final ILocation source) throws IOException {
		if (mWriter.checkError()) {
			throw new IOException("Could not write " + boogieFile);
		}
		final Path mapFile = boogieFile.resolveSibling(boogieFile.getFileName() + ".map.json");
		final StringBuilder json = new StringBuilder("{\n  \"schemaVersion\": 1,\n  \"generatedFile\": ");
		appendString(json, boogieFile.getFileName().toString());
		json.append(",\n  \"sourceFile\": ");
		appendString(json, source == null ? null : source.getFileName());
		json.append(",\n  \"mappings\": [");
		mMappings.sort(Comparator.comparingInt(Mapping::startLine).thenComparingInt(Mapping::endLine));
		String separator = "\n";
		for (final Mapping mapping : mMappings) {
			json.append(separator).append("    {\"generated\": ");
			appendRange(json, mapping.startLine(), mapping.endLine());
			json.append(", \"source\": ");
			final BoogieSourceOrigin origin = mapping.origin();
			final ILocation location = origin.getSource();
			if (location == null || location.getStartLine() < 1 || location.getEndLine() < location.getStartLine()) {
				json.append("null");
			} else {
				appendRange(json, location.getStartLine(), location.getEndLine());
			}
			json.append(", \"ruleId\": ");
			appendString(json, origin.getRuleId());
			json.append(", \"part\": ");
			appendString(json, origin.getPart());
			if (origin.getChildRuleId() != null) {
				json.append(", \"childRuleId\": ");
				appendString(json, origin.getChildRuleId());
			}
			json.append('}');
			separator = ",\n";
		}
		Files.writeString(mapFile, json.append("\n  ]\n}\n").toString());
		return new BoogieSourceMapResult(boogieFile, mapFile, mMappings.size());
	}

	private static void appendRange(final StringBuilder json, final int start, final int end) {
		json.append("{\"startLine\": ").append(start).append(", \"endLine\": ").append(end).append('}');
	}

	private static void appendString(final StringBuilder json, final String value) {
		if (value == null) {
			json.append("null");
			return;
		}
		json.append('"');
		for (int i = 0; i < value.length(); ++i) {
			final char c = value.charAt(i);
			switch (c) {
			case '"', '\\' -> json.append('\\').append(c);
			default -> {
				if (c < 0x20) {
					json.append(String.format("\\u%04x", (int) c));
				} else {
					json.append(c);
				}
			}
			}
		}
		json.append('"');
	}

	private static final class LineWriter extends FilterWriter {
		private int mLine = 1;
		private int mLastContentLine;

		LineWriter(final Writer output) {
			super(output);
		}

		private void count(final int c) {
			if (c == '\n') {
				++mLine;
			} else if (!Character.isWhitespace(c)) {
				mLastContentLine = mLine;
			}
		}

		@Override
		public void write(final int c) throws IOException {
			super.write(c);
			count(c);
		}

		@Override
		public void write(final char[] chars, final int offset, final int length) throws IOException {
			super.write(chars, offset, length);
			for (int i = offset; i < offset + length; ++i) {
				count(chars[i]);
			}
		}

		@Override
		public void write(final String text, final int offset, final int length) throws IOException {
			super.write(text, offset, length);
			for (int i = offset; i < offset + length; ++i) {
				count(text.charAt(i));
			}
		}
	}
}
