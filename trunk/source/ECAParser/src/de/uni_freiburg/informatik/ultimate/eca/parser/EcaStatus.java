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

import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieType;
import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieTypeConstructor;

/** Status values shared by ECA condition checking and Boogie generation. */
public enum EcaStatus {
	PENDING, ACTIVE, DONE, ACTIVE_DONE;

	/** A distinct, nonnumeric Boogie type; not an integer synonym. */
	public static final BoogieType TYPE =
			BoogieType.createConstructedType(new BoogieTypeConstructor("status", true, 0, new int[0]));

	public static boolean isLiteral(final String name) {
		for (final EcaStatus status : values()) {
			if (status.name().equals(name)) {
				return true;
			}
		}
		return false;
	}
}
