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

import java.math.BigInteger;

import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.Duration;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.ExactDurationValue;
import de.uni_freiburg.informatik.ultimate.eca.parser.ast.generated.IntervalDurationValue;

/** Integer millisecond clock. Months and years are explicitly fixed approximations. */
public final class EcaBoogieTimeEncoding {
	private EcaBoogieTimeEncoding() {
	}

	public record Bounds(BigInteger lower, BigInteger upper, BigInteger unitMillis) {
		public BigInteger lowerMillis() {
			return lower.multiply(unitMillis);
		}

		public BigInteger upperMillis() {
			return upper.multiply(unitMillis);
		}
	}

	public static BigInteger unitMillis(final Duration.TimeUnit unit) {
		return BigInteger.valueOf(switch (unit) {
		case MS -> 1L;
		case S -> 1_000L;
		case MIN -> 60_000L;
		case H -> 3_600_000L;
		case MONTH -> 2_592_000_000L;
		case YEAR -> 31_536_000_000L;
		});
	}

	public static Bounds bounds(final Duration duration, final boolean positive) {
		final BigInteger lower;
		final BigInteger upper;
		if (duration.getValue() instanceof final ExactDurationValue exact) {
			lower = exact.getAmount();
			upper = lower;
		} else {
			final IntervalDurationValue interval = (IntervalDurationValue) duration.getValue();
			lower = interval.getLower();
			upper = interval.getUpper();
		}
		if (lower.signum() < 0 || lower.compareTo(upper) > 0 || positive && lower.signum() == 0) {
			throw new IllegalArgumentException("Invalid " + (positive ? "positive period" : "duration") + " interval ["
					+ lower + ":" + upper + "]");
		}
		return new Bounds(lower, upper, unitMillis(duration.getUnit()));
	}
}
