/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE CACSL2BoogieTranslator plug-in.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE CACSL2BoogieTranslator plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE CACSL2BoogieTranslator plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE CACSL2BoogieTranslator plug-in grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps;

import java.util.Set;

import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.function.InterruptServiceFunction;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.ModernAnnotations;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;

/** Translation markers used to recover the ISR region on the final ICFG. */
public final class InterruptBoundary extends ModernAnnotations {
	private static final long serialVersionUID = 1L;

	private final Kind mKind;
	private final InterruptServiceFunction mIsr;

	/** Creates a boundary marker owned by the given ISR. */
	public InterruptBoundary(final Kind kind, final InterruptServiceFunction isr) {
		mKind = kind;
		mIsr = isr;
	}

	public Kind getKind() {
		return mKind;
	}

	/** Creates an analysis annotation for this marker's ISR. */
	public InterruptAnnotation asAnnotation(final InterruptAnnotation.ISRLocation location) {
		return new InterruptAnnotation(location, mIsr);
	}

	/** Returns the Boogie variable checked by the dispatch guard. */
	public String getEnabledVariable() {
		return enabledVariable(mIsr.getIrqReference().getIrq().getNum());
	}

	/** Returns the Boogie name of the given IRQ's enabled variable. */
	public static String enabledVariable(final int irq) {
		return "#isr_" + irq + "_enabled";
	}

	/** Checks whether both markers belong to the same IRQ. */
	public boolean hasSameOwner(final InterruptBoundary other) {
		return mIsr.getIrqReference().getIrq().equals(other.mIsr.getIrqReference().getIrq());
	}

	/** Attaches this marker to an element. */
	public void annotate(final IElement element) {
		element.getPayload().getAnnotations().put(InterruptBoundary.class.getName(), this);
	}

	/** Reads a boundary marker, if present. */
	public static InterruptBoundary getAnnotation(final IElement element) {
		return ModelUtils.getAnnotation(element, InterruptBoundary.class);
	}

	/** The two IR points needed to reconstruct an ISR region. */
	public enum Kind {
		DISPATCH, COMPLETION
	}

	/** Wrapper templates expected to carry boundary markers, even if a transformation loses the markers. */
	public static final class Wrappers extends ModernAnnotations {
		private static final long serialVersionUID = 1L;

		private final Set<String> mProcedures;

		/** Records the wrapper templates for the translated IRQs. */
		public Wrappers(final Set<String> procedures) {
			mProcedures = Set.copyOf(procedures);
		}

		/** Attaches the wrapper registry to the translation unit. */
		public void annotate(final IElement element) {
			element.getPayload().getAnnotations().put(Wrappers.class.getName(), this);
		}

		/** Returns the registered wrapper templates, or an empty set. */
		public static Set<String> getProcedures(final IElement element) {
			final var annotation = ModelUtils.getAnnotation(element, Wrappers.class);
			return annotation == null ? Set.of() : annotation.mProcedures;
		}
	}
}
