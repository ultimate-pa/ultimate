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

import java.math.BigInteger;
import java.util.Objects;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.ModernAnnotations;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.IAnnotations;

/** Records the target IRQ index and integer priority of a standalone interrupt priority assignment. */
public final class SetPriorityAnnotation extends ModernAnnotations {
	private static final long serialVersionUID = 1L;

	/** Boogie global array storing the current interrupt priorities. */
	public static final String PRIORITIES_VARIABLE = "#priorities";

	private final int mIrqIndex;
	private final BigInteger mPriority;

	public SetPriorityAnnotation(final int irqIndex, final BigInteger priority) {
		mIrqIndex = irqIndex;
		mPriority = Objects.requireNonNull(priority, "priority must not be null");
	}

	/** Returns the registered internal index of the target interrupt. */
	public int getIrqIndex() {
		return mIrqIndex;
	}

	/** Returns the folded C integer priority assigned by this statement. */
	public BigInteger getPriority() {
		return mPriority;
	}

	/** Compares this assignment's target IRQ with the IRQ that owns the annotated ISR region. */
	public TargetMatch compareTarget(final InterruptAnnotation interrupt) {
		Objects.requireNonNull(interrupt, "interrupt must not be null");
		return mIrqIndex == interrupt.getIrq().getNum() ? TargetMatch.SAME_IRQ : TargetMatch.DIFFERENT_IRQ;
	}

	public void annotate(final IElement element) {
		element.getPayload().getAnnotations().put(SetPriorityAnnotation.class.getName(), this);
	}

	public static SetPriorityAnnotation getAnnotation(final IElement element) {
		return ModelUtils.getAnnotation(element, SetPriorityAnnotation.class);
	}

	@Override
	public IAnnotations merge(final IAnnotations other) {
		if (other == null) {
			return this;
		}
		throw new UnmergeableAnnotationsException(this, other);
	}

	public enum TargetMatch {
		SAME_IRQ, DIFFERENT_IRQ
	}
}
