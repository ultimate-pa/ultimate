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

import java.io.Serializable;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;

import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.ModernAnnotations;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.IAnnotations;

/** Records the target and integer priority of interrupt priority assignments. */
public final class SetPriorityAnnotation extends ModernAnnotations {
	private static final long serialVersionUID = 1L;

	private final List<Update> mUpdates;

	public SetPriorityAnnotation(final Expression irq, final BigInteger priority, final BigInteger constantIrqIndex) {
		this(List.of(new Update(irq, priority, constantIrqIndex)));
	}

	private SetPriorityAnnotation(final List<Update> updates) {
		mUpdates = List.copyOf(updates);
	}

	/** Returns the updates represented by this element, including those combined by block encoding. */
	public List<Update> getUpdates() {
		return mUpdates;
	}

	public void annotate(final IElement element) {
		element.getPayload().getAnnotations().put(SetPriorityAnnotation.class.getName(), this);
	}

	public static SetPriorityAnnotation getAnnotation(final IElement element) {
		return ModelUtils.getAnnotation(element, SetPriorityAnnotation.class);
	}

	@Override
	public IAnnotations merge(final IAnnotations other) {
		if (other == this || other == null) {
			return this;
		}
		if (!(other instanceof final SetPriorityAnnotation annotation)) {
			return super.merge(other);
		}
		final List<Update> updates = new ArrayList<>(mUpdates);
		updates.addAll(annotation.mUpdates);
		return new SetPriorityAnnotation(updates);
	}

	/**
	 * One assignment. The constant index is null if the target depends on a runtime value.
	 * The priority is expected to be a C integer constant and is null if translation did not fold it to a literal.
	 */
	public record Update(Expression irq, BigInteger priority, BigInteger constantIrqIndex) implements Serializable {
		private static final long serialVersionUID = 1L;

		/** Compares the update's target IRQ with the IRQ that owns the annotated ISR region. */
		public TargetMatch compareTarget(final InterruptAnnotation interrupt) {
			if (constantIrqIndex == null) {
				return TargetMatch.UNKNOWN;
			}
			return constantIrqIndex.equals(BigInteger.valueOf(interrupt.getIrq().getNum())) ? TargetMatch.SAME_IRQ
					: TargetMatch.DIFFERENT_IRQ;
		}
	}

	public enum TargetMatch {
		SAME_IRQ, DIFFERENT_IRQ, UNKNOWN
	}
}
