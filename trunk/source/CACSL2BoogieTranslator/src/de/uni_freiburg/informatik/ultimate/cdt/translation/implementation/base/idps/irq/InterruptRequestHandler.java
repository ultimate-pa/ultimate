/*
 * Copyright (C) 2026 Manuel Bentele
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE CACSL2BoogieTranslator plug-in.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is free software: you can redistribute it and/or modify it under the
 * terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3 of the
 * License, or (at your option) any later version.
 *
 * The ULTIMATE CACSL2BoogieTranslator plug-in is distributed in the hope that it will be useful, but WITHOUT ANY
 * WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License along with the ULTIMATE
 * CACSL2BoogieTranslator plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7: If you modify the ULTIMATE CACSL2BoogieTranslator plug-in,
 * or any covered work, by linking or combining it with Eclipse RCP (or a modified version of Eclipse RCP), containing
 * parts covered by the terms of the Eclipse Public License, the licensors of the ULTIMATE CACSL2BoogieTranslator
 * plug-in grant you additional permission to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.idps.irq;

import java.math.BigInteger;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Manages interrupt requests (IRQs).
 *
 * @author Manuel Bentele
 */
public class InterruptRequestHandler {

	/** Reserved array index for C values that do not identify a registered IRQ. */
	public static final int UNKNOWN_IRQ_INDEX = 0;

	private final Map<String, InterruptRequest> mIrqsByName = new LinkedHashMap<>();
	private final Map<Integer, InterruptRequest> mIrqsByIndex = new LinkedHashMap<>();
	private final Map<BigInteger, InterruptRequest> mIrqsByCValue = new LinkedHashMap<>();
	private final Map<String, BigInteger> mCValuesByName = new LinkedHashMap<>();

	public boolean register(final String name) {
		mIrqsByName.computeIfAbsent(name, key -> {
			final int index = mIrqsByIndex.size() + 1;
			final var irq = new InterruptRequest(key, index);
			mIrqsByIndex.put(index, irq);
			return irq;
		});
		return true;
	}

	/** Registers an IRQ whose name also denotes a C enumeration constant. */
	public boolean register(final String name, final BigInteger cValue) {
		final var byValue = mIrqsByCValue.get(cValue);
		final var previousValue = mCValuesByName.get(name);
		if ((byValue != null && !name.equals(byValue.getName()))
				|| (previousValue != null && !previousValue.equals(cValue))) {
			return false;
		}
		register(name);
		mIrqsByCValue.put(cValue, getIrq(name));
		mCValuesByName.put(name, cValue);
		return true;
	}

	public Map<BigInteger, InterruptRequest> getIrqsByCValue() {
		return Collections.unmodifiableMap(mIrqsByCValue);
	}

	public List<InterruptRequest> getIrqs() {
		return List.copyOf(mIrqsByName.values());
	}

	public boolean hasIrq(final InterruptRequest irq) {
		return irq.equals(getIrq(irq.getNum()));
	}

	public InterruptRequest getIrq(final String name) {
		return mIrqsByName.get(name);
	}

	/** Returns the IRQ with the given internal index. */
	public InterruptRequest getIrq(final int index) {
		return mIrqsByIndex.get(index);
	}

	public boolean hasIrq(final String name) {
		return mIrqsByName.containsKey(name);
	}

	public boolean hasIrq(final int index) {
		return mIrqsByIndex.containsKey(index);
	}

}
