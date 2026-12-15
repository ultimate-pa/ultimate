/*
 * Copyright (C) 2026 Marcel Ebbinghaus
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdgeFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.StringDebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ISymmetricDifferenceActionFactory;

public class IcfgSymmetricDifferenceFactory implements ISymmetricDifferenceActionFactory<IcfgEdge> {
	private final IcfgEdgeFactory mIcfgEdgeFactory;
	private final IcfgLocation mDummyLocation;

	public IcfgSymmetricDifferenceFactory(final CfgSmtToolkit cfgSmtToolkit) {
		mIcfgEdgeFactory = cfgSmtToolkit.getIcfgEdgeFactory();

		// We use a dummy ICFG location for the IcfgEdges we create.
		// Using existing locations leads to problems in SdHoareTripleChecker (specifically InternalCheckHelper), in
		// particular if the action seems to switch to a different procedure.
		// TODO Make sure this workaround does not cause (other) problems.
		mDummyLocation = new IcfgLocation(new StringDebugIdentifier("___dummy_location___"), "___dummy_procedure___");
	}

	@Override
	public IcfgEdge create(final IcfgEdge letter1, final IcfgEdge letter2, final UnmodifiableTransFormula difference) {
		return mIcfgEdgeFactory.createInternalTransition(mDummyLocation, mDummyLocation, null, difference);
	}
}
