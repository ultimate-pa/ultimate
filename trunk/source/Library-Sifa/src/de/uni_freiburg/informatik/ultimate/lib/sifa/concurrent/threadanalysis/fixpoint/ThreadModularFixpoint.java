/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Library-Sifa plug-in.
 *
 * The ULTIMATE Library-Sifa plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Library-Sifa plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Library-Sifa plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Library-Sifa plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Library-Sifa plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.fixpoint;

import java.util.LinkedHashMap;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.GroupedInterferenceFactory;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.interference.IInterferenceSet;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.threadanalysis.ThreadAnalyzer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IDomain;

/**
 * Computes the outer fixpoint of thread-modular Sifa. In each iteration, all thread procedures are analyzed under the
 * same set of interferences. The fixpoint is reached when the interferences extracted from the resulting invariants are
 * subsumed by the current set of interferences.
 */
public final class ThreadModularFixpoint<G> {
	private final ILogger mLogger;
	private final GroupedInterferenceFactory<G> mInterferenceFactory;
	private final ThreadAnalyzer mThreadAnalyzer;
	private final InterferenceIterationState mInterferences;
	private final ThreadExitInvariantSnapshot mExitInvariantSnapshot;

	public ThreadModularFixpoint(final ILogger logger, final IDomain domain,
			final GroupedInterferenceFactory<G> interferenceFactory, final int wideningThreshold,
			final ThreadAnalyzer threadAnalyzer) {
		mLogger = logger;
		mInterferenceFactory = interferenceFactory;
		mThreadAnalyzer = threadAnalyzer;
		mInterferences = new InterferenceIterationState(domain, wideningThreshold);
		mExitInvariantSnapshot = new ThreadExitInvariantSnapshot(domain, threadAnalyzer.getJoinCandidateExits());
	}

	public Map<IcfgLocation, IPredicate> compute() {
		final Map<IcfgLocation, IPredicate> locationInvariants = new LinkedHashMap<>();
		boolean recheckingJoins = false;
		for (int iteration = 1;; iteration++) {
			mLogger.info("Iteration %d", iteration);
			mExitInvariantSnapshot.capture(locationInvariants);
			final IInterferenceSet extracted = analyzeThreads(locationInvariants);
			if (!mInterferences.subsumes(extracted)) {
				mInterferences.update(extracted, iteration);
				recheckingJoins = false;
				continue;
			}

			// If we analyze the joining thread first, the join may use the exit invariant from the previous
			// iteration. If that invariant has changed, we repeat the analysis once with the same interferences.
			if (!recheckingJoins && !mExitInvariantSnapshot.matches(locationInvariants)) {
				recheckingJoins = true;
				continue;
			}
			mThreadAnalyzer.refineWithPublishedStates(mInterferences.current(), locationInvariants);
			return locationInvariants;
		}
	}

	private IInterferenceSet analyzeThreads(final Map<IcfgLocation, IPredicate> locationInvariants) {
		final G groups = mInterferenceFactory.createInterferenceGroups();
		for (final String procedure : mThreadAnalyzer.getThreadProcedureNames()) {
			final Map<IcfgLocation, IPredicate> threadInvariants =
					mThreadAnalyzer.analyzeThread(procedure, mInterferences.current(), locationInvariants);
			mInterferenceFactory.addThreadInterferences(groups, procedure, threadInvariants);
		}
		return mInterferenceFactory.buildInterferenceSet(groups);
	}
}
