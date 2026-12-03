/*
 * Copyright (C) 2026 Marcel Ebbinghaus
 * Copyright (C) 2026 Dominik Klumpp (klumpp@lix.polytechnique.fr)
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 École Polytechnique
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

import java.util.List;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryException;
import de.uni_freiburg.informatik.ultimate.automata.AutomataOperationCanceledException;
import de.uni_freiburg.informatik.ultimate.automata.IRun;
import de.uni_freiburg.informatik.ultimate.automata.afa.IAlternatingFiniteAutomaton;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.DebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ICopyActionFactory;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.BasicCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PredicateFactoryRefinement;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

public class BiContextualCommutativityCegarLoop<L extends IIcfgTransition<?>>
		extends BasicCegarLoop<L, IAlternatingFiniteAutomaton<L, IPredicate>> {
	public BiContextualCommutativityCegarLoop(final DebugIdentifier name,
			final IAlternatingFiniteAutomaton<L, IPredicate> initialAbstraction, final IIcfg<IcfgLocation> rootNode,
			final CfgSmtToolkit csToolkit, final PredicateFactory predicateFactory, final TAPreferences taPrefs,
			final Set<IcfgLocation> errorLocs, final IUltimateServiceProvider services, final Class<L> transitionClazz,
			final PredicateFactoryRefinement stateFactoryForRefinement, final ICopyActionFactory<L> copyFactory) {
		super(name, initialAbstraction, rootNode, csToolkit, predicateFactory, taPrefs, errorLocs, false, services,
				transitionClazz, stateFactoryForRefinement);

		// TODO setup unconditional / prefix-only commutativity relation
		// TODO any setup needed for commutativity synthesis
	}

	@Override
	protected List<?> getControlConfigurationsFromCounterexample(final IRun<L, ?> run) {
		// TODO pick program automaton states from each conjunction state in the run
		// TODO what else? sleep states? or only their letters? or even all reduction AFA states? ...
		throw new UnsupportedOperationException("not yet implemented");
	}

	@Override
	protected boolean isAbstractionEmpty() throws AutomataOperationCanceledException {
		// TODO construct reduction automaton and intersect with abstraction
		// TODO use naive or optimized emptiness implementation
		throw new UnsupportedOperationException("not yet implemented");
	}

	@Override
	protected boolean refineAbstraction() throws AutomataLibraryException {
		// TODO keep a list of interpolant automata
		// TODO update the union of (complemented) feasibility interpolant automata
		// TODO update the union of independence automata
		// TODO (re-) create the intersection of program automaton and union of complemented interpolant automata
		throw new UnsupportedOperationException("not yet implemented");
	}

	@Override
	protected Pair<LBool, IProgramExecution<L, Term>> isCounterexampleFeasible()
			throws AutomataOperationCanceledException {
		// TODO try commutativity synthesis first (analogous to PartialOrderCegarLoop)
		return super.isCounterexampleFeasible();
	}

	@Override
	protected void constructErrorAutomaton() {
		throw new UnsupportedOperationException(
				"Error automata not supported for " + BiContextualCommutativityCegarLoop.class);
	}
}
