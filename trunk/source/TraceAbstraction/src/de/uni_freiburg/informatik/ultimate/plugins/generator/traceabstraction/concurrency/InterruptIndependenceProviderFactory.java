/*
 * Copyright (C) 2026 Matthias Zumkeller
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

import java.util.List;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.DefaultIndependenceCache;
import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.BasicInternalAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.PredicateTransferrer;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateWithConjuncts;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.InterruptRegionAnnotator;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.InterruptRegionAnnotator.RegionInfo;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.interrupts.StatementWordAction;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.AtomicInterruptIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceSettings;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceSettings.AbstractionType;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceSettings.IndependenceType;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ICopyActionFactory;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;
import de.uni_freiburg.informatik.ultimate.util.datastructures.ImmutableList;

public class InterruptIndependenceProviderFactory<L extends IIcfgTransition<?>> extends IndependenceProviderFactory<L> {

	private final TAPreferences mPreferences;
	private IIcfg<IcfgLocation> mIcfg;
	private Map<IIcfgTransition<?>, RegionInfo> mRegions;

	private final IUltimateServiceProvider mServices;
	private final ILogger mLogger;

	private final ICopyActionFactory<IAction> mActionCopyFactory;

	public InterruptIndependenceProviderFactory(final IUltimateServiceProvider services, final TAPreferences pref,
			final ICopyActionFactory<L> copyFactory, final Class<L> transitionClass, final IIcfg<IcfgLocation> root) {
		super(services, pref, copyFactory);

		mServices = services;
		mLogger = services.getLoggingService().getLogger(AtomicInterruptIndependenceRelation.class);
		mPreferences = pref;

		mActionCopyFactory = (action, tf, tfWithBranchEncoders) -> {
			if (action instanceof StatementWordAction) {
				return new BasicInternalAction(action.getPrecedingProcedure(), action.getSucceedingProcedure(), tf);
			}
			return copyFactory.copy(transitionClass.cast(action), tf, tfWithBranchEncoders);
		};

		setIcfg(root);
	}

	/** Prepares the ISR regions when analysis switches to a new petrified ICFG. */
	public void setIcfg(final IIcfg<IcfgLocation> root) {
		if (root == mIcfg) {
			return;
		}
		final var regions = InterruptRegionAnnotator.annotate(root);
		if (!regions.isEmpty()) {
			if (mPreferences.applyOneShotLbe()) {
				throw new UnsupportedOperationException(
						"ISR regions require one-shot large block encoding to be disabled");
			}
			for (int i = 0; i < mPreferences.getNumberOfIndependenceRelations(); ++i) {
				if (mPreferences.porIndependenceSettings(i).getAbstractionType() != AbstractionType.NONE) {
					throw new UnsupportedOperationException("ISR regions require POR without independence abstraction");
				}
			}
		}
		mRegions = regions;
		mIcfg = root;
	}

	@Override
	protected IIndependenceRelation<IPredicate, L> constructIndependence(final IndependenceSettings settings,
			final boolean tfsAlreadyTransferred, final PredicateFactory predicateFactory,
			final PredicateTransferrer predicateTransferrer) {
		assert settings.getIndependenceType() == IndependenceType.SEMANTIC
				: "unsupported independence type for idp verification";

		final IIndependenceRelation<IPredicate, IAction> underlying =
				constructSemanticIndependence(settings, tfsAlreadyTransferred, predicateFactory, predicateTransferrer,
						mActionCopyFactory, new DefaultIndependenceCache<>());

		final var script = mIcfg.getCfgSmtToolkit().getManagedScript();
		return new AtomicInterruptIndependenceRelation<>(mServices, mLogger, script, underlying, mIcfg, mRegions,
				PartialOrderCegarLoop::getConjuncts, conjuncts -> constructContext(predicateFactory, conjuncts));
	}

	private static IPredicate constructContext(final PredicateFactory predicateFactory,
			final List<IPredicate> conjuncts) {
		return conjuncts.isEmpty() ? null
				: predicateFactory.construct(id -> new PredicateWithConjuncts(id, new ImmutableList<>(conjuncts)));
	}
}
