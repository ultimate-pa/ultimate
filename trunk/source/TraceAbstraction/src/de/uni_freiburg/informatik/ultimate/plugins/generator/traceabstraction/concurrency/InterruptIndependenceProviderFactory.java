package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.concurrency;

import java.util.Map;

import de.uni_freiburg.informatik.ultimate.automata.partialorder.independence.IIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.PredicateTransferrer;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.PredicateFactory;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.AtomicInterruptIndependenceRelation;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceSettings;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceSettings.AbstractionType;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.IndependenceSettings.IndependenceType;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.InterruptRegionAnnotator;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.InterruptRegionAnnotator.RegionInfo;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.partialorder.independence.abstraction.ICopyActionFactory;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;

public class InterruptIndependenceProviderFactory<L extends IIcfgTransition<?>> extends IndependenceProviderFactory<L> {

	private final TAPreferences mPreferences;
	private IIcfg<IcfgLocation> mIcfg;
	private Map<IIcfgTransition<?>, RegionInfo> mRegions;

	public InterruptIndependenceProviderFactory(final IUltimateServiceProvider services, final TAPreferences pref,
			final ICopyActionFactory<L> copyFactory, final IIcfg<IcfgLocation> root) {
		super(services, pref, copyFactory);
		mPreferences = pref;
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
				throw new UnsupportedOperationException("ISR regions require one-shot large block encoding to be disabled");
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
		return new AtomicInterruptIndependenceRelation<>(
				super.constructIndependence(settings, tfsAlreadyTransferred, predicateFactory, predicateTransferrer),
				mIcfg, mRegions);
	}
}
