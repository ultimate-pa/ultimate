/*
 * Copyright (C) 2019 Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 * Copyright (C) 2019 Claus Schätzle (schaetzc@tf.uni-freiburg.de)
 * Copyright (C) 2019 University of Freiburg
 *
 * This file is part of the ULTIMATE Sifa plug-in.
 *
 * The ULTIMATE Sifa plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Sifa plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Sifa plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Sifa plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Sifa plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.sifa.preferences;

import java.util.Arrays;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import de.uni_freiburg.informatik.ultimate.core.lib.preferences.UltimatePreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.BaseUltimatePreferenceItem;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.PreferenceType;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.UltimatePreferenceItem;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.UltimatePreferenceItem.IUltimatePreferenceItemValidator;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.UltimatePreferenceItemContainer;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.cfg.LocationAbstractionType;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.ThreadModularSifaSettings;
import de.uni_freiburg.informatik.ultimate.lib.sifa.concurrent.setup.ThreadModularSifaSettings.InterferenceAbstraction;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.CompoundDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.EqDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.ExplicitValueDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.IntervalDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.domain.OctagonDomain;
import de.uni_freiburg.informatik.ultimate.lib.sifa.fluid.AlwaysFluid;
import de.uni_freiburg.informatik.ultimate.lib.sifa.fluid.LogSizeWrapperFluid;
import de.uni_freiburg.informatik.ultimate.lib.sifa.fluid.NeverFluid;
import de.uni_freiburg.informatik.ultimate.lib.sifa.fluid.SizeLimitFluid;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.FixpointLoopSummarizer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.InterpretCallSummarizer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.ReUseSupersetCallSummarizer;
import de.uni_freiburg.informatik.ultimate.lib.sifa.summarizers.TopInputCallSummarizer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.plugins.sifa.Activator;
import de.uni_freiburg.informatik.ultimate.plugins.sifa.SifaBuilder;

/**
 * Description, values, and default values for sifa settings. Use {@link SifaBuilder} to create a sifa interpreter using
 * these settings.
 * <p>
 * When adding settings to this class you also have to adapt the methods in {@link SifaBuilder}.
 *
 * @author Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 * @author Claus Schätzle (schaetzc@tf.uni-freiburg.de)
 */
public class SifaPreferences extends UltimatePreferenceInitializer {

	public static final String LABEL_ABSTRACT_DOMAIN = "Abstract Domain";
	private static final String DEFAULT_ABSTRACT_DOMAIN = CompoundDomain.class.getSimpleName();
	private static final String[] VALUES_ABSTRACT_DOMAIN = { ExplicitValueDomain.class.getSimpleName(),
			IntervalDomain.class.getSimpleName(), OctagonDomain.class.getSimpleName(), EqDomain.class.getSimpleName(),
			CompoundDomain.class.getSimpleName() };

	public static final String LABEL_LOOP_SUMMARIZER = "Loop Summarizer";
	private static final String DEFAULT_LOOP_SUMMARIZER = FixpointLoopSummarizer.class.getSimpleName();
	private static final String[] VALUES_LOOP_SUMMARIZER = { FixpointLoopSummarizer.class.getSimpleName(), };

	public static final String LABEL_CALL_SUMMARIZER = "Call Summarizer";
	private static final String DEFAULT_CALL_SUMMARIZER = ReUseSupersetCallSummarizer.class.getSimpleName();
	private static final String[] VALUES_CALL_SUMMARIZER = { TopInputCallSummarizer.class.getSimpleName(),
			InterpretCallSummarizer.class.getSimpleName(), ReUseSupersetCallSummarizer.class.getSimpleName(), };

	public static final String LABEL_FLUID = "Fluid";
	private static final String TOOLTIP_FLUID = "Decides when to apply abstraction";
	private static final String DEFAULT_FLUID = SizeLimitFluid.class.getSimpleName();
	private static final String[] VALUES_FLUID =
			{ NeverFluid.class.getSimpleName(), SizeLimitFluid.class.getSimpleName(), AlwaysFluid.class.getSimpleName(),
					LogSizeWrapperFluid.class.getSimpleName(), };

	public static final String LABEL_SIMPLIFICATION = "Simplification Technique";
	private static final SimplificationTechnique DEFAULT_SIMPLIFICATION = SimplificationTechnique.NONE;
	private static final SimplificationTechnique[] VALUES_SIMPLIFICATION = SimplificationTechnique.values();
	public static final Class<SimplificationTechnique> CLASS_SIMPLIFICATION = SimplificationTechnique.class;

	// Thread-modular settings. Labels are also the keys stored in .epf files.
	public static final String LABEL_INTERFERENCE_ABSTRACTION = "Interference Applicator";
	private static final String TOOLTIP_INTERFERENCE_ABSTRACTION =
			"How to represent and apply interference steps from other threads";
	private static final InterferenceAbstraction DEFAULT_INTERFERENCE_ABSTRACTION =
			InterferenceAbstraction.GUARDED_EXACT_UPDATE;
	private static final InterferenceAbstraction[] VALUES_INTERFERENCE_ABSTRACTION = InterferenceAbstraction.values();
	public static final Class<InterferenceAbstraction> CLASS_INTERFERENCE_ABSTRACTION = InterferenceAbstraction.class;

	public static final String LABEL_LOCATION_ABSTRACTION = "Location Abstraction";
	private static final LocationAbstractionType DEFAULT_LOCATION_ABSTRACTION =
			LocationAbstractionType.SPLIT_AT_NONLOCK_GUARDS_WRITES_AND_LOCKSETS;
	private static final LocationAbstractionType[] VALUES_LOCATION_ABSTRACTION = LocationAbstractionType.values();
	public static final Class<LocationAbstractionType> CLASS_LOCATION_ABSTRACTION = LocationAbstractionType.class;

	public static final String LABEL_OUTER_WIDENING_THRESHOLD = "Outer Interference Widening Threshold";
	private static final String TOOLTIP_OUTER_WIDENING_THRESHOLD =
			"Thread-modular iteration at which widening of the collected interference begins";
	private static final int DEFAULT_OUTER_WIDENING_THRESHOLD = 10;

	public static final String LABEL_INNER_WIDENING_THRESHOLD = "Inner Interference Widening Threshold";
	private static final String TOOLTIP_INNER_WIDENING_THRESHOLD =
			"Number of interference closure iterations at one location before widening";
	private static final int DEFAULT_INNER_WIDENING_THRESHOLD = 6;

	public static final String LABEL_JOIN_PRECISION = "Join Precision";
	private static final String TOOLTIP_JOIN_PRECISION =
			"Use the exit invariant at a definite join and exclude the joined thread's interference afterwards";
	private static final boolean DEFAULT_JOIN_PRECISION = true;

	public static final String LABEL_LOCATION_PARTITIONING = "Use Buckets";
	private static final String TOOLTIP_LOCATION_PARTITIONING =
			"Group states by equalities on abstract thread locations for join and widening";
	private static final boolean DEFAULT_LOCATION_PARTITIONING = true;

	public static final String LABEL_MAX_PARTITIONS = "Max. Buckets";
	private static final String TOOLTIP_MAX_PARTITIONS =
			"Maximum number of location partitions in addition to the catch-all partition";
	private static final int DEFAULT_MAX_PARTITIONS = ThreadModularSifaSettings.DEFAULT_MAX_PARTITIONS;

	public static final String LABEL_MAX_DISJUNCTS_PER_PARTITION = "Max. Disjuncts per Bucket";
	private static final String TOOLTIP_MAX_DISJUNCTS_PER_PARTITION =
			"Maximum number of disjuncts kept in each location partition";
	private static final int DEFAULT_MAX_DISJUNCTS_PER_PARTITION =
			ThreadModularSifaSettings.DEFAULT_MAX_DISJUNCTS_PER_PARTITION;

	public static final String LABEL_LOCKSET_AWARE_INTERFERENCE = "Lockset-Aware Interference";
	private static final String TOOLTIP_LOCKSET_AWARE_INTERFERENCE =
			"Ignore interferences when writer and observer definitely hold the same recognized mutex";
	private static final boolean DEFAULT_LOCKSET_AWARE_INTERFERENCE = true;

	public static final String LABEL_MUTEX_PUBLICATION = "Publish On Acquire";
	private static final String TOOLTIP_MUTEX_PUBLICATION =
			"Use published states at acquisitions. Requires Lockset-Aware Interference.";
	private static final boolean DEFAULT_MUTEX_PUBLICATION = false;

	public static final String LABEL_RESULT_PRINT = "Result Print";
	private static final String TOOLTIP_RESULT_PRINT =
			"Print thread-modular result details after the analysis fixpoint";
	private static final boolean DEFAULT_RESULT_PRINT = false;

	// ---- settings in containers ----

	// settings specific to ExplicitValueDomain
	public static final String LABEL_EXPLVALDOM_MAX_PARALLEL_STATES = "Max. Parallel Explicit Values";
	private static final int DEFAULT_EXPLVALDOM_MAX_PARALLEL_STATES = 2;

	// settings specific to IntervalDomain
	public static final String LABEL_INTERVALDOM_MAX_PARALLEL_STATES = "Max. Parallel Intervals";
	private static final int DEFAULT_INTERVALDOM_MAX_PARALLEL_STATES = 2;

	// settings specific to OctagonDomain
	public static final String LABEL_OCTAGONDOM_MAX_PARALLEL_STATES = "Max. Parallel Octagon";
	private static final int DEFAULT_OCTAGONDOM_MAX_PARALLEL_STATES = 2;

	// settings specific to EqDomain
	public static final String LABEL_EQDOM_MAX_PARALLEL_STATES = "Max. Parallel Equality";
	private static final int DEFAULT_EQDOM_MAX_PARALLEL_STATES = 2;

	// settings specific to CompoundDomain
	public static final String LABEL_COMPOUNDDOM_SUBDOM = "CompoundDomain Intern Domains";
	private static final String DEFAULT_COMPOUNDDOM_SUBDOM =
			ExplicitValueDomain.class.getSimpleName() + ";" + IntervalDomain.class.getSimpleName();
	private static final String[] CHOICES_COMPOUNDDOM_SUBDOM =
			filter(VALUES_ABSTRACT_DOMAIN, value -> !CompoundDomain.class.getSimpleName().equals(value));
	private static final String TOOLTIP_COMPOUNDDOM_SUBDOM =
			"List subdomains separated by `;`. Valid subdomains are\n" + String.join("\n", CHOICES_COMPOUNDDOM_SUBDOM);

	public static class SubdomainValidator implements IUltimatePreferenceItemValidator<String> {
		public static Stream<String> subdomains(final String setting) {
			return Arrays.stream(setting.split(";"));
		}

		@Override
		public boolean isValid(final String setting) {
			return subdomains(setting).allMatch(SubdomainValidator::isValidSubDom);
		}

		private static boolean isValidSubDom(final String token) {
			return Arrays.stream(CHOICES_COMPOUNDDOM_SUBDOM).anyMatch(validChoice -> validChoice.equals(token));
		}

		@Override
		public String getInvalidValueErrorMessage(final String setting) {
			return subdomains(setting).filter(subdom -> !isValidSubDom(subdom))
					.map(subdom -> String.format("Not a valid subdomain: %s", subdom))
					.collect(Collectors.joining("\n"));
		}
	}

	// settings specific to LogSizeWrapperFluid
	public static final String LABEL_LOGFLUID_INTERN_FLUID = "LogSizeWrapperFluid Intern Fluid";
	private static final String DEFAULT_LOGFLUID_INTERN_FLUID = DEFAULT_FLUID;
	private static final String[] VALUES_LOGFLUID_INTERN_FLUID_VALUES =
			filter(VALUES_FLUID, value -> !LogSizeWrapperFluid.class.getSimpleName().equals(value));

	// settings specific to SizeLimitFluid
	public static final String LABEL_SIZELIMITFLUID_MAX_DAGSIZE = "SizeLimitFluid Max. DAG Size";
	public static final String TOOLTIP_SIZELIMITFLUID_MAX_DAGSIZE =
			"Abstract when formula's dag size exceeds\n" + "(negative numbers disable this limit)";
	private static final int DEFAULT_SIZELIMITFLUID_MAX_DAGSIZE = -1;

	public static final String LABEL_SIZELIMITFLUID_MAX_DISJUNCTS = "SizeLimitFluid Max. Disjunctions";
	public static final String TOOLTIP_SIZELIMITFLUID_MAX_DISJUNCTS =
			"Abstract when formula has more disjuncts than\n" + "(negative numbers disable this limit)";
	private static final int DEFAULT_SIZELIMITFLUID_MAX_DISJUNCTS = 8;

	// ↑ Members ----- ↓ Methods ---------------------------------------------

	public SifaPreferences() {
		super(Activator.PLUGIN_ID, Activator.PLUGIN_NAME);
	}

	@Override
	protected BaseUltimatePreferenceItem[] initDefaultPreferences() {

		final UltimatePreferenceItemContainer containerExplValDom =
				new UltimatePreferenceItemContainer(ExplicitValueDomain.class.getSimpleName());
		containerExplValDom.addItem(integer(LABEL_EXPLVALDOM_MAX_PARALLEL_STATES,
				DEFAULT_EXPLVALDOM_MAX_PARALLEL_STATES, 1, Integer.MAX_VALUE));

		final UltimatePreferenceItemContainer containerIntervalDom =
				new UltimatePreferenceItemContainer(IntervalDomain.class.getSimpleName());
		containerIntervalDom.addItem(integer(LABEL_INTERVALDOM_MAX_PARALLEL_STATES,
				DEFAULT_INTERVALDOM_MAX_PARALLEL_STATES, 1, Integer.MAX_VALUE));

		final UltimatePreferenceItemContainer containerOctagonDom =
				new UltimatePreferenceItemContainer(OctagonDomain.class.getSimpleName());
		containerOctagonDom.addItem(integer(LABEL_OCTAGONDOM_MAX_PARALLEL_STATES,
				DEFAULT_OCTAGONDOM_MAX_PARALLEL_STATES, 1, Integer.MAX_VALUE));

		final UltimatePreferenceItemContainer containerEqDom =
				new UltimatePreferenceItemContainer(EqDomain.class.getSimpleName());
		containerEqDom.addItem(
				integer(LABEL_EQDOM_MAX_PARALLEL_STATES, DEFAULT_EQDOM_MAX_PARALLEL_STATES, 1, Integer.MAX_VALUE));

		final UltimatePreferenceItemContainer containerCompoundDom =
				new UltimatePreferenceItemContainer(CompoundDomain.class.getSimpleName());
		containerCompoundDom.addItem(string(LABEL_COMPOUNDDOM_SUBDOM, TOOLTIP_COMPOUNDDOM_SUBDOM,
				DEFAULT_COMPOUNDDOM_SUBDOM, new SubdomainValidator()));

		final UltimatePreferenceItemContainer containerLogFluid =
				new UltimatePreferenceItemContainer(LogSizeWrapperFluid.class.getSimpleName());
		containerLogFluid.addItem(
				combo(LABEL_LOGFLUID_INTERN_FLUID, DEFAULT_LOGFLUID_INTERN_FLUID, VALUES_LOGFLUID_INTERN_FLUID_VALUES));

		final UltimatePreferenceItemContainer containerSizeLimitFluid =
				new UltimatePreferenceItemContainer(SizeLimitFluid.class.getSimpleName());
		containerSizeLimitFluid.addItem(integer(LABEL_SIZELIMITFLUID_MAX_DAGSIZE, TOOLTIP_SIZELIMITFLUID_MAX_DAGSIZE,
				DEFAULT_SIZELIMITFLUID_MAX_DAGSIZE));
		containerSizeLimitFluid.addItem(integer(LABEL_SIZELIMITFLUID_MAX_DISJUNCTS,
				TOOLTIP_SIZELIMITFLUID_MAX_DISJUNCTS, DEFAULT_SIZELIMITFLUID_MAX_DISJUNCTS));

		final UltimatePreferenceItemContainer containerConcurrent =
				new UltimatePreferenceItemContainer("Thread-Modular");
		containerConcurrent.addItem(combo(LABEL_INTERFERENCE_ABSTRACTION, TOOLTIP_INTERFERENCE_ABSTRACTION,
				DEFAULT_INTERFERENCE_ABSTRACTION, VALUES_INTERFERENCE_ABSTRACTION));
		containerConcurrent
				.addItem(combo(LABEL_LOCATION_ABSTRACTION, DEFAULT_LOCATION_ABSTRACTION, VALUES_LOCATION_ABSTRACTION));
		containerConcurrent.addItem(integer(LABEL_OUTER_WIDENING_THRESHOLD, TOOLTIP_OUTER_WIDENING_THRESHOLD,
				DEFAULT_OUTER_WIDENING_THRESHOLD, 1, Integer.MAX_VALUE));
		containerConcurrent.addItem(integer(LABEL_INNER_WIDENING_THRESHOLD, TOOLTIP_INNER_WIDENING_THRESHOLD,
				DEFAULT_INNER_WIDENING_THRESHOLD, 1, Integer.MAX_VALUE));
		containerConcurrent.addItem(new UltimatePreferenceItem<>(LABEL_JOIN_PRECISION, DEFAULT_JOIN_PRECISION,
				TOOLTIP_JOIN_PRECISION, PreferenceType.Boolean));
		containerConcurrent.addItem(new UltimatePreferenceItem<>(LABEL_LOCATION_PARTITIONING,
				DEFAULT_LOCATION_PARTITIONING, TOOLTIP_LOCATION_PARTITIONING, PreferenceType.Boolean));
		containerConcurrent.addItem(
				integer(LABEL_MAX_PARTITIONS, TOOLTIP_MAX_PARTITIONS, DEFAULT_MAX_PARTITIONS, 1, Integer.MAX_VALUE));
		containerConcurrent.addItem(integer(LABEL_MAX_DISJUNCTS_PER_PARTITION, TOOLTIP_MAX_DISJUNCTS_PER_PARTITION,
				DEFAULT_MAX_DISJUNCTS_PER_PARTITION, 1, Integer.MAX_VALUE));
		containerConcurrent.addItem(new UltimatePreferenceItem<>(LABEL_LOCKSET_AWARE_INTERFERENCE,
				DEFAULT_LOCKSET_AWARE_INTERFERENCE, TOOLTIP_LOCKSET_AWARE_INTERFERENCE, PreferenceType.Boolean));
		containerConcurrent.addItem(new UltimatePreferenceItem<>(LABEL_MUTEX_PUBLICATION, DEFAULT_MUTEX_PUBLICATION,
				TOOLTIP_MUTEX_PUBLICATION, PreferenceType.Boolean));
		containerConcurrent.addItem(new UltimatePreferenceItem<>(LABEL_RESULT_PRINT, DEFAULT_RESULT_PRINT,
				TOOLTIP_RESULT_PRINT, PreferenceType.Boolean));

		return new BaseUltimatePreferenceItem[] {
				combo(LABEL_ABSTRACT_DOMAIN, DEFAULT_ABSTRACT_DOMAIN, VALUES_ABSTRACT_DOMAIN),
				combo(LABEL_LOOP_SUMMARIZER, DEFAULT_LOOP_SUMMARIZER, VALUES_LOOP_SUMMARIZER),
				combo(LABEL_CALL_SUMMARIZER, DEFAULT_CALL_SUMMARIZER, VALUES_CALL_SUMMARIZER),
				combo(LABEL_FLUID, TOOLTIP_FLUID, DEFAULT_FLUID, VALUES_FLUID),
				//
				combo(LABEL_SIMPLIFICATION, DEFAULT_SIMPLIFICATION, VALUES_SIMPLIFICATION),
				//
				containerExplValDom, containerIntervalDom, containerOctagonDom, containerEqDom, containerCompoundDom,
				containerLogFluid, containerSizeLimitFluid, containerConcurrent };
	}

	public static IPreferenceProvider getPreferenceProvider(final IUltimateServiceProvider services) {
		return services.getPreferenceProvider(Activator.PLUGIN_ID);
	}

	private static <T> UltimatePreferenceItem<T> combo(final String label, final T defaultValue, final T[] values) {
		return new UltimatePreferenceItem<>(label, defaultValue, PreferenceType.Combo, values);
	}

	private static <T> UltimatePreferenceItem<T> combo(final String label, final String description,
			final T defaultValue, final T[] values) {
		return new UltimatePreferenceItem<>(label, defaultValue, description, PreferenceType.Combo, values);
	}

	private static UltimatePreferenceItem<Integer> integer(final String label, final int defaultValue) {
		return integer(label, defaultValue, Integer.MIN_VALUE, Integer.MAX_VALUE);
	}

	private static UltimatePreferenceItem<Integer> integer(final String label, final int defaultValue, final int min,
			final int max) {
		return new UltimatePreferenceItem<>(label, defaultValue, PreferenceType.Integer,
				new IUltimatePreferenceItemValidator.IntegerValidator(min, max));
	}

	private static UltimatePreferenceItem<Integer> integer(final String label, final String tooltip,
			final int defaultValue) {
		return new UltimatePreferenceItem<>(label, defaultValue, tooltip, PreferenceType.Integer);
	}

	private static UltimatePreferenceItem<Integer> integer(final String label, final String tooltip,
			final int defaultValue, final int min, final int max) {
		return new UltimatePreferenceItem<>(label, defaultValue, tooltip, PreferenceType.Integer,
				new IUltimatePreferenceItemValidator.IntegerValidator(min, max));
	}

	private static UltimatePreferenceItem<String> string(final String label, final String tooltip,
			final String defaultValue, final IUltimatePreferenceItemValidator<String> validator) {
		return new UltimatePreferenceItem<>(label, defaultValue, tooltip, PreferenceType.String, validator);
	}

	private static UltimatePreferenceItem<Boolean> bool(final String label, final String tooltip,
			final boolean defaultValue) {
		return new UltimatePreferenceItem<>(label, defaultValue, tooltip, PreferenceType.Boolean);
	}

	private static String[] filter(final String[] array, final Predicate<String> keep) {
		return Arrays.stream(array).filter(keep).toArray(String[]::new);
	}
}
