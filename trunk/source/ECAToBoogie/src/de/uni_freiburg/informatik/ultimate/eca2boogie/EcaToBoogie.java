/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ECAToBoogie plug-in.
 *
 * The ULTIMATE ECAToBoogie plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ECAToBoogie plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ECAToBoogie plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ECAToBoogie plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ECAToBoogie plug-in grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.eca2boogie;

import java.util.List;

import de.uni_freiburg.informatik.ultimate.core.model.IGenerator;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelType;
import de.uni_freiburg.informatik.ultimate.core.model.observers.IObserver;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;

/** Plugin entry point for the ECA-to-Boogie translation. */
public final class EcaToBoogie implements IGenerator {
	private static final String PLUGIN_ID = EcaToBoogie.class.getPackageName();
	private static final String PLUGIN_NAME = "ECA to Boogie";

	private ModelType mInputDefinition;
	private EcaToBoogieObserver mObserver;

	@Override
	public void init() {
		// Nothing to initialize
	}

	@Override
	public void finish() {
		// Nothing to release
	}

	@Override
	public String getPluginName() {
		return PLUGIN_NAME;
	}

	@Override
	public String getPluginID() {
		return PLUGIN_ID;
	}

	@Override
	public void setServices(final IUltimateServiceProvider services) {
		// No services are needed by the skeleton yet.
	}

	@Override
	public IPreferenceInitializer getPreferences() {
		return null;
	}

	@Override
	public boolean isGuiRequired() {
		return false;
	}

	@Override
	public ModelQuery getModelQuery() {
		return ModelQuery.SOURCE;
	}

	@Override
	public List<String> getDesiredToolIds() {
		return List.of();
	}

	@Override
	public void setInputDefinition(final ModelType inputDefinition) {
		mInputDefinition = inputDefinition;
	}

	@Override
	public ModelType getOutputDefinition() {
		return new ModelType(getPluginID(), ModelType.Type.AST,
				mInputDefinition == null ? List.of() : mInputDefinition.getFileNames());
	}

	@Override
	public List<IObserver> getObservers() {
		mObserver = new EcaToBoogieObserver();
		return List.of(mObserver);
	}

	@Override
	public IElement getModel() {
		return mObserver == null ? null : mObserver.getUnit();
	}
}
