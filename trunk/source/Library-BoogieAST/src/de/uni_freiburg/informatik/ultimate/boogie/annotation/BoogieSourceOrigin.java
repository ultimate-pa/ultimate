/*
 * Copyright (C) 2026 Matthias Zumkeller
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Boogie AST library.
 *
 * The ULTIMATE Boogie AST library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Boogie AST library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Boogie AST library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Boogie AST library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Boogie AST library grant you additional permission
 * to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.boogie.annotation;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.ModernAnnotations;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.IAnnotations;

/** Optional provenance supplied by a front end. A Unit carrying this annotation opts into source-map printing. */
public final class BoogieSourceOrigin extends ModernAnnotations {
	private static final long serialVersionUID = 1L;
	private static final String KEY = BoogieSourceOrigin.class.getName();

	private final ILocation mSource;
	private final String mRuleId;
	private final String mPart;
	private final String mChildRuleId;

	public BoogieSourceOrigin(final ILocation source, final String ruleId, final String part,
			final String childRuleId) {
		mSource = source;
		mRuleId = ruleId;
		mPart = part;
		mChildRuleId = childRuleId;
	}

	public ILocation getSource() {
		return mSource;
	}

	public String getRuleId() {
		return mRuleId;
	}

	public String getPart() {
		return mPart;
	}

	public String getChildRuleId() {
		return mChildRuleId;
	}

	public <T extends IElement> T annotate(final T node) {
		node.getPayload().getAnnotations().putIfAbsent(KEY, this);
		return node;
	}

	public static BoogieSourceOrigin getAnnotation(final IElement node) {
		return ModelUtils.getAnnotation(node, KEY, BoogieSourceOrigin.class::cast);
	}

	@Override
	public IAnnotations merge(final IAnnotations other) {
		if (other instanceof BoogieSourceOrigin && other != this) {
			// A downstream transformation can combine nodes with different origins.
			return null;
		}
		return super.merge(other);
	}
}
