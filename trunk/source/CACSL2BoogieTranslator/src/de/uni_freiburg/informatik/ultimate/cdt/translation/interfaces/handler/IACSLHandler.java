/*
 * Copyright (C) 2012-2015 Markus Lindenmann (lindenmm@informatik.uni-freiburg.de)
 * Copyright (C) 2012-2015 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2015 Oleksii Saukh (saukho@informatik.uni-freiburg.de)
 * Copyright (C) 2015 Stefan Wissert
 * Copyright (C) 2015 University of Freiburg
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
/**
 *
 */
package de.uni_freiburg.informatik.ultimate.cdt.translation.interfaces.handler;

import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.base.IDispatcher;
import de.uni_freiburg.informatik.ultimate.cdt.translation.implementation.result.Result;
import de.uni_freiburg.informatik.ultimate.model.acsl.ACSLNode;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.ACSLProblemNode;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.ACSLResultExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.ArrayAccessExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.Assigns;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.AtLabelExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.BooleanLiteral;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.CastExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.CodeAnnot;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.Contract;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.Ensures;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.FieldAccessExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.FreeableExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.IfThenElseExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.IntegerLiteral;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptMasking;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptPriorityGet;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptPrioritySet;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.InterruptServiceRoutine;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.LoopAnnot;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.LoopAssigns;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.LoopInvariant;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.LoopVariant;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.MallocableExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.NullPointer;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.OldValueExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.RealLiteral;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.Requires;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.model.acsl.ast.ValidExpression;

/**
 * @author Markus Lindenmann
 * @author Oleksii Saukh
 * @author Stefan Wissert
 * @date 28.02.2012
 */
public interface IACSLHandler {
	/**
	 * Translates an CodeAnnot.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, CodeAnnot node);

	/**
	 * Translates an BinaryExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, BinaryExpression node);

	/**
	 * Translates an UnaryExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, UnaryExpression node);

	/**
	 * Translates an IntegerLiteral.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, IntegerLiteral node);

	/**
	 * Translates an BooleanLiteral.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, BooleanLiteral node);

	/**
	 * Translates an RealLiteral.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, RealLiteral node);

	/**
	 * Translates an IdentifierExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, IdentifierExpression node);

	/**
	 * Translates an QuantifierExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, QuantifierExpression node);

	/**
	 * Translates an Contract.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, Contract node);

	/**
	 * Translates an InterruptServiceRoutine.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, InterruptServiceRoutine node);

	/**
	 * Translates an InterruptMasking.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, InterruptMasking node);

	/**
	 * Translates an InterruptPriorityGet.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, InterruptPriorityGet node);

	/**
	 * Translates an InterruptPrioritySet.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, InterruptPrioritySet node);

	/**
	 * Translates an Requires.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, Requires node);

	/**
	 * Translates an Ensures.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, Ensures node);

	/**
	 * Translates an Assigns.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, Assigns node);

	/**
	 * Translates an ResultExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, ACSLResultExpression node);

	/**
	 * Translates an LoopAnnot.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, LoopAnnot node);

	/**
	 * Translates an LoopInvariant.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, LoopInvariant node);

	/**
	 * Translates an LoopVariant.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, LoopVariant node);

	/**
	 * Translates an LoopAssigns.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, LoopAssigns node);

	/**
	 * Translates an ArrayAccessExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, ArrayAccessExpression node);

	/**
	 * Translates an FieldAccessExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, FieldAccessExpression node);

	/**
	 * Translates an FreeableExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, FreeableExpression node);

	/**
	 * Translates a FunctionApplication.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the function application to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, FunctionApplication node);

	/**
	 * Translates an MallocableExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, MallocableExpression node);

	/**
	 * Translates an ValidExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, ValidExpression node);

	/**
	 * Translates an OldValueExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, OldValueExpression node);

	/**
	 * Translates an AtLabelExpression.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, AtLabelExpression node);

	Result visit(IDispatcher main, CastExpression node);

	Result visit(IDispatcher main, IfThenElseExpression node);

	Result visit(IDispatcher main, NullPointer node);

	/**
	 * Fallback method for unhandled ACSLNodes.
	 *
	 * @param main
	 *            a reference to the main IDispatcher
	 * @param node
	 *            the node to visit
	 * @return a result object
	 */
	Result visit(IDispatcher main, ACSLNode node);

	Result visit(IDispatcher main, ACSLProblemNode node);
}