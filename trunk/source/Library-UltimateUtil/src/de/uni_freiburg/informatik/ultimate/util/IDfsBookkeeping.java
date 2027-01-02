package de.uni_freiburg.informatik.ultimate.util;

public interface IDfsBookkeeping<L, V> {
	/**
	 * Determines if the DFS has started, i.e., if any node has been visited so far.
	 */
	boolean hasStarted();

	/**
	 * Determines if the stack is empty.
	 */
	boolean isStackEmpty();

	/**
	 * Determines if the given node has already been visited.
	 */
	boolean isVisited(V node);

	/**
	 * Retrieves the top element of the DFS stack.
	 */
	V peek();

	/**
	 * Pushes the given node on the DFS stack.
	 *
	 * @return true if this is the first visit to the node, false otherwise.
	 */
	boolean push(final V node, L incomingLabel);

	/**
	 * If the given successor is indeed on the stack, updates the stored loop head for the given node. I.e., if there is
	 * an existing loop head, the loop head deeper on the stack is kept. If there is no existing loop head, sets the
	 * node's loop head to the given one.
	 *
	 * @return {@code true} if the successor was on the stack, {@code false} otherwise
	 */
	boolean updateLoopHeadOnStack(V node, V successorOnStack);

	/**
	 * When encountering an edge to a previously visited node, propagates loop head information from the successor node
	 * of the edge back to the current node.
	 */
	void backPropagateLoopHead(final V current, final V successor);

	/**
	 * Backtracks the top node on the stack.
	 *
	 * @return true if the node is backtracked completely, i.e., all nodes reachable from it have been explored, and
	 *         were not ignored because the node is part of a loop.
	 */
	boolean backtrack();

	/**
	 * Retrieves the number of visited states, i.e., the states for which {@link IDfsBookkeeping#push(Object)} was
	 * invoked.
	 */
	int getVisitedCount();
}