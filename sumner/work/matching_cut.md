# A cut with a matching of backward arcs

Assume Sumner's statement for all orders smaller than $n$. Partition a tournament on $2n-2$ vertices into $A,B$, each of size at least six. All arcs between the parts go from $A$ to $B$ except for a matching. Then the tournament contains every oriented tree $T$ of order $n$.

Take a topological order of $T$. Its initial $x=\lfloor(|A|+1)/2\rfloor$ vertices form $X$, and its final $y=n-x$ vertices form $Y$. Every tree arc between them goes from $X$ to $Y$. The capacities of $A,B$ exceed $2x-2,2y-2$ by $(2,0)$ if $|A|$ is even and by $(1,1)$ if $|A|$ is odd.

The two induced forests have $c_X,c_Y$ components. Contracting each component produces a tree. Hence the number of crossing edges is $c_X+c_Y-1$, and any component on one side is incident to at most one edge for each component on the other side.

Embed the side with fewer components first. In a tie, leave the side with greater capacity surplus for last. The first forest embeds by smaller-order Sumner, since it can be completed to an oriented tree on the same vertices. Let the last forest have $c$ components on $z$ vertices, the first forest have $p$ components, and the last host part have $2z-2+g$ vertices. Then $p\le c$, $g\ge0$, $z\ge3$, and $g\ge1$ if $p=c$.

For a component of size $s_i$ incident to $e_i$ crossing edges, exclude the opposite endpoints of backward host arcs at its earlier tree neighbors. At most $e_i$ positions are excluded, and an unpinned embedding of the entire component in the remaining positions respects all its crossing arcs. These exclusions apply only to that component. We have
\[
  1\le e_i\le p,\qquad \sum_i e_i=p+c-1,\qquad s_i\le z-c+1.
\]

A component with $s_i\ge2$ fits even if all other components have already been placed. There are at least $2z-2+g-(z-s_i)-e_i$ available positions, which is at least $2s_i-2$ because $s_i+e_i\le z+1$ and $s_i+e_i\le z$ when $g=0$. A singleton also fits last if $e_i\le z-2+g$. If this bound fails, $g=1$ forces $e_i=p=c=z$, or $g=0$ forces $e_i=p=z-1$ and $c=z$. In either case all other crossing counts equal one by their sum. Since $z\ge3$, only one singleton can be exceptional. Place that singleton first, when it has at least one available position, then pack all remaining components. This constructs the embedding.

Both the global cardinality of the backward matching and the orientations within $A$ and $B$ are unrestricted. Applications to arbitrary hosts still require finding a cut with the stated property. The numerical packing lemma and its per-component embedding interface are in `sumner/MatchingCutPacking.lean`. The full embedding theorem, including the topological cut and the component counts, is kernel-checked in `sumner/AlmostDominantCut.lean` and `sumner/MatchingCutCounts.lean`.

## A reserve from a sparse cut

A separate Lean theorem gives a necessary condition on every cut of a counterexample under smaller-order Sumner. Suppose the tree has $j$ out-leaves, $1\le j\le n-2$, and take any set $S$ of $\ell$ host vertices with $j\le\ell\le2j$. Then failure requires

$$
e(S,V\setminus S)\ \ge\ (2j-\ell+1)(\ell-j+1).
$$

Every outside vertex with fewer than $j$ outneighbors in $S$ receives at least $\ell-j+1$ arcs from $S$. If the inequality fails, there are at most $2j-\ell$ such vertices. Add them to $S$, pad to $2j$ vertices, and invoke the established out-leaf absorption lemma. Reversing all arcs handles in-leaves.

For fixed $\ell$, taking the $\ell$ smallest outdegrees minimizes the outgoing cut size. The sum of these scores counts $\binom{\ell}{2}$ internal arcs and every outgoing cross-edge once. The score-sequence search now tests this inequality and its reversal. Testing all 32,768 labeled tournaments on six vertices produced 95,664 certificates across three signed-leaf profiles. Each certificate was checked by constructing its reserve directly.

The stronger Lean statement `SumnerReserveCut.robust_cut_neighbors` counts deficient outside vertices directly. More than $2j-\ell$ outsiders must have fewer than $j$ outneighbors in $S$. When $\ell=j$, this forces at least $j+1$ distinct outsiders to receive an arc from $S$.
