# A complete signed half-pair in a large smallest counterexample

This is a paper-level reduction with an explicit order threshold. Assume Sumner's conjecture below order $n$ and $n\ge10^6$. Let $G$ be a tournament on $N=2n-2$ vertices satisfying

$$
|N^s_G(x)\cap N^t_G(y)|\le n-2
\qquad(x\ne y,\ s,t\in\{+,-\}).
$$

Then $G$ contains every oriented $n$-vertex tree. Equivalently, a smallest counterexample at these orders has two vertices with at least $n-1$ common neighbors in specified directions. The specified directions can differ. This argument uses the smaller-order hypothesis through the repository's degree-half and mixed-degree reductions. It uses the [optimized deterministic banks](optimized_leaf_banks.md) and the exact oriented-path theorem. [Havet and Thomassé, *Oriented Hamiltonian Paths in Tournaments*](https://www.sciencedirect.com/science/article/pii/S0095895699919457)

## The avoided tree has many leaves and a short core path

Suppose $G$ avoids an $n$-vertex tree. Choose an avoided tree with as many leaves as possible. Write $k$ for its number of leaves, $m=n-k$ for its order after pruning them, $q$ for the number of leaves of that core, and $J$ for the largest signed sibling group. The degree-half reduction gives maximum degree strictly less than $(n-1)/2$. In particular $m\ge2$.

Each core endpoint has at least two original leaves of one sign. Otherwise it has one original leaf, or two original leaves with opposite signs. The branch consisting of the endpoint and its original leaves is then a directed edge or a directed two-edge path. It embeds in every tournament of the same order. Replacing the branch by pendant leaves at its attachment, with the sign of the attachment arc, would increase the number of leaves at the same order. An embedding of the replacement would recover the original branch within those host neighbors. This contradicts the maximal leaf count. Each core endpoint other than the parent of the chosen $J$-group therefore uses at least two of the other $k-J$ leaves. Hence

$$
q\le\left\lfloor\frac{k-J}{2}\right\rfloor+1.
$$

Put $L=\ln N$ and $S=\sqrt{n L}$. In the retained-endpoint bank criterion, the body surplus is $1+\lceil m/2\rceil-q$. Its failure gives

$$
1+\left\lceil\frac m2\right\rceil-q<D_N(k)<2.85S,
$$

where $D_N(k)=\lfloor2L+2\sqrt{L^2+2L(k-2)}\rfloor-2$. For $n\ge10^6$ we have $L\le n/62500$ and hence $S\le n/250$. The logarithm bound holds at $10^6$ and the derivative of the right side is larger thereafter. Thus $D_N(k)\le4L+2\sqrt2S\le(4/250+2\sqrt2)S<2.85S$. Together with the bound on $q$, this also gives the exact restriction

$$
J\le 2k-n-(m\bmod2)+2D_N(k)-2\le 2k-n+5.7S.
$$

Write $X=\lceil(k+J)/2\rceil$. The core order plus its leaf count is at most $n-X+1$, so the sharpened Dross–Havet bound leaves room for two separate banks each of size $b=\lfloor(n+3X)/4\rfloor$. The absence of a same-sign complete half-pair makes any Hall witness use at most one category of each sign. The two banks therefore close when $J\le r_b$, with $r_b=\max(0,\lceil b/2-\sqrt{bL/2}\rceil)$. Thus

$$
13J>2n+3k-6-12S,
$$

using $b\ge(n+3X-3)/4$, $X\ge(k+J)/2$ and $b\le n-1$. Combining the bounds on $J$ yields $23k>15n-86.1S-6>23(0.637n)$. Thus $k>0.637n$ and $m<0.363n$.

The surplus bound gives $q>m/2-2.85S$. At most two vertices of a core path are core endpoints, so its length $\ell$ is at most $m-q+1$, which is smaller than $0.194n$ in this range.

## Removing the few extreme scores

For a direction $s$, suppose $t$ vertices have that directional degree greater than $u=1.419n$. Each pair has at most $n-2$ common neighbors in direction $s$. If $b_z$ counts how many of the $t$ vertices see $z$ in that direction, then

$$
\sum_z b_z \ge tu,\quad \sum_z b_z\le t(N-1),\quad
\sum_z \binom{b_z}{2}\le(n-2)\binom t2.
$$

By Cauchy–Schwarz, for $t>0$ these inequalities imply $t(u^2/N-(n-2))\le n-1$. Since $u^2/N-(n-2)\ge0.0067805n+2$, fewer than $150$ vertices are extreme in either direction. Delete their union to obtain $G'$ with at most $300$ vertices lost. Its minimum semidegree is at least $0.581n-3-300\ge0.58n$.

An arbitrary core image in $G'$ has room for every group of size at most

$$
\lambda=\lfloor0.58n\rfloor-m+1\ge k-0.42n,
$$

as it loses at most $m-1$ neighbors to the other images of the core. At most two signed groups exceed this threshold, since three would have total weight greater than $3(k-0.42n)>k$. Two such groups at the same parent would have opposite signs and each would exceed $0.217n$. Then $2\deg(v)+\min(d_T^+(v),d_T^-(v))>1.085n$, which is excluded by the mixed-degree reduction. Therefore only two distinct parent vertices can require special placement.

## Choosing the two core images together

For an exceptional group of weight $j$ and sign $s$, use the list of vertices of $G'$ with direction-$s$ degree in $G$ at least $m-1+j$. The degree-half reduction gives $j<n/2$, so every such threshold is at most $0.865n$. Each list has at least $0.23n$ vertices. Indeed if $h$ vertices of the full host meet the threshold then

$$
\binom N2\le h(N-1)+(N-h)0.865n,
\qquad
h\ge\frac{(2n-2)(0.135n-1.5)}{1.135n-3}>0.237n.
$$

At most $300$ entries are deleted. One exceptional parent can be placed directly. If two have the same sign, the shorter of their two nested lists is large enough to contain the entire oriented core path between them. The oriented-path theorem suffices for any tournament of order at least the larger of eight and the path order, by extending the path pattern if necessary.

For two opposite signs let $A,B$ be their two lists. Their union is $V(G')$, since the sum of the thresholds is at most $2m-2+k<2n-3$. Put $I=A\cap B$, $X=A\setminus B$ and $Y=B\setminus A$. Let $\ell$ be the length of the joining core path. If $|I|\ge\max(8,\ell+1)$, the whole path embeds there.

Otherwise put $P=\max(8,\ell)\le0.194n$, which also bounds $|I|$. Call a vertex of $A$ good if it has the required final arc to some vertex of $Y$ when the path is read from the $A$ endpoint. If there are at least $P$ good vertices, embed the first $\ell$ path vertices entirely among them and then place the last vertex in $Y$. The reverse construction applies starting from $B$ and using $X$ for the final vertex. If both constructions fail, the two sets of bad vertices each have at least $0.23n-P+1>2$ vertices. Each bad set is directed uniformly against the requested orientation towards the opposite exclusive class. The half-pair hypothesis therefore gives $|X|,|Y|\le n-2$.

Now $|Y|\ge0.806n-300$ and the bad set in $A$ has at least $0.806n-299$ vertices. In any $h$-vertex tournament some pair has at least $(h-3)/4$ common neighbors in a specified direction. Indeed count the pairs of directional neighbors at each vertex and apply convexity with average degree $(h-1)/2$. Apply this within the bad set in its uniform direction towards $Y$. Including all of $Y$, the resulting pair has more than $n-2$ common neighbors because

$$
0.806n-300+\frac{0.806n-299-3}{4}>n-2.
$$

This contradicts the half-pair hypothesis. The simultaneous placements therefore exist.

## Completion

The placed part of the core is connected. It extends greedily within $G'$ because its minimum semidegree exceeds $m-1$. Each vertex added from the tree has only one already placed core neighbor. Every signed group now has enough neighbors in $G$ outside the core image to supply its own leaves, either by its special placement or by the bound $\lambda$.

A failed Hall set would have at least $n-1$ unused vertices outside its candidate union. Two distinct parent images in that set would have all those vertices as common neighbors in the opposite respective directions. Both signs at one parent would cover all unused vertices instead. The only possible Hall witness is therefore contained in a single group, which has enough neighbors. Hall's theorem attaches every leaf and contradicts avoidance.

## Further leaf-maximal restrictions and the cut inequality

The branch replacement also works for a nontrivial pendant branch $B$ of order $s$ whose attachment parent already has $j$ individual leaves in the sign of the attachment arc. Replace the branch by $s$ additional leaves with that sign. An embedding of the replacement gives $s+j$ available host neighbors of the parent in the proper direction. If $B$ is unavoidable at order $s+j$, embed it into those neighbors and use the remaining $j$ positions for the original individual leaves. The replacement has more leaves. Therefore, in a leaf-maximal avoided tree, each such branch satisfies $s\ge j+3$ under the smaller-order Sumner hypothesis. The sharpened Dross–Havet bound also rules it out whenever $s+j\ge\lfloor3(s+\ell_B)/2\rfloor-3$, where $\ell_B$ counts the branch's own leaves. For a core endpoint with exactly two original leaves of the same sign, the branch has order three and fits on four vertices. Thus its attachment parent cannot carry any original leaf whose sign matches the attachment arc.

The bounds on $J$ and $k$ alone still leave a nonempty proportional interval. For example $k/n=0.70$, $J/n=0.34$, and $q/n=0.18$ satisfy $q\le(k-J)/2+1$, $13J>2n+3k-o(n)$, and $J\le2k-n+o(n)$. Here the retained-endpoint surplus and the single largest group's stripping surplus are both negative at linear scale. Excluding this interval by recursive branch replacement would require more structural information about the actual branches. The simultaneous-placement proof above avoids such a classification.

The cut lower bound from failure of a size-$2j$ exact reserve reads

$$
e(L,V\setminus L)\ge(2j-|L|+1)(|L|-j+1)
\qquad(j\le |L|\le2j)
$$

for the relevant direction. The same-sign half-pair hypothesis already implies that in either direction all but at most one vertex have degree at least $\lceil(n-1)/2\rceil$. In fact any two degrees in the opposite direction sum to at most $3n-5$ by the union and intersection bounds. For $3\le j\le\lceil(n-1)/2\rceil-3$, the sum of degrees over $L$ is therefore at least $(|L|-1)(j+3)\ge|L|(j+1)$. Subtracting the internal arcs gives the required cut inequality automatically. For $a=2j-|L|$, the difference between $|L|(j+1)-\binom{|L|}2$ and the required right side is $2j-1+a(a-3)/2\ge0$. This leaves the cut test with scope to detect more uneven sign distributions or exceptional small scores.

## A mixed half-pair need not give a same-sign half-pair

For sufficiently large $n$, split $2n-4$ vertices into equal parts. Orient edges inside the parts fairly and independently, and orient cross-edges from the first part to the second with probability $0.84$. Add two vertices $x,y$. Fix $n-1$ of the original vertices as $B$ and let $C$ be the other $n-3$. Orient $x\to B\to y\to C\to x$ and $y\to x$. The pair $x,y$ then has a common signed set of size $n-1$ with opposite directions.

With probability approaching one the host has no same-sign half-pair. For a pair of original vertices, the expected common-neighbor count in either same direction among original vertices is at most $(1/4+0.84^2)n=0.9556n$. Hoeffding's inequality and a union bound over pairs keep it below $n-3$ even after adding the two distinguished vertices. The only directions of $x,y$ in which a common neighborhood could reach $n-1$ are the outdirection of $x$ and the indirection of $y$. Both neighborhoods equal $B$. An original vertex sees each other vertex of $B$ in a fixed specified direction with probability at most $0.84$, so a union bound rules out anyone sharing all of $B$ in either direction. The other distinguished vertex cannot share all of it either.

All original vertices have semidegrees $(0.66+o(1))n$ with high probability by concentration. Hence these hosts are far outside the linear near-regular band, and 2-strong for large orders. This example demonstrates the distinction between the two half-pair cases. Handling a mixed half-pair without a same-sign pair requires an additional embedding argument.
