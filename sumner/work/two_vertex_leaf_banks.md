# Banks for pendant paths of length two

This is a paper-level extension of the optimized leaf bank. It supplies an unconditional embedding criterion when a tree permits the removal of many pendant paths with two vertices outside the remaining tree.

## A bank of oriented pairs

Prescribe the two orientations along a path from a body vertex $v$ through a first vertex $x$ to a companion $y$. A pair $(x,y)$ with the required internal orientation is usable at $v$ if the edge from $v$ to $x$ has the prescribed orientation. Let $N$ bound the host order, and let $r$ be the required number of usable pairs for each vertex outside the bank.

The binomial potential from [the optimized bank proof](optimized_leaf_banks.md) works with pair selections. At a given stage, say that choosing a first vertex $x$ hits a surviving vertex $v$ when their edge is usable. These hits still have the property that exactly one of choosing $x$ hits $v$ and choosing $v$ hits $x$ holds for distinct $x,v$. Compute the same weights with the number of pairs remaining in place of the number of vertices remaining.

If each surviving vertex has a possible companion in the prescribed internal direction, choose the first vertex by the binomial potential and remove a suitable companion along with it. The extra removal can only decrease the new potential. Otherwise precisely one surviving vertex has no companion. It is the sink if the companion must be an outneighbor, or the source if it must be an inneighbor. In either case it is a possible companion for every other surviving vertex. Choose it for the companion and use the weighted cancellation argument on the remaining eligible first vertices. The omitted companion's previous weight was nonnegative. Thus the full potential again does not increase.

It follows that, if at least $2b$ host positions are available, there is a bank of $b$ disjoint ordered pairs such that every outside vertex can use at least $r$ pairs whenever $N\Pr[\operatorname{Bin}(b,1/2)<r]<1$. In particular $b=2r+\Delta_N(r)$ works with the same $\Delta_N$ as for single-leaf banks. The orientation of the pair is fixed at selection. A body vertex may use either orientation pattern by choosing its corresponding bank.

## An unconditional embedding criterion

Let $T$ have order $n$ and let $T_0$ be a connected induced subtree of order $s\ge2$ with $\ell$ leaves. Suppose each component of $T-T_0$ is either a single vertex or a two-vertex path attached to $T_0$ by one arc at an endpoint. There are two possible orientation patterns for a single vertex and four for a two-vertex path. For each pattern $\tau$ let $r_\tau$ be its number of components and $\eta_\tau\in\{1,2\}$ the number of vertices in each component. Thus $\sum_\tau\eta_\tau r_\tau=n-s$. Take $N=2n-2$.

If

$$
1+\left\lceil\frac{s-3\ell}{2}\right\rceil\ge\sum_\tau \eta_\tau\Delta_N(r_\tau),
$$

then every tournament on $N$ vertices contains $T$. Build disjoint banks for the patterns. They use $2(n-s)+\sum_\tau\eta_\tau\Delta_N(r_\tau)$ positions. The displayed condition leaves at least $\lfloor3(s+\ell)/2\rfloor-3$ positions for the body, which fits by the sharpened Dross–Havet bound. Since each body vertex has at least $r_\tau$ usable candidates in the bank for its pattern, greedy assignment of distinct gadgets completes the embedding.

One bound independent of the orientation counts is

$$
\sum_\tau\eta_\tau\Delta_N(r_\tau)\le 10(2\ln N-1)+2\sqrt{10(n-s)\ln N}.
$$

Indeed for $r\ge1$, $\Delta_N(r)\le2\ln N-1+2\sqrt{r\ln N}$, and $\sum\eta_\tau=10$. Apply weighted Cauchy–Schwarz to the square-root terms.

## One way to gain surplus after pruning

Let the nonleaf core $C$ of $T$ have order $m\ge3$ and $q$ leaves. Call a core leaf clean if it has exactly one neighbor among the original leaves. It and that original leaf form a two-vertex arm. For each nonleaf $v$ of $C$, let $t_v$ count its clean core leaf neighbors, and put

$$
r=\sum_v\min\{t_v,\deg_C(v)-2\}.
$$

Strip this many clean arms, taking at most $\deg_C(v)-2$ at any one parent. This creates no new leaves in the remaining core. Keep one original leaf at each of its $q-r$ remaining core leaves, and strip all other original leaves as one-vertex gadgets. The remaining body has $s=m+q-2r$ vertices and exactly $\ell=q-r$ leaves. Its surplus is therefore

$$
1+\left\lceil\frac{m-2q+r}{2}\right\rceil.
$$

The pair banks recover $r/2$ vertices of surplus up to rounding compared with the single-leaf pruning criterion. This yields embeddings for classes where $m-2q$ alone is too small but many clean arms can be stripped without exposing new endpoints. For a parent with a signed sibling group of size $J\ge2$, at least $2q-k+J-2$ core leaves are clean. Among the other $q-1$ core leaves, every nonclean one uses at least one extra original leaf after assigning one leaf per parent. The available original leaves outside the large group number at most $k-J$, which gives the bound. The clean-leaf count alone does not bound $r$ below by a positive fraction, since some clean arms may have a degree-two parent in the core.
