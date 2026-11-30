# Optimized leaf banks and large signed sibling groups

This is a paper-level argument. It uses the sharpened Dross–Havet bound already formalized as `ProofWork.DrossHavet.embeds_dross_havet_three_halves`. In terms of the order $s\ge2$ and number of leaves $\ell$ of the tree to be embedded, this bound requires $\lfloor 3(s+\ell)/2\rfloor-3$ host vertices. [Dross and Havet, *On the unavoidability of oriented trees*](https://arxiv.org/abs/1812.05167)

Let $T$ be an oriented tree on $n\ge3$ vertices with $k$ leaves, $m=n-k\ge2$ nonleaves and $q$ leaves in the nonleaf core. Let $J$ be the largest number of leaves of one sign at a single parent. Write $N=2n-2$, $L=\ln N$ and $E=\lfloor(3k-n)/2\rfloor$.

## The optimized deterministic bank

Let $b$ be the bank size and $r$ the required number of neighbors in one specified direction. For distinct host vertices $x,v$, choosing $x$ hits $v$ when their edge gives $v$ the required neighbor. Exactly one of choosing $x$ hits $v$ and choosing $v$ hits $x$ holds. After choosing $i$ bank vertices, let $h_i(v)$ count hits at a surviving vertex $v$. Assign that vertex the weight

$$
w_i(v)=\Pr[\operatorname{Bin}(b-i,1/2)<r-h_i(v)].
$$

For $i<b$, let $\Delta(v)$ be the difference between the next weights on a miss and a hit. This is nonnegative, and the current weight is the average of those two weights by revealing one fair Bernoulli trial. Choosing a surviving $x$ changes the total weight by

$$
-w_i(x)+\frac12\sum_{v\ne x}\Delta(v)\bigl(1-2\mathbf{1}_{\text{$x$ hits $v$}}\bigr).
$$

Multiply this change by $\Delta(x)$ and sum over choices of $x$. The off-diagonal terms cancel in pairs. The remaining terms are nonpositive. If any $\Delta(x)>0$, some choice has nonpositive change. If all $\Delta$ vanish, every choice has nonpositive change. Thus choosing a witness of least remaining total weight makes the potential nonincreasing. Its final value counts the surviving vertices with fewer than $r$ hits. Their number is zero whenever $N\Pr[\operatorname{Bin}(b,1/2)<r]<1$.

For integer $r\ge1$, put

$$
\Delta_N(r)=\left\lfloor L+\sqrt{L^2+4L(r-1)}\right\rfloor-1,
\qquad \Delta_N(0)=0.
$$

A bank of size $2r+\Delta_N(r)$ gives at least $r$ neighbors to every outsider, provided that many vertices are available. For $r\ge1$, put $y=\Delta_N(r)+2$ and $b=2(r-1)+y$. The definition gives $y>L+\sqrt{L^2+4L(r-1)}$, so $y^2>2Lb$. Hoeffding's inequality gives

$$
N\Pr[\operatorname{Bin}(b,1/2)\le r-1]\le N\exp\left(-\frac{2(b/2-r+1)^2}{b}\right)=N\exp\left(-\frac{y^2}{2b}\right)<1.
$$

For a fixed $b$ the same argument guarantees

$$
r_b=\max\left(0,\left\lceil b/2-\sqrt{bL/2}\right\rceil\right)
$$

neighbors per outsider. If $r_b>0$, then $r_b-1<b/2-\sqrt{bL/2}$, so the strict Hoeffding threshold holds. The case $r_b=0$ is immediate. A second bank can be built in the complement of the first, with the same upper bound $N$ on the initial number of vertices.

## Sufficient conditions depending only on $n,k,J$

Keep one original leaf at each of the $q$ core leaves and strip all other original leaves. Every core leaf has an original leaf available, and these original leaves are distinct. The residual tree has $m+q$ vertices and exactly $q$ leaves. A parent carrying a signed group of size $J$ accounts for at most one of those $q$ retained leaves. Thus $q\le k-J+1$.

Write $r_+$ and $r_-$ for the numbers of stripped leaves in the two directions. The two disjoint banks can absorb all stripped leaves if their total size is at most $N-\lfloor3(m+2q)/2\rfloor+3$. After subtracting $2(r_++r_-)=2(k-q)$, the available surplus is

$$
1+\left\lceil\frac m2\right\rceil-q\ge J-E.
$$

Define

$$
D_N(k)=\left\lfloor 2L+2\sqrt{L^2+2L(k-2)}\right\rfloor-2.
$$

For two positive counts, concavity of the square root and $r_++r_-\le k$ give $\Delta_N(r_+)+\Delta_N(r_-)\le D_N(k)$. For a single positive count $r\ge2$, the mixed estimate at $k=r$ still bounds $\Delta_N(r)$ since $L>4/3$ and

$$
4\bigl(L^2+2L(r-2)\bigr)-\bigl(L^2+4L(r-1)\bigr)=L(3L+4r-12)>0.
$$

The case of one stripped leaf follows by monotonicity from $r=2$, and the case of zero requires no bank. Consequently **$J-E\ge D_N(k)$ suffices** in every tournament on $N$ vertices. Embed the residual tree outside the banks, then attach the leaves greedily within their corresponding banks. Each leaf has at least the full number of required leaves in its bank available before any leaves are attached.

A stronger sufficient condition for one large group is **$J-E\ge\Delta_N(J)$**, with $J\ge2$. Strip just the $J$ leaves in one largest group, retaining one of them only if stripping all would expose their parent as a new leaf. If $r\in\{J-1,J\}$ leaves are stripped, the residual tree has $n-r$ vertices and $k-r$ leaves. The available surplus above the single bank's $2r$ positions is exactly $1+r-E$. This is at least $J-E$, and $\Delta_N(r)\le\Delta_N(J)$, so the same embedding and greedy extension apply. This condition uses the actual leaf count of the partially pruned tree.

## The remaining interval without a complete half-host pair

Assume that no disjoint $A,B$ have all their edges in one direction with $|A|\ge2$ and $|B|\ge n-1$. The pruned core alone fits into $\lfloor3(m+q)/2\rfloor-3\le\lfloor3(n-J+1)/2\rfloor-3$ vertices. Hence two disjoint banks can each have size

$$
b=\left\lfloor\frac{2n+1-\lfloor3(n-J+1)/2\rfloor}{2}\right\rfloor
 =\left\lfloor\frac{n+3J}{4}\right\rfloor.
$$

Embed the pruned core outside the banks. If the leaves cannot be attached, let $S$ be a Hall witness, and let $U$ be its union of possible unused images. At least $n+k-1-|S|\ge n-1$ unused vertices lie outside $U$. If two distinct parents support leaves of the same sign in $S$, their images and these unused vertices form the forbidden half-host pair. Thus $S$ contains at most $J$ leaves of each sign. Each sign represented in $S$ supplies at least $r_b$ distinct choices in its bank. For a mixed witness these lower bounds add because the banks are disjoint. Thus **$J>r_b$ is necessary** for failure.

In a smallest counterexample, the degree-half reduction also gives $J\le\lfloor(n-4)/2\rfloor$, because a parent of $J$ leaves has at least one core neighbor. The preceding lower bound, with $b\ge(n+3J-3)/4$ and $b\le(5n-12)/8$, yields

$$
J>\frac{n-3-2\sqrt{(5n-12)L}}5.
$$

The known few-leaf case allows $3k>n+3$ and hence $E\ge2$. The single-bank sufficient condition gives the additional upper bound

$$
J\le E-2+\left\lfloor3L+\sqrt{9L^2+4L(E-3)}\right\rfloor.
$$

Indeed failure of that criterion gives $R=J-E+2\le L+\sqrt{L^2+4L(J-1)}$. If $R\le L$ the displayed upper bound already follows. Otherwise squaring $R-L$ gives $R^2\le6LR+4L(E-3)$. This is also a valid restriction when $J=1$, since $J-E<\Delta_N(J)$ then holds automatically. Taken together these bounds give $J\ge n/5-O(\sqrt{n\log n})$ and $k\ge7n/15-O(\sqrt{n\log n})$ in the no-half-pair residual. The exact bound $J>r_b$ is available for checking individual $(n,k,J)$.

## Choosing the core in a score class and banking the small groups

There is another sufficient condition in the no-half-pair case that uses the sizes of the other signed groups. Choose a group of weight $J$ and sign $\sigma$. For each direction $s$, let $J_s'$ be the largest group of sign $s$ among the remaining categories, or zero if there is none. Put $t=k-J-J_{-\sigma}'$ and $c=\lfloor(n-1)/2\rfloor$. Then the following inequality suffices, with no semidegree hypothesis:

$$
\left\lceil\frac{c+Nt}{c+t}\right\rceil
\ \ge\ \left\lfloor\frac{3(m+q)}2\right\rfloor-3
 + \sum_{s\in\{+,-\}}\bigl(2J_s'+\Delta_N(J_s')\bigr).
$$

To see the left-hand bound, let $D=\lfloor(3n-5)/2\rfloor$. In direction $\sigma$, at most one host vertex has degree above $D$. Indeed the union of two directional neighborhoods has at most $N-1$ vertices because it contains only one of their two centers. Their intersection has at most $n-2$ by the no-half-pair assumption. Hence the two degrees sum to at most $3n-5$. Let $H$ comprise the vertices of direction-$\sigma$ degree at least $n-1-t$. Summing scores gives

$$
\binom N2\le |H|D+(N-|H|)(n-2-t)+(N-1-D).
$$

Rearranging, with $D-n+2=c$, yields $|H|\ge\lceil(c+Nt)/(c+t)\rceil$.

Build the two banks with requirements $J_s'$. Even if all bank vertices came from $H$, the displayed sufficient inequality would leave enough of $H$ to embed the pruned core using Dross–Havet. The chosen heavy group now has at least $n-1-t-(m-1)=J+J_{-\sigma}'$ unused neighbors in its direction. Any Hall witness in this host contains at most one parent category of each sign. If the heavy group occurs, its neighborhood alone covers the maximum possible witness size $J+J_{-\sigma}'$. Otherwise the banks cover the two respective demands, using disjoint candidates if both signs occur. This completes the embedding.

For example, the inequality applies for all sufficiently large orders to proportions $k/n\to0.65$, $q/n\to0.19$, $J/n\to0.25$, and $\max_s J_s'\le 0.01n$. In this range the left side is at least $(0.876-o(1))n$, while the right side is at most $(0.85+o(1))n$. The one-group surplus condition above fails there, and $m-2q$ is negative.
