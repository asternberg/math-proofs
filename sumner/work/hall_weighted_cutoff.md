# A Hall bound with a growing semidegree deficit

Let $D$ be an oriented tree on $n$ vertices with $k$ leaves and at least two nonleaves. If $1\le a\le k$, $k\ge a(a-1)+1$, and a tournament $G$ on $2n-2$ vertices has minimum semidegree at least $n-1-a$, then $G$ contains $D$. The proof uses the existing master Hall criterion and no smaller-order Sumner hypothesis.

A signed parent category consists of the leaves at one core vertex in one direction. Ignore empty categories, write $w(P)$ for the number of leaves in category $P$, and let $\lambda$ be the maximum category weight. The weights sum to $k$.

Suppose that the master criterion fails for every anchor of weight $\lambda$. Fix one such anchor $P$. Its Hall witness uses no leaves of $P$. If its deficit is $d$, it therefore satisfies $\lambda\le d<a$. Set $t=2(a-\lambda)-1$ and $t_d=2(a-d)-1$. The master score inequality for each sign, without its nonnegative boundary term, bounds the number of selected parents of that sign by $t_d$. Thus, for the selected nonempty categories $B$,
\[
 k-d\le \sum_{Q\in B}w(Q)\le 2t_d\lambda,
 \qquad B\subseteq \{\text{categories}\}\setminus\{P\}.
\]

If $d>\lambda$, write $e=d-\lambda\ge1$. Since $\lambda\ge1$, both $e$ and $\lambda$ are at most $e\lambda$. In particular $d=e+\lambda\le4e\lambda$. Together with $t=t_d+2e$, this gives $k\le 2t\lambda$. But
\[
 a(a-1)-2t\lambda = (a-2\lambda)(a-2\lambda-1)\ge0,
\]
since the two factors are consecutive integers. Therefore every maximum-weight anchor must have $d=\lambda$.

With $d=\lambda$, the witness has all the weight outside its anchor. Every nonempty category other than its anchor is consequently selected. The condition $k>a(a-1)\ge2t\lambda$ implies at least $2t+1$ nonempty categories. Each witness selects at most $t$ per sign, so there are exactly $2t+1$ categories, and removing any maximum-weight anchor leaves exactly $t$ categories of each sign.

At least $t$ categories have each sign. The total shortfall of all category weights from $\lambda$ is $(2t+1)\lambda-k$. The identity
\[
 a(a-1)+t-(2t+1)\lambda=(a-2\lambda)^2+a-\lambda-1\ge0
\]
implies that the shortfall is less than $t$. Each sign therefore has a category of weight $\lambda$. Removing a positive anchor and removing a negative anchor cannot both give $t$ categories of each sign. This proves that a maximum-weight anchor satisfies the master criterion.

For example, the bound covers the entire $[n-5,n+2]$ score band for trees with at least 13 leaves and two nonleaves. More generally, it permits deficits on the order of $\sqrt{k}$. Larger deficits remain beyond this argument.

The cutoff is sharp for the abstract two-sign counting argument. For $a\ge2$, put $\lambda=\lfloor a/2\rfloor$ and $t=2(a-\lambda)-1$. Take $t$ categories of each sign, all of weight $\lambda$. Their total weight is $2t\lambda=a(a-1)$. After excluding any anchor, the remaining categories have counts $t-1$ and $t$ in some order and weight $k-\lambda$, so they satisfy the relaxed witness bounds with deficit $\lambda$. Additional information about the core or the host is required to remove this case.
