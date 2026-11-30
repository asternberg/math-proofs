# A limit of the exact reserve for a large signed sibling group

This is a paper-level obstruction to a reserve construction. In particular, a universal reserve of size $2J$ for a group of $J$ leaves cannot always be obtained by the tournament axioms, even in a far-from-regular, 2-strong host that has no nontrivial complete half-host pair. The construction does not assert failure to embed the tree.

## The host

For an arbitrarily large prime $p\equiv3\pmod 4$, let $Q$ be the Paley tournament on $\mathbb F_p$, with $x\to y$ when the quadratic character $\chi(y-x)$ is $1$. Take a disjoint odd set $Z$ of size $e=p/20+O(1)$ and orient every edge between $Q$ and $Z$ independently from $Q$ to $Z$ with probability $1/3$. The tournament within $Z$ can be arbitrary. The host order $N=p+e$ is even. Write $n=N/2+1$ and use $\eta=1/100$.

With positive probability for all sufficiently large $p$, all of the following hold.

- Every vertex of $Z$ has between $(1/3-\eta)p$ and $(1/3+\eta)p$ inneighbors in $Q$. Every vertex of $Q$ has between $(1/3-\eta)e$ and $(1/3+\eta)e$ outneighbors in $Z$.
- Any two distinct vertices have fewer than $(4/9+\eta)p+1$ common neighbors in $Q$ under any two choices of directions, which may differ.

The first item follows from Hoeffding's inequality and a union bound. For the second, two vertices of $Z$ have a signed common-neighbor count distributed as a binomial with $p$ trials and success probability at most $4/9$. One vertex in each part has at most $(p-1)/2$ deterministic candidate neighbors from its Paley vertex and independent success probability at most $2/3$ at each of those candidates. These estimates permit a union bound over all such pairs and both signs.

For two Paley vertices $x\ne y$, the signed common-neighbor count is at most $(p+1)/4$. Indeed the character product satisfies $\sum_z\chi(z-x)\chi(z-y)=-1$. Substitute $w=(z-x)/(z-y)$ for $z\ne y$, which takes every value in $\mathbb F_p\setminus\{1\}$ once. The quadratic character of the squared denominator is $1$, so the sum is $\sum_{w\ne1}\chi(w)=-1$. Expand the product of the two signed neighbor indicators away from $x,y$. The two linear terms sum to $0$ or $\pm2$, and the quadratic term is $1$ or $-1$, giving the stated bound.

Counting all $e$ possible neighbors in $Z$ in addition still gives fewer than $N/2$ common signed neighbors, since $4/9+\eta+1/20< (1+1/20)/2$. Thus no directed complete pair with $|A|\ge2$, $|B|\ge N/2$ exists. Even if the two small-side vertices are required to point in different directions across the pair, the common large side remains smaller than $N/2$.

Every Paley vertex has outdegree below $n-2$ for all large $p$, since it has $(p-1)/2$ outneighbors in $Q$ and at most $(1/3+\eta)e$ in $Z$. Every vertex of $Z$ has outdegree above $n-1$, since it has at least $(2/3-\eta)p$ outneighbors in $Q$. The host has no near-regular vertices. Some vertex of $Z$ has at most $(e-1)/2$ inneighbors in $Z$, so the semidegree deficit is at least $(1/6-\eta)p+1/2$, which exceeds $p/7$.

The host is 2-strong. The Paley tournament remains strongly connected after deleting any one vertex. Indeed its minimum semidegree is then at least $(p-3)/2$, while a complete directed cut would force some vertex in its smaller part to have one directional degree at most the average internal degree of that part, at most $(p-3)/4$. After a deletion anywhere in the host, every surviving vertex of $Z$ retains both an in- and an outneighbor in the strongly connected Paley part. This gives directed walks to and from that part.

## No exact universal reserve

Fix any integer $1\le J\le p/7$. Suppose a set $R$ of size $2J$ supplies at least $J$ outneighbors to every vertex outside $R$. Put $R_Q=R\cap Q$, $R_Z=R\cap Z$, and $U=Q\setminus R_Q$. Regularity of $Q$ gives

$$
e_Q(U,R_Q)=|U|\,|R_Q|/2.
$$

This follows by summing indegrees over $R_Q$ and subtracting its internal arcs. If $R_Z$ is nonempty, each $z\in R_Z$ receives fewer than $|U|/2$ arcs from $U$, because $|U|\ge p-2J\ge5p/7$ and $1/3+\eta<5/14$. The total number of outneighbors in $R$ summed over $U$ is then strictly less than $|U|( |R_Q|+|R_Z|)/2=J|U|$, a contradiction.

If $R_Z$ is empty, equality of the mean forces every $x\in U$ to have exactly $J$ outneighbors in $R$. Hence $\sum_{y\in R}\chi(y-x)=0$ for every $x\in U$. By Euler's criterion the finite-field polynomial

$$
P(X)=\sum_{y\in R}(y-X)^{(p-1)/2}
$$

vanishes at all $p-2J\ge5p/7$ of these points. Its degree is $(p-1)/2$ and its leading coefficient is $-2J$, nonzero in $\mathbb F_p$. This is impossible. Reversing the host instead gives the obstruction for in-neighbors.

For example $J=\lfloor p/7\rfloor$ is linear in $n$ and below the elementary degree-half threshold. This family rules out the following strengthening of the reserve method. Remove a single signed sibling group, reserve exactly twice its size as in a smaller-order Sumner induction, and require the reservation to extend every possible parent placement. The alternative rounding-surplus criterion in [the optimized bank note](optimized_leaf_banks.md) allows a larger reserve, and an adaptive proof may choose a suitable parent image without insisting on the universal reserve property.

## A weaker fixed-embedding criterion

If a host has no pair of distinct vertices with $n-1$ common neighbors in any prescribed pair of directions, then any core embedding extends as soon as each signed parent has enough free neighbors for its own group. Indeed a Hall obstruction would leave at least $n-1$ unused vertices outside its candidate union. Two distinct parent images in the obstruction would share all those vertices in the opposite directions. Two signs at the same parent would instead cover the whole unused set. The only remaining Hall witness is contained in one signed sibling group.

In particular, take one signed group as an anchor and let $J_2$ be the largest group size among all other signed parent categories. If $\delta^0(G)\ge m-1+J_2$, pin the anchor at a host image with at least $n-1$ neighbors in the chosen direction. Greedy core extension preserves the pin. The anchored group has at least $k$ free neighbors, and every other group at least $J_2$. This proves the embedding under the stated signed common-neighbor condition. It allows a semidegree deficit of $k-J_2$, which can be much larger than the uniform semidegree band.
