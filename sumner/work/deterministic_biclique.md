# A directed complete bipartite pair in a smallest counterexample

Let $T$ be an oriented $n$-vertex tree with $k$ leaves and $m=n-k≥2$ nonleaves. Let $J$ bound the number of leaves of either one sign at any one parent. Write $N=2n-2$. Assume Sumner for trees of order $m$. If $T$ fails to embed in an $N$-vertex tournament, then for each nonnegative integer $r$ with

$$
2^r 3^k N < 4^k
$$

there are disjoint vertex sets $A,B$, with all edges between them in one direction, such that $2J|A|>r$ and $|B|≥n-1$. This has no minimum-degree assumption.

In particular, for $n≥210$ and $3k>n+3$, one obtains $J|A|>⌊k/8⌋$. Indeed $s=⌊k/8⌋≥9$ and $N≤6k-10≤48s+32≤2^s$. The last inequality follows by induction from $s=9$. Taking $r=2s$ satisfies the displayed inequality because $8·3^8<4^8$ and $k≥8s$.

## Building the reserve

Work in any current set of vertices and choose witnesses for a single sign. Initially each surviving vertex has weight one. After each witness is chosen, remove it. Halve the weight of every surviving vertex that has the required edge to the witness. A witness can always be chosen so that the vertices it hits, together with itself, account for at least half the total previous weight. To see this, sample the witness with probability proportional to its weight. In the weighted double sum over ordered pairs, the off-diagonal contributions in each direction are equal, and each diagonal contribution counts as a removal. Thus some witness attains the stated bound. The choice can be made by computing that weight at every remaining vertex.

Each round leaves total weight at most three quarters of the previous total. After $k$ rounds an outside vertex with $h$ hits has weight $2^{-h}≤N(3/4)^k$. The displayed numerical hypothesis implies $h≥r$. Apply the construction twice, first for one sign and then for the other on the remaining vertices, obtaining a reserve of size $2k$. Each outside vertex has at least $r$ neighbors in the reserve of each sign.

The formal proof uses integers. With $j$ witnesses chosen, multiply all weights by $2^j$, so the weight of a vertex is $2^{j-h}$. A hit preserves its integer weight and a miss doubles it.

## The Hall obstruction

Embed the $m$-vertex core outside the reserve by the order-$m$ hypothesis. Every leaf now has at least $r$ possible images among the unused vertices. Let $F$ be all unused vertices, of cardinality $n+k-2$. If the embedding does not extend, some set $S$ of leaves has a union $U$ of allowed images with $|U|<|S|$. Thus $|S|>r$ and $|F\setminus U|≥n-1+k-|S|$. At least half the leaves of $S$ have the same sign. Their distinct parents number at least $|S|/(2J)$. The images of these parents form $A$, and $B=F\setminus U$. Each edge between $A$ and $B$ points against the requested sign.

These conclusions force two disjoint vertex sets with uniform edges between them. They need not exhaust the host, so a theorem about a partition of the entire tournament cannot be applied directly.

The Lean statements for the general estimate and the leaf-rich numerical bound are `SumnerTreeBank.embeds_or_biclique` and `SumnerTreeBank.embeds_or_biclique_leaf_rich`. They use the upstream `Embeds` definition. The reserve and Hall arguments are in `DeterministicLeafBank.lean` and `BankHallBiclique.lean`.

## A prescribed direction

A further paper refinement allows a chosen sign for $A$ if the leaf counts supply two asymmetric banks. Let $q$ be the number of leaves of the opposite sign, let $J_σ$ be the target sign's maximum multiplicity, and split $2k=t_0+t_1$. Assume $2^q3^{t_0}N<4^{t_0}$ and $2^r3^{t_1}N<4^{t_1}$. For example, putting $b=⌈log₂ N⌉$, it suffices that $5⌈(q+b)/2⌉+5⌈(r+b)/2⌉≤2k$ by $4·3^5<4^5$ for positive block exponents.

Reserve $t_0$ vertices to supply $q$ neighbors in the opposite sign to every outside vertex and $t_1$ disjoint vertices to supply $r$ target-sign neighbors. Embed the core in the complement, then greedily match all $q$ opposite-sign leaves in their own bank. At this point the remaining leaves have the target sign. In a failed Hall set $S$ let $d_σ=k-q-|S|$. The target bank gives $|S|>r$. Its parent images $A_σ$ now satisfy $J_σ|A_σ|≥k-q-d_σ$, and all of them have the wrong direction towards a common $B_σ$ of size at least $n-1+d_σ$. The $q$ already used leaves are excluded from the free set in this count.

When both allocations are feasible, apply them separately. The two large sets meet in at least $d_++d_-$ vertices. Thus if this intersection is small, the two witnesses together contain almost all leaves of their respective signs. When it is nonempty, it is the middle of the complete directed chain $A_-→(B_-∩B_+)→A_+$. The constructions can use different embeddings of the core.

## A limit on a stronger cut dichotomy

Fix $0<ε<1/2$, and split an even host into equal sets $H,L$. Orient internal edges independently and fairly. Orient each cross-edge from $H$ to $L$ independently with probability $1/2+ε$. For fixed $η>0$, with probability approaching one all disjoint pairs of vertex sets of size at least $ηN$ have directed densities between $1/2-ε-o(1)$ and $1/2+ε+o(1)$. Hoeffding's inequality and a union bound over at most $4^N$ pairs prove this, for example with error $N^{-1/4}$. The same argument puts every $H'$-to-$L'$ density in $1/2+ε±o(1)$ when $H'⊆H,L'⊆L$ both have size at least $ηN$.

Every induced set $S$ of size at least $(1/2+η)N$ has both parts of size at least $ηN$. Put $h=|S∩H|$, $l=|S∩L|$, and call its cross density $p$. The mean internal outdegrees of the two parts, measured in $G[S]$, are $(|S|-1)/2+(p-1/2)l$ and $(|S|-1)/2-(p-1/2)h$, respectively. Consequently $δ^0(G[S])≤(|S|-1)/2-(ε-o(1))|S|/2$. With $ε=0.1$, there is neither an induced near-regular host above half the order nor any linear pair with density substantially greater than $0.6$. The deterministic theorem above does apply when $J$ is bounded and $k$ is linear, since such hosts then lack the complete linear pair it would force.
