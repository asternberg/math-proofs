# Balanced cyclic tournaments with sparse cross-edge errors

These are written research arguments. The unperturbed cyclic partition theorem has a separate Lean proof in `CyclicLeafDensity.lean`.

Let a tournament on $2n-2$ vertices have three parts of sizes differing by at most one. Fix their cyclic order. Call a cross-edge wrong if it goes against the cyclic order, and let $d$ bound the maximum degree of the undirected graph of wrong edges. There is no condition on the three induced tournaments.

**Theorem 1.** Every oriented tree of order $n ≥ 9$ embeds if the wrong edges form a matching. The proof is unconditional in both the host interiors and the tree degrees. For $n ≥ 7$, the smaller-degree argument alone covers trees whose maximum degree is smaller than every block.

**Theorem 2.** For $d ≥ 1$, if $n ≥ 4096d^3$, every oriented $n$-vertex tree of maximum degree at most $(n-1)/2$ embeds. Consequently a smallest counterexample in this host class has $n<4096d^3$. This last conclusion applies to a globally smallest counterexample and uses smaller orders of the unrestricted conjecture.

**Theorem 3.** If $d ≥ 1$ and $n ≥ 131072d^3$, the host contains every oriented $n$-vertex tree. This theorem uses no smaller-order instance of Sumner and no asymptotic embedding theorem.

## Choice of blocks and leaves

Root the tree and give each arc an increment of $1$ in the direction of the arc, working modulo three. Rotate labels so a largest tree color of size $h$ uses a largest host block of size $a$. The other host sizes are $b_1,b_2$, the tree class sizes $c_1,c_2$. Colors are independent. The incidence-degree sum of the heavy class is at most $n-1$, since it meets each tree edge at most once. Thus this class has at least $2h-n+1$ leaves. Both the coloring and this count are kernel-checked in `CyclicTreeColor.lean`.

If $h ≤ a$, all natural classes fit. Indeed a violation elsewhere implies two tree classes have size $a$, hence $2a ≤ n$. Since $2n-2 ≤ 3a$, this gives $a ≤ 2$, impossible for $n ≥ 7$.

Otherwise set $t=h-a$. There are at least $2t$ heavy leaves, because $2a ≥ n-1$. Move $t$ of them to their parents' colors. If a parent has $ℓ$ such leaves, select at most $⌈ℓ/2⌉$ of them. The sum of these allowances is at least $t$. Each light center now carries $r ≤ ⌈Δ/2⌉$ moved leaves, all of one sign. The rest of the light vertices are centers carrying zero leaves. For the light block $i$ let $t_i$ count the leaves moved there and $s_i=b_i-c_i-t_i$ be its number of spare positions. When $t>0$,

$$
s_i ≥ b_i-(n-h)-t=a+b_i-n ≥ (b_i-2)/2.
$$

The final inequality follows from $a ≥ b_j$ and $2n-2=a+b_i+b_j$. When $t=0$, $c_i ≤ n/2$ for each light class, so $s_i ≥ b_i-n/2$.

A center with $r>0$ leaves can be packed into any $2r$ available vertices of its block. The average degree is $r-1/2$, so some vertex has at least $r$ neighbors in the required direction. Packing consumes only $r+1$ vertices.

## Proof of Theorem 1

With the original color classes fitting, assign the classes one at a time by the following matching argument. It also applies to the heavy class after shifting leaves. For one new class of size at most the number $b$ of available positions, a proposed vertex and position are incompatible only if an already embedded tree neighbor would use a wrong edge. If Hall's condition fails, an all-incompatible rectangle $X × Y$ satisfies $|X|+|Y|>b$. Each position in $Y$ has one wrong neighbor, already occupied by a tree vertex adjacent to every row in $X$. Distinct positions give distinct such vertices. Two rows and two columns would therefore form a cycle of length four in the tree. If either side is a singleton, the other side has size $b$ and a tree vertex has at least $b$ neighbors, contradicting the degree bound. The resulting injection preserves all previously assigned incidences.

If $t>0$, embed both light blocks first. Remove moved leaves and order the light centers by a rooted traversal of their induced forest, so at most one earlier *light center* is adjacent to each new center. Earlier moved leaves attach only to their own center. Thus at most one position is forbidden for the new center. Because $Δ<a$, a heavy class of size $n-1$ is impossible: its complement would be a single vertex incident to every edge. Hence $t ≤ n-2-a$, and

$$
s_i ≥ a+b_i-n ≥ n-2-a ≥ t ≥ r
$$

by $2a+b_i ≥ 2n-2$. Also $s_i ≥ 1$, since each light block has size at least four. At each nonempty package at least $s_i+r+1 ≥ 2r+1$ positions are available, so remove the one potentially forbidden position and pack the star. An ordinary center also has a suitable position. Finish by the matching argument for the heavy class.

### Trees with a high-degree vertex

Now let $n ≥ 9$ and write $b$ for the smallest host block size. Then $b ≥ (2n-4)/3 > n/2$. If some vertex $z$ has degree at least $b$, every other tree vertex has degree at most $n-b<b$. Indeed the degree sum of two distinct tree vertices is at most $n$. Adjacent vertices have disjoint neighbor sets and nonadjacent vertices have at most one common neighbor and are both outside those sets.

Stars can be placed directly. If the center requires $p$ outneighbors and $q$ inneighbors, with $p+q=n-1$, at most $2p-1$ vertices have outdegree below $p$ when $p>0$, by averaging their induced tournament. When $p=0$ the deficient set is empty. The dual estimate holds for $q$. These two sets together have fewer than $2n-2$ vertices. Hence assume the tree is not a star, so $h ≤ n-2$.

For $h>a$, the vertex $z$ is light because every member of the independent heavy class has degree at most $n-h<b$. This time shift $t=h-a+1$ heavy leaves, leaving one heavy position free. All $t$ can be chosen adjacent to $z$. At most $n-h-1$ neighbors of $z$ lie outside the heavy class, and the color-degree bound gives at most $n-h-1$ heavy nonleaves. The resulting lower bound for the heavy leaf neighbors of $z$ is $b-2(n-h-1)$. Subtracting $t$ gives $h-c-1 ≥ 0$, where $c=2n-2-a-b$ is the third host block size and $c ≤ a$.

Place $z$ and the $t$ selected leaves in its own light block as a signed star. The block has enough positions since $2t ≤ 2n-2-2a ≤ b$. Fill the remainder of that color arbitrarily. Its ordinary vertices have no arcs to one another and no arcs to these moved leaves. There is enough space since $b_i-c_i-t ≥ a+b_i-n-1 ≥ 0$. Next place each of the two remaining classes by the same forbidden-rectangle Hall argument. Every row now has tree degree less than $b$, and the full capacity of the new block is available. Each of these two blocks has a spare position, since the heavy count is $a-1$ and the other light count is at most $n/2$. A singleton column therefore cannot produce a violating rectangle either.

If $h=a$ and $z$ has a heavy leaf neighbor, apply the same construction with $t=1$. If $h=a$ and it has none, keep all colors and start by mapping the entire color of $z$ arbitrarily. The heavy class has a leaf since $2a-n+1>0$. Even if a heavy column's wrong neighbor is $z$, at least that leaf is compatible with the column. Every other possible wrong neighbor has degree less than $a$. Thus Hall still holds in the saturated heavy class. Finally, when $h<a$, start with the color of $z$ and use Hall for both remaining classes. Every block has a spare position and every new row has degree below $b$.

## Prime examples

Take any balanced triple of blocks, each of size at least four, and reverse a perfect matching of cross-edges. Such a matching exists because the total is even and no block exceeds half the total. Explicitly, if the sizes are $a,b,c$, match $(a+b-c)/2$ pairs across the first two blocks and use the cyclic analogues across the other two pairs.

The resulting tournament is prime regardless of the block interiors. A homogeneous set $S$ of size at least two lying inside one block is distinguished by the matching partner of one of its members. If $S$ meets two blocks, then a fixed pair of representatives forces all but at most two vertices of the third block into $S$. Each remaining third-block outsider would otherwise see the two representatives in different directions. There are at least two third-block members. An outsider from either original block therefore sees at least one of those members in the ordinary cyclic direction. To see $S$ uniformly, its edge to a fixed representative of the other original block must be wrong. Thus each original block has at most one outsider. Now every block has at least two members of $S$. Any outsider has correctly directed edges to members of both other blocks, in opposite directions, so $S$ is the full host.

## Proof of Theorem 2

Set $L=⌊ n/(32d)⌋$. Mark every tree vertex of degree greater than $L$. Their number $K$ satisfies $K<64d$, by the tree degree sum and $L+1>n/(32d)$. No moved leaf is marked. Map all marked centers first. Maintain disjoint wrong-neighbor sets for their images. Relative to a previous marked image, at most $d^2$ new positions would share a wrong neighbor with it, and at most $d$ more would violate a prescribed tree edge to it. Thus at most

$$
D=64d(d^2+d) ≤ 128d^3 ≤ n/32
$$

candidate centers need to be excluded at any marked insertion. Take these exclusions inside the block where that center belongs. An earlier marked heavy center uses one position. There is space for every marked heavy center, since $a ≥ (2n-2)/3>K+D$.

For $t>0$, the integer bound $b_i ≥ (2n-4)/3$ gives $s_i ≥ n/3-2$. Each package has $r ≤ ⌈Δ/2⌉ ≤ (n+1)/4$. Hence $s_i-r ≥ n/12-9/4 ≥ D$. For $t=0$, the light-block slack is at least $n/6-4/3 ≥ D$. In both cases one may discard $D$ potential center positions and still place the current package, since at least its $r+1$ consumed positions plus the final spare positions remain available. The selected leaves require no cross-edges.

Next place all unmarked light centers in a rooted-forest order of the subgraph they induce. Each has at most one earlier unmarked light neighbor and at most $K$ marked neighbors. The number of forbidden center positions is at most $(K+1)d ≤ D$, so the same packing argument applies.

It remains to inject the unmarked heavy vertices into the unused heavy positions. Each row of the incompatibility relation forbids at most $dL$ positions, since its tree degree is at most $L$. Each column forbids at most $Δ+(d-1)L$ rows: its at most $d$ previously mapped wrong neighbors include at most one marked center by construction. If no such neighbor is marked, use the fact that every degree is at most both $L$ and $Δ$. A moved leaf has no heavy neighbor. Thus the sum of the bounds for a row and a column is at most

$$
Δ+(2d-1)L ≤ n/2+n/16=9n/16.
$$

The number $q$ of available heavy positions is at least $(2n-2)/3-64d>9n/16$ in the stated range. There are at most $q$ heavy rows. If Hall's condition failed, nonempty sets $X,Y$ of rows and columns would be mutually incompatible with $|X|+|Y|>q$, contradicting those two bounds. This completes the embedding.

## Near-star trees in arbitrary tournaments

**Lemma.** Set $e=n-1-Δ$, where $Δ$ is the tree's maximum degree. In any host of order $2n-2$, minimum semidegree at least $6e$ suffices.

At a vertex of degree $Δ$, cut the tree into branches and split them by the direction of their edge to that vertex. For all branches together, the sum of their orders minus one per branch equals $e$. Consequently the nontrivial branches together contain at most $2e$ vertices. A branch of order $u≥2$ embeds in every tournament on $3u-3≤u+2e$ vertices. Thus a directional forest of total order $x$ can be packed greedily on $x+2e$ vertices, since the current branch's own order plus the final slack is always available. If the forest has at least $2e$ singleton branches, keep them until the end to give the nontrivial branches this slack at total cost exactly $x$. Otherwise $x<4e$, and $6e$ positions suffice for its entire forest. [El Sahili, *Trees in tournaments*](https://www.sciencedirect.com/science/article/pii/S0095895604000371)

A side costing at most $6e$ can be placed at every possible root. If both forests span their own orders, use the same mixed-star degree argument as in Theorem 1 to find a root with both required degrees. If exactly one must span its own order, pick a vertex of maximum degree in its sign, which has at least $n-1$ such neighbors. If neither needs to span, any vertex works. The empty forest has cost zero. The two neighborhoods are disjoint, so their embeddings join at the root.

## Proof of Theorem 3

Write $b$ for the minimum host block size. Every host vertex has each signed degree at least $b-d$. The stated order gives $b-d ≥ 6n/10$, so the near-star lemma handles $e≤n/10$. Theorem 2 handles $Δ≤(n-1)/2$. In the remaining range, $Δ<9n/10$ and a maximum-degree vertex $z$ leaves every other vertex with degree at most $n-Δ≤n/2$. This also covers $Δ=n/2$ when $n$ is even. Use the marks, $K,L$ and forbidden-position bound $D$ from Theorem 2. Here $z$ is marked, and $d+3≤ n/1000$, $D≤n/1024$.

Shift $t=max(0,h-a+d)$ heavy leaves, so the remaining heavy class has at most $a-d$ members. When $t>0$, the leaf bound gives $ℓ≥2h-n+1≥t$ because $h>a-d$ and $2a-n+1≥2d$. There is a selection in which each parent receives at most $R=⌊31n/100⌋$ moved leaves. For $t≤R$ this is immediate. Otherwise $h=a-d+t≥39n/40$ by the bound on $d$ and the lower bound for $a$. Thus $ℓ≥19n/20$. A largest parental group has fewer than $9n/10$ leaves, leaving at least $n/20$ outside it. Moreover $t-R≤n/40$ since $h≤n-1$ and $a≥(2n-2)/3$. If the largest group exceeds $R$, retain $R$ from it; each other group's capped count sums to at least the minimum of $R$ and its collective uncapped count. This supplies the required extra $t-R$. If the largest group has at most $R$, all groups are available.

Place $z$ first, along with its moved leaves if it is light. The entire block is available, so $2R$ positions suffice for its star. Permanently remove all at most $d$ wrong neighbors of its image. None shares its block, so no position already used is removed. In an active shift, every light block's final spare count after the deletions is at least $a+b_i-n-2d≥n/3-2-2d$. This exceeds $R+D$, so the marked and unmarked light packages fit exactly as in Theorem 2. If no shift is active, the light slack is at least $n/6-4/3-d>D$ instead. The heavy block has more than $K+D+d$ positions for the marked-center stage. Keep the wrong-neighbor sets of the other marked images pairwise disjoint.

The number of remaining heavy rows fits the available heavy positions because of the $d$ positions budgeted in the shift. The count of those positions is at least $(2n-2)/3-K-d>9n/16$. In the final Hall test the exceptional image of $z$ forbids no remaining column. Every other vertex has degree at most $n/2$, and each column has at most one marked wrong neighbor. The bound on the sum of row and column incompatibilities is therefore $n/2+(2d-1)L≤9n/16$. The Hall argument of Theorem 2 finishes the embedding.

The perturbation theorems are written mathematical proofs. Their cyclic coloring and leaf-count ingredients have separate Lean proofs.
