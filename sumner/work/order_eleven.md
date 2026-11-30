# Sumner's order-eleven induction step

Assume Sumner's statement through order ten. Consider an oriented tree on eleven vertices and a tournament on twenty. The previously checked reductions dispose of trees with at most four leaves, at most four internal vertices, or an arborescence orientation. The Hall bound handles the host when all outdegrees lie in $[7,12]$. A host of minimum semidegree at most three is also covered. By reversing both digraphs if necessary, take a vertex $l$ of outdegree between four and six. Every vertex has outdegree between four and fifteen.

If all outdegrees are at most ten, their total deficit from ten is $200-190=10$. Every score outside $\{9,10\}$ contributes at least two units, and $l$ contributes at least four. Thus there are at most four exceptional vertices. The few-exceptions theorem applies since the remaining tree has at least five leaves. Otherwise choose a vertex $h$ of outdegree at least eleven. The theorem for a tree vertex of degree at least half of $n-1$ permits us to assume maximum degree four.

Remove a tree vertex $v$. To map $v$ to a specified host vertex, put every outward branch inside its outneighbors and every inward branch inside its inneighbors. In each neighborhood pack branches in nonincreasing order of size. If the current branch has order $b$ and earlier branches used $p$ positions, the required capacity is $p+\max(b,2b-2)$, by the smaller-order hypothesis. No branch root needs to be fixed.

Take a centroid, so its branch sizes are at most five. For a given sign, the maximum packing demand by total branch size is as follows.

| Total | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Demand | 0 | 1 | 2 | 4 | 6 | 8 | 8 | 8 | 10 | 11 | 13 |

For total $s$, the first branch needs at most $\max(1,2\min(s,5)-2)$ when $s>0$. A later branch of size $b$ has $b\le\lfloor s/2\rfloor$, and its demand is at most $s+\max(b-2,0)$. At total ten the only partition needing more than eleven positions is $(5,5)$. A later branch of size four could need twelve only if it were last, but the six preceding vertices cannot be partitioned into branches of orders four or five.

Write $x$ for the total size of the outward branches at the centroid.

- If $x\le3$, place the centroid at $l$, whose outdegree is at least four and whose indegree is at least thirteen. If $7\le x\le9$, use $h$, whose outdegree is at least eleven and whose indegree is at least four.
- If $x=10$, use $h$ unless the two branch sizes are five and five. In that case move the root across either outgoing edge. The returning branch has size six and points inward. With at most four other vertices, the inward demand is at most twelve. If the outward demand exceeds four, it consists of a single outward branch of size four. Move across that edge. The returning branch now has size seven and points inward, with at most three other vertices. The two demands fit at $l$.
- Suppose $4\le x\le6$. Both centroid demands are at most eight, so $h$ works if its outdegree is eleven and its indegree eight. Hence assume $h$ has outdegree at least twelve. Moving into any branch of size four yields a returning branch of size seven. Its side needs at most twelve positions, and the other side at most four. Use $h$ or $l$ according to the returning arc. Moving into a size-five branch gives a returning branch of size six with at most four other vertices. If the new root sees another size-four branch, move into it as just described. Otherwise its smaller side needs at most four, and the side containing six needs at most twelve.
- It remains that every centroid branch has size at most three. For $x=4$ the outward demand is at most four, and for $x=6$ the inward demand is at most four. Use $l$ or $h$ respectively. For $x=5$, both demands are five. They fit unless $l$ has outdegree four and $h$ has outdegree fifteen. Some branch then has size three, since four branches of size at most two cannot account for ten vertices. Move into that branch. The returning branch of size eight needs fourteen positions, and at most two vertices remain. Both available host extremes have fifteen neighbors in the needed large direction and four in the other.

This covers every tree and host at order eleven by smaller-order induction and arithmetic on branch sizes.
