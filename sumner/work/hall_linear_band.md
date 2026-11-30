# Sumner’s bound for a linear semidegree band

Let $D$ be an oriented tree on $n$ vertices, with $k$ leaves and $m=n-k\ge2$ nonleaves. Let $G$ be a tournament on $2n-2$ vertices. If $a\ge1$, $k\ge96a$, and $\delta^0(G)\ge n-1-a$, then $G$ contains $D$. The only external embedding result used is that every oriented tree on $s$ vertices embeds in every tournament on $3s$ vertices, which follows from the general bound of Dross and Havet. [On the unavoidability of oriented trees](https://arxiv.org/abs/1812.05167)

## Scores and the deletion threshold

For each sign $\sigma\in\{+,-\}$, write $H_\sigma$ for the vertices with $d^\sigma_G(v)\ge n-1$. These classes partition $V(G)$ since $d_G^+(v)+d_G^-(v)=2n-3$. Let $h=\min(|H_+|,|H_-|)$. Both high-degree classes are nonempty by the average score. For the sign $\tau$ of a class of size $h$, the upper semidegree bound gives
\[
\begin{aligned}
\sum_{v\notin H_\tau}(n-2-d^\tau_G(v))
&= (2n-2)(n-2)-\binom{2n-2}{2}
  +\sum_{v\in H_\tau}(d^\tau_G(v)-(n-2)) \\
&\le ah-(n-1).
\end{aligned}
\]
In particular, $h\ge(n-1)/a$.

Put $j=\min\{a,\lceil8ah/k\rceil\}$, so $1\le j\le a$. When $j=a$ put $B=\varnothing$. When $j<a$, put
\[
B=\{v: \min(d_G^+(v),d_G^-(v))\le n-2-j\}.
\]
Among vertices outside $H_\tau$, a vertex of $B$ must have direction-$\tau$ degree at most $n-2-j$, so it contributes at least $j$ to the displayed sum. Consequently, with $b=|B|$,
\[
 b\le h+\frac{ah-(n-1)}{j}\le h+\frac{k}{8}<\frac{k}{4}.
\]
Here $j<a$ implies $8ah/k<a$ and hence $h<k/8$. For either definition of $B$, every vertex has at least $n-1-a-b\ge m-1$ neighbors of each direction outside $B$.

## Selecting and pinning the core vertices

Let $\sigma$ be a direction containing at least half the leaves of $D$, where the sign of a leaf records the direction from its parent. At a nonleaf vertex, give weight equal to its number of leaves of sign $\sigma$.

Take a closed walk of the undirected core that traverses each edge twice. There are $2(m-1)$ positions before returning to the initial vertex, and the walk visits every core vertex. Assign each nonzero weight to the first position of its vertex. Partition the positions into at most $32$ intervals of length at most $q=\lceil(m-1)/16\rceil$. Some interval carries at least $k/64\ge a$ weight. Select positive-weight vertices in it until their total weight is at least $j$. Their number $r$ is at most $j$, since each has positive integer weight. The smallest subtree $K$ of the core containing them has at most $q$ vertices because the interval is a walk of at most $q-1$ edges through them.

We first embed certain components of $K$ into $H_\sigma$. If $r=1$, embed its one vertex there. Otherwise, mark the $r$ selected vertices and all vertices of degree at least three in $K$. Every leaf of $K$ is selected, so there are at most $r-2$ vertices of degree at least three. Suppress the unmarked degree-two vertices. The resulting tree has at most $2r-2$ vertices and $2r-3$ edges, and each edge stands for a path in $K$. For each such path of length at least three, leave its internal vertices for later. The forest induced by the other vertices of $K$ has at most $(2r-2)+(2r-3)=4r-5$ vertices, since each path of length two contributes just one internal vertex. All selected vertices lie in this forest.

Embed its oriented components independently in disjoint parts of $H_\sigma$, using at most $3(4r-5)\le12j-15$ vertices for the parts. This is possible because
\[
12j-15\le 96ah/k-3\le h.
\]
Each image specified at this stage has sign-$\sigma$ degree at least $n-1$, even if its image belongs to $B$.

## Connecting the paths while avoiding $B$

For any of the omitted paths, its two endpoints already have images. Keep them fixed, and greedily map all but the last three arcs, with internal vertices outside $B$ and avoiding previously used images and the fixed last endpoint. This is possible since each vertex has at least $m-1$ neighbors in each direction outside $B$ and all vertices being embedded belong to $K$. At this point there are two internal vertices still to map. If we exclude the two endpoints of the remaining three-arc segment, there are at most $f=|K|-4$ previously used images.

Let $A$ and $C$ be the possible images for the two remaining internal vertices, satisfying the incident arcs to the fixed segment endpoints and avoiding the used images and $B$. Both have size at least $t=n-2-a-b-f\ge n+2-a-b-|K|$. If they share two vertices, their arc realizes the required middle direction after placing them in the appropriate order. Otherwise, exchange the names of the sets if necessary so that the middle arc is required from $A$ to $C$. If it is unavailable, $C\setminus A$ dominates all of $A$. Some vertex of $C\setminus A$ would have outdegree at least
\[
 |A|+\frac{|C\setminus A|-1}{2}\ge\frac{3t-2}{2}>n+a-2,
\]
contradicting the maximum outdegree. The strict inequality follows from $n+8>5a+3b+3|K|$. In fact, since $k\le n$, $a\le k/96$, $b\le k/4$, and $|K|\le(m+14)/16$, the right-hand side is at most $95n/96+42/16$. The same bounds give $t\ge2$, so $C\setminus A$ is nonempty when the intersection has size at most one.

Complete the omitted paths one at a time this way. The resulting embedding of $K$ extends greedily to the entire core, placing all additional vertices outside $B$. At each step, the connected embedded subtree of the core gives a new vertex with a single previously embedded neighbor, and at most $m-2$ of that neighbor’s eligible images can already be used.

## Attaching the leaves

For each sign-$\sigma$ leaf at one of the selected vertices, the parent image has at least $n-1-(m-1)=k$ free neighbors in the right direction. Any nonempty Hall obstruction $S$ therefore omits all the selected leaves, giving its deficit $d=k-|S|\ge j$. On the other hand, every leaf has at least $k-a$ possible free images, so a Hall obstruction has $d<a$. This immediately covers $j=a$.

If $j<a$, every parent mapped outside $B$ has at least $n-1-j$ neighbors in each direction. After deleting used images, its leaves have at least $k-j\ge|S|$ possibilities and cannot occur in $S$. The only images within $B$ belong to the first stage, where every image was taken in $H_\sigma$. Their leaves of sign $\sigma$ also have at least $k$ options. Hence $S$ consists of leaves of the opposite sign and has size at most $k/2$. But $|S|=k-d>k-a\ge k/2$. Hall’s theorem now attaches all leaves.

## Uniform consequence

When $288a\le n+3$, either $k\ge96a$ and this proof applies, or $3k\le n+3$ and the formalized `embeds_dross_havet_3k_le_n_add_3` applies. The latter uses the sharpened bound obtained from a choice of source minimizing the Dross–Havet root parameter. Stars are a separate settled case. Thus the approach covers a minimum semidegree deficit linear in $n$, with an explicit coefficient. It leaves tournaments with larger deficits unresolved.

## Alternative using one connected seed

A simpler argument works if $m\le2k$ and $k\ge96a$, with a core of one or more vertices. Keep the two high-score classes and $h$ as above, but use the threshold $j=\min\{a,\lceil65ah/(32k)\rceil\}$. When $j<a$, we have $h<32k/65$ and $ah/j\le32k/65$, so the same degree count gives $b\le h+ah/j<64k/65$. Since $a\le k/96$, the greedy extension still has at least $m-1$ neighbors in each direction outside $B$. When $j=a$, again use $B=\varnothing$.

Set $q=\lfloor h/3\rfloor$ and $L=\lceil(2m-1)/q\rceil$. Partition the entire support of the closed walk into $L$ intervals of at most $q$ positions, assigning each majority-sign weight to one occurrence of its parent. Since $ah\ge n-1\ge k$, we have $32kj\le97ah$ and $h\ge96$, which implies $16q\ge5h$. The bound $(L-1)q\le2m-2$ then gives $5Lh\le32m+5h\le79k$. Therefore $160kLj\le97a(5Lh)\le7663ak$, which gives $Lj\le k/2$ since $k\ge96a$. The majority-sign total is at least $k/2$, so some interval contains at least $j$ leaf weight.

Take $K$ to be the connected set of distinct vertices in that interval. Its whole induced tree fits in the majority direction’s high-score class, since $3|K|\le3q\le h$. Greedy extension outside $B$ and the same Hall argument finish the embedding. This avoids decomposing $K$ or connecting separately embedded parts. The same uniform band follows when $288a\le n+3$, using the sharpened few-leaf theorem when $3k\le n+3$. Every tree with more than two vertices has a nonleaf by the tree degree-sum identity, so this argument also includes stars.
