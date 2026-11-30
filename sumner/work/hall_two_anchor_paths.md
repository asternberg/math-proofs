# Pinning two signed parents along a core path

Let $G$ be a tournament on $2n-2$ vertices with minimum semidegree at least $n-1-a$. Call a vertex positive if its outdegree is at least $n-1$ and negative if its indegree is at least $n-1$. Every vertex has exactly one sign. Write $H$ and $L$ for the positive and negative sets. Both have at least $(n-1)/a$ vertices when $a\ge1$. For instance, vertices of $H$ have outdegree at most $n+a-2$ and vertices outside $H$ have outdegree at most $n-2$. Summing outdegrees gives $n-1\le a|H|$. Reverse the tournament for the other sign.

## Path with two prescribed endpoint signs

Assume $n\ge3a+2$. A path with any orientation and either sign prescribed at each of its distinct endpoints embeds in $G$ with both endpoint signs satisfied if its length is one or two, or if its length $\ell\ge3$ satisfies $n+4\ge5a+3\ell$.

For length one, either sign class contains an arc. For cross-sign arcs, $H\to L$ occurs because otherwise every vertex of $H$ has all its outneighbors in $H$, forcing $|H|\ge n$, and then every vertex of $L$ would have outdegree at least $n$. If all the cross arcs instead went $H\to L$, the smaller class would have one of its directional degrees entirely internal. Its average in that direction is at most $(n-2)/2$, below $n-1-a$. Thus a cross arc $L\to H$ also occurs.

For length two with equal endpoint signs, use the tournament induced by that sign class, whose order is at least four. It contains a directed path of length two. The average outdegree gives a vertex of outdegree at least two, and the average indegree gives a possibly different vertex of indegree at least two. For opposite endpoint signs, handle the four forms as follows.

- For a path from $H$ to $L$, take a cross arc $y\to x$ with $x\in H$ and $y\in L$. The outneighbors of $x$ and the inneighbors of $y$ each have size at least $n-1$ and lie outside $\{x,y\}$, so they intersect.
- If there is no directed path of length two from $L$ to $H$, the cross arcs $L\to H$ form a matching. Indeed, if two share a tail or head, the edge joining the other ends completes such a path. In the smaller sign class, every vertex would then have at most one cross edge in the corresponding direction. Its average degree in that direction would be at most $(n-2)/2+1=n/2$, below $n-1-a$.
- If there is no middle vertex receiving arcs from both classes, every cross arc must enter a source of its own class. This follows because its head could otherwise receive an arc from inside its class as well. Take a nonsource in each class, which exists as both classes have at least two vertices. The edge between them cannot enter either one. Reversing the arcs proves the case where the middle vertex must send arcs to both classes.

For length at least three, fix any distinct endpoints $x,y$ of the indicated signs. Greedily embed the first $\ell-3$ arcs starting at $x$, avoiding $y$, which is possible since $n+4\ge5a+3\ell$ implies $n-1-a\ge\ell-2$. Let $u$ be the current endpoint and put $f=\ell-3$. The two internal vertices of the final three-arc segment must lie in respective signed neighborhoods $A$ of $u$ and $B$ of $y$. Excluding $u,y$ and the preceding $f$ embedded vertices, each set has size at least $t=n+1-a-\ell$. If $A\cap B$ has two vertices, their arc realizes the required middle arc by assigning them in the appropriate order. Otherwise assume that no middle arc is available, exchanging $A,B$ if necessary so that the required direction is $A\to B$. Then $B\setminus A$ dominates all of $A$. A vertex of $B\setminus A$ has outdegree at least
\[
 |A|+\frac{|B\setminus A|-1}{2}\ge \frac{3t-2}{2}> n+a-2,
\]
where the strict inequality is $n+4\ge5a+3\ell$ and $B\setminus A$ is nonempty under the same hypothesis. This contradicts the maximum allowed outdegree.

## Consequence for the master Hall criterion

Let $D$ be an oriented tree on $n$ vertices with $k$ leaves and $m=n-k\ge2$ nonleaves, and assume $1\le a\le k$. If two distinct nonleaf vertices satisfy the path conditions above for their distance $\ell$, embed their connecting core path with their signed pins. Extend greedily to the rest of the core. Every new vertex can be chosen adjacent in the required direction to one already embedded vertex, since the embedded part is connected and the tournament has minimum semidegree at least $m-1$.

Any Hall witness for this embedding must omit both pinned signed categories. Each pinned host vertex has at least $n-1-(m-1)=k$ unused neighbors in the indicated direction. All other witness bounds from the master criterion apply to this fixed core embedding. In particular, a witness of deficit $d$ has $d<a$ and uses at most $2(a-d)-1$ signed parents of each sign. Thus a pair carrying at least $a$ leaves between its selected signs suffices on its own.

## A second unconditional bound for large deficits

Every such tree embeds whenever
\[
 k>\left\lfloor\frac{a^2}{2}\right\rfloor+11(a-1).
\]

If any signed category has weight at least $a$, the one-anchor Hall criterion already closes the case. Otherwise all category weights are at most $a-1$, and the displayed bound implies that at least twelve categories have positive weight. Put $\mu$ equal to the twelfth-largest category weight. Among the twelve largest categories, at least six distinct core vertices occur, as each vertex belongs to at most two signed categories. Order these six vertices by their first visits in a closed walk of the core that traverses each undirected edge twice. The six cyclic gaps have total length $2(m-1)$, so some two of these vertices have distance at most $(m-1)/3$. Each chosen vertex has an indicated category of weight at least $\mu$.

The case $a=1$ was already covered by the one-anchor argument. For $a\ge2$ the leaf bound gives $n\ge3a+2$ and $k+5\ge5a$. Hence a pair at distance $\ell\le(m-1)/3$ can be pinned, since $5a+3\ell\le 5a+n-k-1\le n+4$.

A Hall witness must have $d\ge2\mu$ and $d<a$. At most eleven categories weigh more than $\mu$. Using the bound $2(a-d)-1$ on the number of categories per sign gives
\[
\begin{aligned}
k &\le d + 2\bigl(2(a-d)-1\bigr)\mu + 11(a-1) \\
  &\le 4\mu(a-2\mu)+11(a-1) \\
  &\le \left\lfloor\frac{a^2}{2}\right\rfloor+11(a-1).
\end{aligned}
\]
The middle step uses $d\ge2\mu$ and $4\mu-1>0$. For the last one, $a^2-8\mu(a-2\mu)=(a-4\mu)^2\ge0$. This contradicts the leaf bound. The quadratic coefficient improves on the one-anchor weighted bound for sufficiently large $a$.
