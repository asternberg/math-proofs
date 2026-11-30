# Master Core-Edge + Hall-Deficit Theorem for Sumner's Conjecture

## Setup
Let $D$ be an oriented tree on $n$ vertices with leaf set $L$ ($|L| = k$) and core $C = W \setminus L$ ($|C| = m = n - k \ge 2$). Since $T$ is a tree with $m \ge 2$, $D_C = D[C]$ is an oriented tree on $m$ vertices, each leaf $\ell \in L$ has a unique parent $\mathrm{par}(\ell) \in C$, and we partition $L = L^+ \sqcup L^-$ into out-leaves ($\mathrm{par}(\ell) \to \ell$) and in-leaves ($\ell \to \mathrm{par}(\ell)$). For $p \in C$, let $k^+(p), k^-(p)$ be the numbers of out-leaves and in-leaves of $p$.

Let $G$ be a tournament on $2n - 2$ vertices with minimum semidegree
$$\delta^0(G) = \min_{v \in V} \min(d^+_G(v), d^-_G(v)) \ge n - 1 - a$$
for an integer $a$ with $1 \le a \le k$.

## Step 1: Rooted Core Embedding with Optimal Anchor
Since $G$ is a tournament on $2n - 2$ vertices:
- There exists $v^+ \in V$ with $d^+_G(v^+) \ge n - 1$.
- There exists $v^- \in V$ with $d^-_G(v^-) \ge n - 1$.

Pick any anchor $(r_0, \sigma_0) \in C \times \{+, -\}$. Since $m = n - k \le n - a \le \delta^0(G) + 1$, by `embeds_rooted_of_minDeg_ge`, there exists an injective digraph homomorphism $f : D_C \hookrightarrow G$ with $f(r_0) = v^{\sigma_0}$.

Let $\mathrm{used} = f(C)$ ($|\mathrm{used}| = m = n - k$) and $F = V \setminus \mathrm{used}$ ($|F| = n + k - 2$).
For each leaf $\ell \in L$ with $p = \mathrm{par}(\ell)$, let $\mathrm{choices}(\ell) \subseteq F$ be $N^+_G(f(p)) \cap F$ if $\ell \in L^+$ and $N^-_G(f(p)) \cap F$ if $\ell \in L^-$.

## Step 2: Structural Constraints on Any Hall Obstruction $S \subseteq L$
Suppose $D$ does NOT extend from $f$ to $G$; by Hall's Marriage Theorem, there is a nonempty $S \subseteq L$ of size $s = |S| = k - d$ such that $|U_S| \le s - 1$, where $U_S = \bigcup_{\ell \in S} \mathrm{choices}(\ell)$.

1. **Pinned Anchor Exclusion**: Every $\sigma_0$-leaf $\ell$ of $r_0$ has $|\mathrm{choices}(\ell)| \ge (n - 1) - (m - 1) = k \ge s$, so $\ell \notin S$.
2. **Disjointness of Out-Parents and In-Parents**: Let
   $$A^+ = \{ \mathrm{par}(\ell) : \ell \in S \cap L^+ \} \subseteq C, \qquad A^- = \{ \mathrm{par}(\ell) : \ell \in S \cap L^- \} \subseteq C.$$
   If $p \in A^+ \cap A^-$, then $F = (N^+_G(f(p)) \cap F) \sqcup (N^-_G(f(p)) \cap F) \subseteq U_S$, so $|U_S| = n + k - 2 \ge k \ge s$, contradiction!
   Hence **$A^+ \cap A^- = \emptyset$**, and for every $p \ne r_0$, $S$ omits at least $\min(k^+(p), k^-(p))$ leaves of $p$.
   Thus $d = k - |S| \ge d_0(r_0, \sigma_0) := k^{\sigma_0}(r_0) + \sum_{p \in C \setminus \{r_0\}} \min(k^+(p), k^-(p))$.
3. **Deficit Ceiling ($d \le a - 1$)**: Every $\ell \in S$ has $|\mathrm{choices}(\ell)| \ge (n - 1 - a) - (m - 1) = k - a$. Since $|U_S| \le k - d - 1$, we must have $k - a \le k - d - 1$, i.e. **$d \le a - 1$**!

## Step 3: The Master Core-Edge + Tournament Score Inequality
Let $r' = a - d - 1 \ge 0$. For every $p \in A^+$, some $\ell \in S \cap L^+$ has $\mathrm{par}(\ell) = p$, so $|N^+_G(f(p)) \cap F| \le |U_S| \le k - d - 1$.
Since $d^+_G(f(p)) \ge n - 1 - a$, $f(p)$ has at least $(n - 1 - a) - (k - d - 1) = (m - 1) - r'$ out-neighbors in $\mathrm{used} \setminus \{f(p)\}$, and therefore **at most $r'$ in-neighbors in $\mathrm{used}$**:
$$|N^-_G(f(p)) \cap \mathrm{used}| \le r' = a - d - 1 \qquad (\forall p \in A^+).$$

Split $\mathrm{used} = f(A^+) \sqcup f(C \setminus A^+)$:
1. Inside the tournament $G[f(A^+)]$ on $t = |A^+|$ vertices, $\sum_{p \in A^+} |N^-_G(f(p)) \cap f(A^+)| = \binom{t}{2}$.
2. Since $f$ is an injective homomorphism of $D_C$, every core arc $q \to p$ with $q \in C \setminus A^+$ and $p \in A^+$ yields a distinct $f(q) \in N^-_G(f(p)) \cap f(C \setminus A^+)$.
   (In fact, for EVERY individual $p \in A^+$, $\deg^-_{D_C}(p) \le |N^-_G(f(p)) \cap \mathrm{used}| \le r'$!)

Summing over $p \in A^+$ (and dually over $q \in A^-$) yields the **Tree-Only Master Obstruction Conditions**:
1. $\binom{|A^+|}{2} + e_{D_C}(C \setminus A^+, A^+) \le |A^+| \cdot (a - d - 1)$, and $\forall p \in A^+,\, \deg^-_{D_C}(p) \le a - d - 1$.
2. $\binom{|A^-|}{2} + e_{D_C}(A^-, C \setminus A^-) \le |A^-| \cdot (a - d - 1)$, and $\forall q \in A^-,\, \deg^+_{D_C}(q) \le a - d - 1$.
3. $A^+ \cap A^- = \emptyset$, $(r_0 \notin A^+ \text{ if } \sigma_0 = +)$, $(r_0 \notin A^- \text{ if } \sigma_0 = -)$, and
   $$\sum_{p \in A^+} k^+(p) + \sum_{q \in A^-} k^-(q) \ge |S| = k - d.$$

**Theorem (Master Hall-Deficit Criterion)**: If there exists an anchor $(r_0, \sigma_0) \in C \times \{+, -\}$ such that for every integer $d \in [d_0(r_0, \sigma_0), a - 1]$, NO disjoint pair $(A^+, A^-)$ of subsets of $C$ satisfies (1), (2), and (3), then $D$ embeds in EVERY tournament $G$ on $2n - 2$ vertices with $\delta^0(G) \ge n - 1 - a$!
