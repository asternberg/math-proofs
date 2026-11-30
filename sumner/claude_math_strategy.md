# Sumner's conjecture: arc-split, Hall pinning, and the remaining gap

**Bottom line.** The band where all scores lie in [n−3, n] closes completely for n = 10, 11, 12 (Corollary B2). The cases n = 10, 11, 12 do not close from (a) + (b) + Landau alone: what remains needs a vertex of out-degree ≥ n+1 or ≤ n−4 and a tree of a specific leaf-multiplicity type (§4).

Everything here is hand-derived and not machine-checked. I did not see your Lean files, so "Heart" and items 1–7 are used only as you stated them.

## 0. Conventions

- G is a tournament on N = 2n−2 vertices; d⁺(v) + d⁻(v) = 2n−3.
- D is an oriented tree on n ≥ 3 vertices with k leaves; its core C = D − leaves has n−k vertices.
- **IH(n):** for every 1 ≤ m < n, every tournament on ≥ max(2m−2, 1) vertices contains every oriented tree on m vertices.
- For a forest F with component sizes c₁ ≤ … ≤ c_r and total S, define φ(F) = S + max(c_r, 2) − 2, and φ(∅) = 0. Note φ(F) ≤ 2S.
- α(G) is the least α with all scores in [n−1−α, n−2+α]. Equivalently, both semidegrees are ≥ n−1−α everywhere.

## 1. Two basic tools

**Lemma 1 (forest packing).** Assume IH(n). Let F be a forest whose components all have < n vertices, and H a tournament with |H| ≥ φ(F). Then F embeds in H.

*Proof.* Embed components in the order c₁ ≤ … ≤ c_r. Before step i, the number of free vertices is at least S + max(c_r,2) − 2 − Σ_{j<i} c_j = Σ_{j≥i} c_j + max(c_r,2) − 2. If c_i ≥ 2 this is ≥ c_i + c_r − 2 ≥ 2c_i − 2. If c_i = 1 it is ≥ 1. Apply IH to any free subset of that size. ∎

**Lemma 2 (Landau gap).** Let G be strong on 2n−2 vertices, and lo ≤ hi integers with lo ≤ n−1, hi ≥ n−2 and hi − lo ≥ n−3. Then some vertex has score in [lo, hi]. (Without strongness the same holds with hi − lo ≥ n−2.)

*Proof.* Suppose not. Let L = {d⁺ < lo}, H = {d⁺ > hi}, with sizes l, h and l + h = 2n−2.

1. If L = ∅, then every in-degree is ≤ 2n−4−hi. Some vertex has in-degree ≥ (N−1)/2, so 2n−3 ≤ 2(2n−4−hi), giving hi ≤ n−3, a contradiction. Symmetrically H ≠ ∅, using lo ≤ n−1.
2. Strongness gives an arc from L to H. So l(lo−1) ≥ Σ_L d⁺ ≥ C(l,2) + 1, hence l ≤ 2lo − 2.
3. In-degrees in H give h(2n−4−hi) ≥ C(h,2) + 1, hence h ≤ 4n−8−2hi.
4. Adding: 2n−2 ≤ 2lo + 4n − 10 − 2hi, so hi − lo ≤ n−4, a contradiction. ∎

## 2. Part (a): the arc-split theorem

### 2.1 Setup

The four sets in your question (N⁻(x), N⁺(y), M_xy, M_yx) overlap, so they are not a partition. The correct partition of V∖{x,y} for an arc x→y is into four cells:

| Cell | Definition | Size |
|---|---|---|
| A | N⁺(x) ∩ N⁺(y) | a |
| B | N⁻(x) ∩ N⁻(y) | b |
| M | N⁺(x) ∩ N⁻(y) (your M_xy) | m |
| M′ | N⁻(x) ∩ N⁺(y) (your M_yx) | c |

Here c is the number of 3-cycles through the arc xy. Write s = d⁺(x), t = d⁺(y). Then:

- a = t − c
- m = s − 1 − t + c
- b = 2n − 3 − s − c

For an arc u→w of D, removing u and w leaves four forests:

| Forest | Components | Allowed region | Region size |
|---|---|---|---|
| F₁ | out-components of u (other than T_w) | A ∪ M = N⁺(x)∖{y} | s − 1 |
| F₂ | in-components of u | B ∪ M′ = N⁻(x) | 2n − 3 − s |
| F₃ | out-components of w | A ∪ M′ = N⁺(y) | t |
| F₄ | in-components of w (other than T_u) | B ∪ M = N⁻(y)∖{x} | 2n − 4 − t |

Let S_i = |F_i| and φ_i = φ(F_i). Then ΣS_i = n − 2.

### 2.2 Theorem A (static arc split)

**Theorem A.** Assume IH(n). If there are pairwise disjoint sets R_i ⊆ Reg_i with |R_i| ≥ φ_i for i = 1..4, then D embeds in G with u ↦ x and w ↦ y.

*Proof.* Embed F_i in G[R_i] by Lemma 1. Each component lies wholly inside the correct neighbourhood of x or y, so its attaching arc is realised wherever its root lands. The arc u→w maps to x→y. The images are disjoint and total 2 + ΣS_i = n vertices. ∎

**Lemma A2 (numeric form).** Disjoint R_i as in Theorem A exist if and only if all of the following hold:

- (S) φ₁ + 1 ≤ s ≤ 2n − 3 − φ₂, and φ₃ ≤ t ≤ 2n − 4 − φ₄.
- (P) max(φ₁ + φ₃ + 1 − s, φ₂ + φ₄ + t − 2n + 4) ≤ c ≤ min(2n − 4 − φ₁ − φ₄, 2n − 3 − s + t − φ₂ − φ₃).

*Proof.* Apply Hall's theorem to the bipartite graph of "slots" (φ_i slots of type i) against V∖{x,y}, where a type-i slot is adjacent to Reg_i. A slot set with type set I has neighbourhood ∪_{i∈I} Reg_i, so Hall's condition reduces to Σ_{i∈I} φ_i ≤ |∪_{i∈I} Reg_i| for each I.

- |I| = 1 gives (S).
- The four adjacent pairs {1,3}, {2,4}, {1,4}, {2,3} have unions missing exactly B, A, M′, M respectively. Substituting the cell sizes gives the four inequalities of (P).
- The opposite pairs {1,2}, {3,4}, all triples and the full set have union V∖{x,y}. These hold automatically, since Σφ_i ≤ 2ΣS_i = 2n − 4.

Necessity is clear. ∎

**Remark A′ (sequential variant, incomparable with Theorem A).** Process the forests in any order, embedding F_i in an arbitrary φ_i-subset of the still-free part of Reg_i. This works if |Reg_i| − Σ{S_j : j earlier, Reg_j ∩ Reg_i ≠ ∅} ≥ φ_i for each i. It reuses the slack φ_j − S_j but pays for adversarial placement.

**Proposition A3 (wider windows than the single split).** The single split at u ↦ x needs d⁺(x) ∈ [φ(F₁ ∪ {T_w}), 2n − 3 − φ₂]. The arc split needs d⁺(x) ∈ [φ₁ + 1, 2n − 3 − φ₂].

- The lower end drops by (n_w − 1) + max(n_w, c₁, 2) − max(c₁, 2) ≥ n_w − 1, where c₁ is the largest component of F₁.
- Symmetrically, the upper end of the window for d⁺(y) rises by at least n_u − 1 compared with the single split at w.
- The price is the window (P) on c.

### 2.3 Averaging: when a good arc must exist

**Lemma A4.** Σ_{x→y} c(x,y) = 3·c₃(G) = 3[C(N,3) − Σ_v C(d⁺(v), 2)].

*Proof.* Every 3-cycle contributes 1 to each of its three arcs. A triple is transitive iff it has a unique source, so transitive triples number Σ_v C(d⁺(v), 2). ∎

With V = Σ_v (d⁺(v) − (N−1)/2)², this gives c₃ = N(N²−1)/24 − V/2. The mean of c over arcs is c̄ = (N+1)/4 − 3V/(N(N−1)).

- Since N is even, each term of V is ≥ 1/4, so c̄ < (2n−1)/4. Hence **some arc has c ≤ ⌊(n−1)/2⌋**.
- If α(G) ≤ α, then V ≤ N(α−½)². Hence **some arc has c ≥ ⌈(2n−1)/4 − 3(α−½)²/(2n−3)⌉ =: c_α**.

**Lemma A5 (local version).** For fixed x with d⁺(x) = s: Σ_{y∈N⁺(x)} c(x,y) = Σ_{y∈N⁺(x)} d⁺(y) − C(s,2).

*Proof.* Each y ∈ N⁺(x) sends its out-arcs only into N⁺(x) or N⁻(x). The arcs inside N⁺(x) total C(s,2). ∎

**Theorem A6 (forced arc).** Let α(G) ≤ α and let u→w be an arc of D. D embeds if either of the following holds:

1. φ₁ + φ₃ ≤ n−2−α, φ₂ + φ₄ ≤ n−2−α, φ₁ + φ₄ ≤ 2n − 4 − ⌊(n−1)/2⌋, and φ₂ + φ₃ ≤ 2n − 2 − 2α − ⌊(n−1)/2⌋.
2. φ₁ + φ₄ ≤ n−2−α, φ₂ + φ₃ ≤ n−1−α, and max(φ₁+φ₃, φ₂+φ₄) ≤ n − 2 − α + c_α.

*Proof.* Throughout, s, t ∈ [n−1−α, n−2+α], and each case implies (S) for every arc.

- Case 1: both lower bounds in (P) are ≤ 0. The upper bounds are ≥ ⌊(n−1)/2⌋, using t − s ≥ 1 − 2α. Take the arc with c ≤ ⌊(n−1)/2⌋.
- Case 2: always c ≤ min(2n−3−s, t). The hypotheses φ₁+φ₄ ≤ s−1 and φ₂+φ₃ ≤ 2n−3−s make both upper bounds of (P) automatic. The lower bounds are ≤ max(φ₁+φ₃, φ₂+φ₄) − (n−2−α) ≤ c_α. Take the arc with c ≥ c_α. ∎

**Limitation.** Averaging gives an arc with c large, or an arc with c small. It does not give an arc with c inside a two-sided window, and there is no intermediate-value principle on arcs. That is why Theorem A6 needs one side of (P) to be vacuous. A two-sided version would need a bound on Σc², which I did not derive.

## 3. Part (b): Hall leaf-matching with signed pinning

### 3.1 Setup

- A **demand** is a pair (q, τ) with q ∈ C, τ ∈ {+, −}, and multiplicity ℓ^τ(q) ≥ 1, the number of τ-leaves at q. Σℓ = k.
- Fix a core embedding ψ. Let W = V∖ψ(C), so |W| = n + k − 2.
- Write w^τ(q) = |N^τ(ψq) ∩ W|.
- A demand (q, τ) is **safe** if d^τ(ψq) ≥ n−1. Then w^τ(q) ≥ n−1 − (n−k−1) = k.
- Every vertex has d⁺ ≥ n−1 or d⁻ ≥ n−1. So a parent with leaves of both signs always has one safe demand.

### 3.2 Theorem B

**Theorem B.** Let α(G) ≤ α and let ψ be any embedding of C. Let π be the total multiplicity of safe demands, and λ′ the largest multiplicity of an unsafe demand. If

- π ≥ α, or
- k ≥ 2λ′(2α − 2π − 1) + π + 1,

then ψ extends to an embedding of D.

*Proof.* By Hall, it suffices to check sets S of demands (closing a leaf set under "same demand" does not change its neighbourhood). Write dem(S) = Σ_S ℓ and j = k − dem(S). Let Z_S be the set of z ∈ W lying in N^{−τ}(ψq) for all (q,τ) ∈ S, so N(S) = W∖Z_S. S is a violator iff |Z_S| ≥ n − 1 + j.

1. If S contains a safe demand, then |N(S)| ≥ k ≥ dem(S). So violators consist of unsafe demands only, and j ≥ π.
2. Let X₊ (X₋) be the parents with an out- (in-) demand in S, and M = max(|X₊|, |X₋|) ≥ 1. Say M = |X₊|. Some v ∈ ψ(X₊) has ≥ ⌈(M−1)/2⌉ in-neighbours inside ψ(X₊), and these are not in W. Since Z_S ⊆ N⁻(v) ∩ W, we get |Z_S| ≤ n − 2 + α − ⌈(M−1)/2⌉. The other case is symmetric.
3. So a violator satisfies j + ⌈(M−1)/2⌉ ≤ α − 1. With j ≥ π ≥ α this is impossible.
4. Otherwise M ≤ 2α − 2π − 1. Also dem(S) ≤ 2Mλ′, so j ≥ k − 2Mλ′. The quantity k − 2λ′M + ⌈(M−1)/2⌉ is non-increasing in M. At M = 2α − 2π − 1 it equals k − 2λ′(2α−2π−1) + α − π − 1, which is ≥ α by hypothesis. Contradiction. ∎

**Lemma R (rooted core embedding, your item 7 applied to C).** If φ(F_C^+(p)) ≤ d⁺(v) and φ(F_C^−(p)) ≤ d⁻(v), then there is a core embedding with p ↦ v. Here F_C^± are the out- and in-components of C − p.

Some v always has d^σ(v) ≥ n−1, and then d^{−σ}(v) ≥ n−1−α. So pinning (p, σ) to a safe vertex is always feasible when 2(n−k−1) − 2 ≤ n−1−α, that is, **n ≤ 2k + 3 − α**.

### 3.3 Corollaries

Let λ = maximum demand multiplicity and μ(D) = Σ_q min(ℓ⁺(q), ℓ⁻(q)).

- **B1 (one heavy pin).** If some demand has ℓ ≥ α and Lemma R applies to it, D embeds.
- **B2 (α = 2).** If all scores lie in [n−3, n], k ≥ 4 and n ≤ 2k+1, D embeds. Pin a demand of maximum multiplicity. If λ ≥ 2, use π ≥ 2. If λ = 1, then π = 1 and the bound is k ≥ 2·1·1 + 2 = 4.
- **B3 (no pin needed).** If μ(D) ≥ α, every core embedding extends.
- **B4 (general one-pin threshold).** Pinning a λ-demand suffices when λ ≥ α or k ≥ K(α, λ) = 2λ(2α − 2λ − 1) + λ + 1.

| α | K(α, λ) for λ = 1, …, α−1 | Worst case |
|---|---|---|
| 2 | 4 | 4 |
| 3 | 8, 7 | 8 |
| 4 | 12, 15, 10 | 15 |
| 5 | 16, 23, 22, 13 | 23 |

The worst case grows like α².

- **B5 (two pins).** Theorem B already handles any pin set through π. Two ways to realise a second pin:
  - *Same parent, both signs.* If max(s⁺_C(p), s⁻_C(p)) ≥ α (core sizes on each side of p), both demands at p can be made to have w ≥ k. Choose v with d⁺(v) in [n−1−s⁻, n−2+s⁺] and split the core at p.
  - *Adjacent parents p→q with pins (p, −), (q, +).* Map p→q to x→y by Theorem A applied to C, with F₁, F₄ ⊆ M, F₂ ⊆ B, F₃ ⊆ A. This needs m ≥ φ(F₁ ∪ F₄), b ≥ φ₂, a ≥ φ₃, d⁻(x) ≥ k + S₂ and d⁺(y) ≥ k + S₃.

**On sharpness.** The inequality j + ⌈(M−1)/2⌉ ≤ α − 1 is exactly what arc counting on the obstructing parent set gives. I did not construct tournaments showing that K(α, λ) is extremal.

## 4. Part (c): crossover and what remains

**Single-split window.** The split at tree vertex t and tournament vertex v works iff d⁺(v) ∈ I(t) = [φ⁺(t), 2n − 3 − φ⁻(t)], where φ^±(t) = φ of the out-/in-components of D − t. This interval has hi − lo = n − 2 − e⁺ − e⁻, with e^± = max(c^±_max − 2, 0).

**Corollary C1.** If D has a vertex t whose components all have ≤ 2 vertices, except possibly one of size 3, then D embeds in every strong G. This follows from Lemma 2, since hi − lo ≥ n − 3 (the side conditions lo ≤ n−1, hi ≥ n−2 follow from φ⁺ + φ⁻ ≤ n).

**Coverage theorem.** A pair (D, G) is covered if any of these holds:

1. α(G) = 2 (Corollary B2).
2. Theorem B applies with α = α(G).
3. Some score of G lies in ∪_t I(t).
4. Some arc satisfies (S) and (P) of Lemma A2.

**Worst case over trees.** (b) alone is universal iff k ≥ max_λ K(α, λ) ≈ α², so only for α(G) ≲ √k. The single and arc splits are never universal, because they need D to have a balanced vertex or arc. The two methods overlap only at α = 2. For 3 ≤ α(G), below the range where your cut and reservoir arguments apply, coverage depends on the tree.

**n = 10, 11, 12.** Your items 3 and 4 leave these (n, k):

| n | k remaining | Core size |
|---|---|---|
| 10 | 5 | 5 |
| 11 | 5, 6 | 6, 5 |
| 12 | 6, 7 | 6, 5 |

- **α(G) = 2: closed.** Corollary B2 applies, since n ≤ 2k+1 in all five cases. Any counterexample has a vertex with d⁺ ≥ n+1 or d⁺ ≤ n−4.
- **α(G) = 3: partly closed.** Theorem B needs π ≥ 3, or π = 2 with (λ′ = 1 or k ≥ 7). One caveat: for (n, k) = (11, 5), Lemma R can fail when the pinned parent is a core leaf whose single core component of size 5 sits on the unsafe side (it needs 8 > 7 vertices).
- **α(G) ≥ 4:** only λ ≥ α or μ ≥ α is covered by (b), together with whatever the splits give.

For n = 10 and α(G) = 3, by multiset of demand multiplicities:

| Type | Status |
|---|---|
| (5), (4,1), (3,2), (3,1,1) | Covered: pin the demand with ℓ ≥ 3 |
| (2,1,1,1) | Covered: pin the 2, then π = 2 and λ′ = 1 |
| (2,2,1) | Open, unless a second demand is safe (B5) or a split applies |
| (1,1,1,1,1) | Open, unless μ(D) ≥ 2, two pins, or a split applies |

**What is still open.** The residual set is 2-strong G with α(G) ≥ 3 and D with λ, μ < α(G), where no score falls in ∪_t I(t) and no arc satisfies (S) and (P). The hardest-looking configurations are bimodal score sequences (for example two near-regular halves, scores near n/2 and 3n/2) against core-path caterpillars of type (1,1,1,1,1). There every I(t) is short and Lemma 2 gives nothing. I did not exhibit a concrete pair for which all four coverage conditions provably fail, so the gap is in the method, not shown in the conjecture.

## 5. Suggested Lean order

1. Lemma 1.
2. Theorem A, stated with the sets R_i as hypotheses.
3. Lemma A2, via Mathlib's Hall theorem on slots.
4. Lemma A4.
5. Theorem B, via Hall on leaves; the only tournament fact needed is "some vertex of a t-set has ≥ ⌈(t−1)/2⌉ in-neighbours inside it".
6. Corollary B2. This closes the whole [n−3, n] band for n ≤ 13 with no case analysis on trees.
7. Lemma 2 and Corollary C1.
