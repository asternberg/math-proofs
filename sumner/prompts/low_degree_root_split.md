# Task: Create and Kernel-Verify `/Users/assafsternberg/code/math-proofs/sumner/LowDegreeAndRootSplit.lean`

You are proving a new self-contained Lean 4 module toward Sumner's Universal Tournament Conjecture (`FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`).

Read for reference:
- `/Users/assafsternberg/code/math-proofs/sumner/UnifiedSplitAndCycle.lean` (for `exists_side_map` / `embeds_of_split` conventions)
- `/Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.lean` (for leaf domination / leaf deletion conventions)
- `/Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.lean` (optional, for out-branching / reversal conventions if helpful)

## Strict Formatting & Linter Rules
- Line 1 MUST be: `import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`
- Subsequent imports may ONLY be `import Mathlib` (or `import Mathlib...`) — self-contained, no imports of local files.
- NO `sorry`, `admit`, `axiom`, `native_decide`, NO double quotes `"` outside comments, NO `#check`/`#eval`/`#print`, `set_option maxHeartbeats ... in` BEFORE docstrings.
- Compile from `/Users/assafsternberg/code/.lean-env/formal-conjectures` using:
  ```bash
  cd /Users/assafsternberg/code/.lean-env/formal-conjectures && \
  ELAN_HOME=/Users/assafsternberg/code/.lean-env/elan \
  XDG_CACHE_HOME=/Users/assafsternberg/code/.lean-env/cache \
  PATH="/Users/assafsternberg/code/.lean-env/elan/bin:$PATH" \
  lake env lean /Users/assafsternberg/code/math-proofs/sumner/LowDegreeAndRootSplit.lean
  ```

## Mathematical Theorems to Prove

### Part 1: Unrestricted Low-Degree Theorem (`embeds_of_min_semidegree_le_three`)
Suppose `n : ℕ` (`6 ≤ n`), strong induction `ih` holds for all `2 ≤ m < n`:
```lean
(ih : ∀ m, 2 ≤ m → m < n →
  ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
    Fintype.card W' = m → IsOrientedTree D' →
    ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
      Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
```
Let `D : Digraph W` (`Fintype.card W = n`, `IsOrientedTree D`) and `G : Digraph V` (`Fintype.card V = 2 * n - 2`, `G.IsTournament`).
Assume `D` is NOT an out-arborescence from a single source and NOT an in-arborescence into a single sink (specifically:
- `¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1`
- `¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj w z} = 1`
Note: in `open-math-agents`, every Heart-`≤ 4` tree is already excluded in the open core, and an out-arborescence has Heart `{r}` of size 1, so the open core automatically satisfies both!).
**Prove**: If there exists `x : V` with `#{u | G.Adj u x} ≤ 3 ∨ #{u | G.Adj x u} ≤ 3`, then `Embeds D G`!

#### Exact Proof Blueprint for Part 1
First prove the in-degree side `embeds_of_inDeg_le_three` (`#{u | G.Adj u x} ≤ 3`, assuming `¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1`), and deduce the out-degree side by reversing both `D` and `G` (`Digraph.reverse` — reversing an oriented tree is an oriented tree on the same underlying `SimpleGraph`, reversing a tournament is a tournament, and reversing swaps in-degree and out-degree!).

For `#{u | G.Adj u x} = b ≤ 3` (so `#{u | G.Adj x u} = 2 * n - 3 - b ≥ 2 * n - 6`):
- **Case A**: `D` has an internal source `t : W` (`#{z | D.Adj z t} = 0` and `2 ≤ #{z | D.Adj t z}`)!
  Map `t ↦ x` and embed the `r = #{z | D.Adj t z} ≥ 2` branches of `D - t` into `N^+_G(x)` (`card ≥ 2 * n - 6`)!
  Specifically, removing `t` from the underlying tree `T` partitions `W \ {t}` into `r ≥ 2` connected components `C₁, ..., C_r` (each component corresponds to a unique neighbor `w` of `t`, which satisfies `D.Adj t w` since `#{z | D.Adj z t} = 0`!).
  Order the components by decreasing size `c₁ ≥ c₂ ≥ ... ≥ c_r ≥ 1` (`∑ c_j = n - 1`, `r ≥ 2`, so `c₁ ≤ n - 2`).
  Check chunk capacities against `S.card = #{u | G.Adj x u} ≥ 2 * n - 6` (`S.card + 2 ≥ 2 * n - 4`):
  - Total vertices `≤ i` is `≤ n - 1 ≤ 2 * n - 6 ≤ S.card` (since `n ≥ 6`, actually `n ≥ 5`)!
  - For `i = 1`: `0 + 2 * c₁ ≤ 2 * (n - 2) = 2 * n - 4 ≤ S.card + 2`!
  - For `i ≥ 2`:
    - If `c_i = 1`: `(c₁ + ... + c_{i-1}) + 2 * 1 = (c₁ + ... + c_i) + 1 ≤ (n - 1) + 1 = n ≤ 2 * n - 4`!
    - If `c_i ≥ 2`: since `i ≥ 2` and `c₁ ≥ c_i`, we have `2 * c_i ≤ c₁ + c_i`, wait: `(c₁ + ... + c_{i-1}) + 2 * c_i = (c₁ + ... + c_i) + c_i`! Since `c₁ ≥ c_i` and `i ≥ 2`, `2 * c_i ≤ c₁ + ... + c_i ≤ n - 1`, so `c_i ≤ (n - 1) / 2`, hence `(c₁ + ... + c_i) + c_i ≤ (n - 1) + (n - 1) / 2 ≤ 2 * n - 4` for all `n ≥ 5`!
  Apply `embeds_of_split` (or `exists_side_map`) to get `Embeds D G`!

- **Case B**: Every source `s` of `D` (`#{z | D.Adj z s} = 0`) has `#{z | D.Adj s z} ≤ 1` (hence `= 1` since `n ≥ 6 ≥ 2` and `T` is connected, so `s` is a **source leaf**!).
  First show `D` has **at least two distinct source leaves `l₁ ≠ l₂`**!
  *Why*:
  - Every finite oriented tree (`n ≥ 1`) has `∑ w : W, #{z | D.Adj z w} = #{(u, v) | D.Adj u v} = T.edgeFinset.card = n - 1`!
  - Hence at least one vertex `s₁` has `#{z | D.Adj z s₁} = 0`.
  - Suppose `s₁` were the ONLY vertex with `#{z | D.Adj z w} = 0`. Then every `w ≠ s₁` has `1 ≤ #{z | D.Adj z w}`. If ANY `w₀ ≠ s₁` had `2 ≤ #{z | D.Adj z w₀}`, the sum over `W \ {s₁}` (`n - 1` vertices) would be `≥ n > n - 1`, contradiction! Thus `∀ w ≠ s₁, #{z | D.Adj z w} = 1`, contradicting our hypothesis `¬ ∃ r, ∀ w ≠ r, #{z | D.Adj z w} = 1`!!
  So there exist two distinct source leaves `l₁ ≠ l₂` (`#{z | D.Adj z l_j} = 0`, `#{z | D.Adj l_j z} = 1`)!
  Now examine `N_in := Finset.univ.filter (fun u => G.Adj u x)` (`N_in.card = b ≤ 3`):
  - **Subcase B1 (Dominating pair exists)**: Suppose there exists `y : V` (`y ≠ x`) such that `∀ z ∈ N_in.erase y, G.Adj y z`!
    (Notice: this AUTOMATICALLY holds if `b ≤ 2`! If `b = 0` or `b = 1`, pick `y` in `N_in` if `b = 1` or any `y ≠ x` if `b = 0`; if `b = 2` with `N_in = {z₁, z₂}`, since `z₁ ≠ z₂` in tournament `G`, either `G.Adj z₁ z₂` or `G.Adj z₂ z₁`!).
    Then `P := ({x, y} : Finset V)` has `P.card = 2`, and EVERY `u ∉ P` satisfies `G.Adj x u ∨ G.Adj y u`!
    Delete the single leaf `l₁` from `D`: `D.induce {w : W // w ≠ l₁}` is an oriented tree on `n - 1` (`2 ≤ n - 1 < n`) vertices, and `G.induce {v : V // v ∉ P}` is a tournament on `(2 * n - 2) - 2 = 2 * (n - 1) - 2` vertices!
    By `ih`, embed `D - l₁` into `G - P` via `f₀`. Let `p₁` be the unique out-neighbor of `l₁` in `D` (`p₁ ≠ l₁`), and `u₁ = f₀ p₁ ∉ P`. Since `G.Adj x u₁ ∨ G.Adj y u₁`, map `l₁` to `x` if `G.Adj x u₁` else `y`! That gives `Embeds D G`!
  - **Subcase B2 (`b = 3` and NO `y ≠ x` beats `N_in.erase y`)**:
    Let `Z := insert x N_in`. Since `x ∉ N_in` and `N_in.card = 3`, **`Z.card = 4`**!
    And for EVERY `u ∉ Z`:
    1. `u ≠ x` and `u ∉ N_in`, so `G.Adj x u`!
    2. Since `y := u` (`u ≠ x`) does NOT satisfy `∀ z ∈ N_in.erase u, G.Adj u z` (and `N_in.erase u = N_in` since `u ∉ N_in`), there exists `z ∈ N_in` with `¬ G.Adj u z`, hence `G.Adj z u`!
    Therefore, **every `u ∉ Z` has AT LEAST TWO distinct in-neighbors in `Z` (`x` and some `z ∈ N_in`, with `z ≠ x`)**!!
    Now delete BOTH source leaves `l₁` and `l₂` (`l₁ ≠ l₂`) from `D`!
    Since `n ≥ 6`, `l₁` and `l₂` are non-adjacent leaves (`D.Adj l₁ l₂` would make `T` a 2-vertex component `{l₁, l₂}`, impossible in a connected `n`-vertex tree with `n ≥ 6`!), so deleting `l₁` then `l₂` yields an oriented tree on `n - 2` (`4 ≤ n - 2 < n`) vertices, and `G - Z` has `(2 * n - 2) - 4 = 2 * (n - 2) - 2` vertices!
    By `ih`, embed `D - {l₁, l₂}` into `G - Z` via `f₀`.
    Let `p₁, p₂ ∈ W \ {l₁, l₂}` be the unique out-neighbors of `l₁, l₂` (`D.Adj l₁ p₁`, `D.Adj l₂ p₂` — note `p₁` and `p₂` MAY be equal!).
    Map `l₁ ↦ x` (since `f₀ p₁ ∉ Z`, we know `G.Adj x (f₀ p₁)`!), and since `f₀ p₂ ∉ Z` has an in-neighbor `z ∈ N_in` (`z ≠ x`, `G.Adj z (f₀ p₂)`), map `l₂ ↦ z`!!
    *(Look how clean that is: `l₁` ALWAYS goes to `x`, and `l₂` ALWAYS goes to `z ∈ N_in`! Disjoint automatically since `x ∉ N_in`!)*

---

### Part 2: Mixed-Root Excess Split & Maximum Degree Bound (`embeds_of_mixed_root_excess`, `embeds_of_mixed_degree_bound`)
Under the same strong induction hypothesis `ih` (`n ≥ 4`), let `D : Digraph W` (`Fintype.card W = n`, `IsOrientedTree D`) and `G : Digraph V` (`Fintype.card V = 2 * n - 2`, `G.IsTournament`).
Suppose `v : W` is a **mixed** vertex of `D`:
- `a := #{w | D.Adj v w} ≥ 1`
- `b := #{w | D.Adj w v} ≥ 1`.
Removing `v` from the underlying tree `T` partitions `W \ {v}` into two disjoint sets:
- `X_set`: vertices whose unique path to `v` in `T` meets `v` at an out-neighbor `w` of `v` (`D.Adj v w`); write `x := X_set.card` (`a` connected components, `a ≤ x`).
- `Y_set`: vertices whose unique path to `v` in `T` meets `v` at an in-neighbor `w` of `v` (`D.Adj w v`); write `y := Y_set.card` (`b` connected components, `b ≤ y`, `x + y = n - 1`).

1. **Forest Chunk Packing Bound (`forest_chunk_demand_le`)**:
   Prove that for the outward branch forest `X_set` (`x` vertices partitioned into `a ≥ 1` branch subtrees `C₁, ..., C_a`), ordering the `a` branches by decreasing size gives a chunk map `ρ_+` whose maximum demand is **`u_X := max x (2 * x - 2 * a)`** (`= x + (x - 2 * a)` in `ℕ`)!
   *Check the algebra*: For sorted sizes `c₁ ≥ c₂ ≥ ... ≥ c_a ≥ 1` summing to `x`:
   - `c₁ + ... + c_i ≤ x ≤ max x (2 * x - 2 * a)`!
   - We need `(c₁ + ... + c_{i-1}) + 2 * c_i ≤ max x (2 * x - 2 * a) + 2`:
     - If `c_i = 1`: `(c₁ + ... + c_{i-1}) + 2 = (c₁ + ... + c_i) + 1 ≤ x + 1 ≤ max x (2 * x - 2 * a) + 2`!
     - If `c_i ≥ 2`: For all `j < i`, `c_j ≥ c_i ≥ 2`, so `S_{i-1} := c₁ + ... + c_{i-1} ≥ 2 * (i - 1)`. For all `j > i`, `c_j ≥ 1`, so `R_i := c_{i+1} + ... + c_a ≥ a - i`. Since `x = S_{i-1} + c_i + R_i`, we have:
       `2 * x - 2 * a + 2 = 2 * S_{i-1} + 2 * c_i + 2 * R_i - 2 * a + 2 = (S_{i-1} + 2 * c_i) + (S_{i-1} - 2 * (i - 1)) + 2 * (R_i - (a - i)) ≥ S_{i-1} + 2 * c_i`!!
   Dually, the inward branch forest `Y_set` has chunk demand **`u_Y := max y (2 * y - 2 * b)`** (`= y + (y - 2 * b)` in `ℕ`)!

2. **Mixed-Root Excess Theorem (`embeds_of_mixed_root_excess`)**:
   Prove that if **`(x - 2 * a) + (y - 2 * b) ≤ a + b`** (using natural-number subtraction, so `x - 2 * a = 0` when `x ≤ 2 * a`!), then **`Embeds D G`**!
   *Proof*:
   Let `u_X := x + (x - 2 * a)` and `u_Y := y + (y - 2 * b)`.
   Define `H := Finset.univ.filter (fun u : V => u_X + y - b ≤ #{z | G.Adj u z})` and `L := Finset.univ \ H`.
   Since `H.card + L.card = 2 * n - 2 = 2 * x + 2 * y`, either `2 * y ≤ H.card` or `2 * x ≤ L.card`!
   - **If `2 * y ≤ H.card`**: Take `H' ⊆ H` with `H'.card = 2 * y = 2 * (y + 1) - 2`. Note `{v} ∪ Y_set` induces an oriented tree on `y + 1` vertices (`2 ≤ y + 1 < n` since `1 ≤ b ≤ y` and `1 ≤ a ≤ x`). By `ih`, embed `D[{v} ∪ Y_set]` into `G[H']` via `f_Y`. Let `w₀ := f_Y v ∈ H' ⊆ H`.
     Every in-neighbor `q` of `v` in `Y_set` (`b` of them!) satisfies `G.Adj (f_Y q) w₀`, hence `¬ G.Adj w₀ (f_Y q)`. Also `¬ G.Adj w₀ w₀`. Thus at most `y - b` vertices of `f_Y({v} ∪ Y_set)` lie in `N^+_G(w₀)`, so `(N^+_G(w₀) \ image f_Y).card ≥ #{z | G.Adj w₀ z} - (y - b) ≥ u_X`!
     Embed `X_set` into `N^+_G(w₀) \ image f_Y` using `exists_side_map` (`ih`) and glue with `f_Y`!
   - **If `H.card < 2 * y`**: Then `2 * x ≤ L.card`. Every `u ∈ L` has `#{z | G.Adj u z} < u_X + y - b` (note `u_X + y - b ≥ 1` since `x ≥ a ≥ 1` and `y ≥ b`), so `#{z | G.Adj z u} = (2 * x + 2 * y - 1) - #{z | G.Adj u z} ≥ x + y + b - (x - 2 * a)`!
     Take `L' ⊆ L` with `L'.card = 2 * x = 2 * (x + 1) - 2`, embed `D[{v} ∪ X_set]` into `G[L']` by `ih` via `f_X`, let `w₀ := f_X v ∈ L' ⊆ L`. The `a` out-neighbors of `v` in `X_set` lie in `N^+_G(w₀)` (not `N^-_G(w₀)`), so `(N^-_G(w₀) \ image f_X).card ≥ (x + y + b - (x - 2 * a)) - (x - a) = y + a + b - (x - 2 * a) ≥ y + (y - 2 * b) = u_Y` (since `(x - 2 * a) + (y - 2 * b) ≤ a + b`)!
     Embed `Y_set` into `N^-_G(w₀) \ image f_X` using `exists_side_map` (on reversed edges / in-side) and glue with `f_X`!

3. **Degree Corollary (`embeds_of_mixed_degree_bound`)**:
   Immediately deduce: if `v : W` has `1 ≤ a`, `1 ≤ b`, and **`n - 1 ≤ 2 * (a + b) + min a b`**, then `(x - 2 * a) + (y - 2 * b) ≤ a + b` holds (`omega`!), hence **`Embeds D G`**!
   And also deduce **`embeds_of_degree_ge_half`**: for ANY vertex `v : W` (mixed OR pure!) with `n - 1 ≤ 2 * (#{w | D.Adj v w} + #{w | D.Adj w v})` (i.e. `2 * deg_D(v) ≥ n - 1`), `Embeds D G` holds!
   *(Check pure case `b = 0, 2 * a ≥ n - 1`, i.e. `x = n - 1 ≤ 2 * a`: then `u_X = max x (2 * x - 2 * a) = n - 1`! Pick a tournament vertex `w₀` of out-degree `≥ n - 1` (exists in every `(2n - 2)`-tournament by score sum `(n - 1)(2n - 3)`!), map `v ↦ w₀`, and embed `X_set` in `N^+_G(w₀)` via `exists_side_map`! Symmetrically if `a = 0, 2 * b ≥ n - 1`, pick `w₀` of in-degree `≥ n - 1`!)*

Verify that `LowDegreeAndRootSplit.lean` compiles with exit code 0, zero warnings, zero `sorry`, zero `axiom`. Summarize all theorem names and line count when done.
