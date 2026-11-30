# Task: Create and Kernel-Verify `/Users/assafsternberg/code/math-proofs/sumner/AnalyticOrderTen.lean`

You are proving the **100% Analytic (Enumeration-Free) Closure of `n = 10` Outside the `[6, 11]` Band** for Sumner's Universal Tournament Conjecture in Lean 4 (`FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`).

Read `/Users/assafsternberg/code/math-proofs/sumner/LowDegreeAndRootSplit.lean` (which ALREADY compiles with exit 0 and proves `embeds_of_min_semidegree_le_three`, `embeds_of_mixed_root_excess`, `embeds_of_degree_ge_half`, `exists_branch_labeling`, `embeds_of_glue`, `exists_side_map`) and `/Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.lean` (which proves `embeds_of_few_exceptions` / `few_branch` when `B.card < L.card`).

## Strict Formatting & Linter Rules
- Line 1 MUST be: `import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`
- Line 2 MUST be: `import Mathlib` (self-contained: copy/adapt needed lemmas from `LowDegreeAndRootSplit.lean` and `R1.H3.R1.H3.R1.lean`; do NOT import local files).
- NO `sorry`, `admit`, `axiom`, `native_decide`, NO double quotes `"` outside comments, NO `#check`/`#eval`/`#print`, `set_option maxHeartbeats ... in` BEFORE docstrings.
- Compile from `/Users/assafsternberg/code/.lean-env/formal-conjectures`:
  ```bash
  cd /Users/assafsternberg/code/.lean-env/formal-conjectures && \
  ELAN_HOME=/Users/assafsternberg/code/.lean-env/elan \
  XDG_CACHE_HOME=/Users/assafsternberg/code/.lean-env/cache \
  PATH="/Users/assafsternberg/code/.lean-env/elan/bin:$PATH" \
  lake env lean /Users/assafsternberg/code/math-proofs/sumner/AnalyticOrderTen.lean
  ```

## Main Theorem to Prove (`embeds_order_ten_unbalanced`)
Let `W` (`Fintype.card W = 10`) carry an oriented tree `D` (`IsOrientedTree D`) in the open core:
- `¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1` (not an out-arborescence)
- `¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj w z} = 1` (not an in-arborescence)
- `4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}` (at least 5 leaves)
- `5 ≤ 10 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}` (hence **exactly 5 leaves** and **5 core vertices**!)
Assume strong induction `ih` holds for all `2 ≤ m < 10`:
```lean
(ih : ∀ m, 2 ≤ m → m < 10 →
  ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
    Fintype.card W' = m → IsOrientedTree D' →
    ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
      Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
```
Let `G : Digraph V` (`Fintype.card V = 18`, `G.IsTournament`) satisfy:
- `∃ x : V, #{u | G.Adj x u} < 6 ∨ 11 < #{u | G.Adj x u}` (outside the `[6, 11]` band!).
**Prove: `Embeds D G`!**
*(Notice: we don't even need `G` to be 2-strong!! Check every step below — `embeds_of_few_exceptions`, `embeds_of_min_semidegree_le_three`, `embeds_of_mixed_root_excess`, and `embeds_of_split` work for ANY tournament `G` on 18 vertices!!)*

## Complete 100% Analytic Human Proof Blueprint (Zero Tree Enumeration!)

### Step 1: Tournament Score Reduction (`v_lo` and `v_hi`)
1. By `embeds_of_min_semidegree_le_three` (`n = 10 ≥ 6`), if `∃ v : V, #{u | G.Adj v u} ≤ 3 ∨ #{u | G.Adj u v} ≤ 3`, then `Embeds D G`!
   So assume **`∀ v : V, 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 13`** (since `d^+(v) + d^-(v) = 17`).
2. Since `∃ x : V, d^+(x) < 6 ∨ 11 < d^+(x)`:
   - Either `∃ v_lo : V, d^+(v_lo) ∈ {4, 5}` (`4 ≤ d^+(v_lo) ≤ 5`, hence `12 ≤ d^-(v_lo)`),
   - Or `∃ v_hi' : V, d^+(v_hi') ∈ {12, 13}` (`4 ≤ d^-(v_hi') ≤ 5` in `G^rev`).
   Prove a clean lemma **`embeds_ten_of_low_out_vertex`** assuming `∀ v, 4 ≤ d^+(v) ≤ 13` AND `∃ v_lo : V, d^+(v_lo) ≤ 5` (`4 ≤ d^+(v_lo)` and `12 ≤ d^-(v_lo)`), and deduce the `12 ≤ d^+(v_hi')` case by reversing `D` and `G`!
3. Inside `embeds_ten_of_low_out_vertex`:
   Suppose `∀ v : V, d^+(v) ≤ 9`.
   Let `B := Finset.univ.filter (fun v : V => d^+(v) ≠ 8 ∧ d^+(v) ≠ 9)`.
   Note `v_lo ∈ B` (since `d^+(v_lo) ≤ 5`), every `v ∈ B.erase v_lo` has `d^+(v) ≤ 7` (since `d^+(v) ≤ 9` and `∉ {8, 9}`), and every `v ∈ Finset.univ \ B` has `d^+(v) ≤ 9`.
   Summing `d^+(v)` over `Finset.univ` (`∑ v, d^+(v) = 18 * 17 / 2 = 153`, since `2 * ∑ v, d^+(v) = 18 * 17`):
   `153 ≤ 5 + 7 * (B.card - 1) + 9 * (18 - B.card)`, which gives `2 * B.card ≤ 7`, so **`B.card ≤ 3 < 5 = L.card`**!
   By `embeds_of_few_exceptions` (copy the clean ~250-line proof from `R1.H3.R1.H3.R1.lean`! Note `embeds_of_few_exceptions` does NOT even need 2-strong — check `R1.H3.R1.H3.R1.lean` line 643: `few_branch` does NOT take `hstrong`!!), **`Embeds D G` holds immediately**!
4. Otherwise, there exists **`v_hi : V` with `10 ≤ d^+(v_hi)`** (and since `d^+(v_hi) ≤ 13`, **`4 ≤ d^-(v_hi)`**)!
   So we now have TWO guaranteed host vertices:
   - **`v_lo : V`** with **`4 ≤ d^+(v_lo)` AND `12 ≤ d^-(v_lo)`**!
   - **`v_hi : V`** with **`10 ≤ d^+(v_hi)` AND `4 ≤ d^-(v_hi)`**!

### Step 2: General Forest Chunk Demand Helper Lemmas
Using `embeds_of_split` / `exists_branch_labeling` from `LowDegreeAndRootSplit.lean`:
At any tree vertex `t : W`, `T - t` splits into `X = outBranch D t` (`x = X.card`, `a = #{w | D.Adj t w}` components) and `Y = inBranch D t` (`y = Y.card`, `b = #{w | D.Adj w t}` components, `x + y = 9`).
Prove three tiny arithmetic bounds on the sorted chunk demand `R(C₁, ..., C_r)` of a collection of branches of total size `s` where every branch has size `≤ M_max`:
1. **`demand_le_four_of_card_le_three`**: If total size `s ≤ 3`, then chunk demand is **`≤ 4`**!
   *(Why: if `r = 0`, demand `0`; if `s ≤ 2`, `max s (2*s - 2*r) ≤ 2 ≤ 4`; if `s = 3`, `r ≥ 1` gives `max 3 (6 - 2*r) ≤ 4` — follows in 1 line from `forest_chunk_demand_le`!!)*
2. **`demand_le_ten_of_card_le_ eight_max_five`** (and `≤ 11` for `s = 9, max ≤ 5`):
   Wait — look how `forest_chunk_demand_le` (`max s (2 * s - 2 * r)`) ALREADY handles almost everything WITHOUT even sorting casework!!
   CHECK `max s (2 * s - 2 * r)` WHEN EVERY BRANCH HAS SIZE `≤ 5`:
   - If `6 ≤ s ≤ 8`: since every branch has size `≤ 5` and `s ≥ 6`, there MUST be **`r ≥ 2` branches** (`r = 1` would give a single branch of size `s ≥ 6 > 5`, impossible!)!
     Plug `r ≥ 2` and `s ≤ 8` into `forest_chunk_demand_le`:
     `max s (2 * s - 2 * r) ≤ max 8 (16 - 4) = 12` — wait: for `s = 6, 7`, `2 * 7 - 4 = 10 ≤ 10`!!
     What about `s = 8` (`r ≥ 2`, max branch `≤ 5`)?
     - If `r ≥ 3`: `2 * 8 - 2 * 3 = 10 ≤ 10`!
     - If `r = 2` (`c₁ ≥ c₂`, `c₁ + c₂ = 8`, `c₁ ≤ 5`): `(c₁, c₂)` is `(5, 3)` (demand `max(2*5-2, 5 + 2*3 - 2) = max(8, 9) = 9 ≤ 10`) or `(4, 4)` (demand `max(6, 4 + 6) = 10 ≤ 10`)!
     **SO FOR ALL `s ≤ 8` WITH MAX BRANCH `≤ 5`, DEMAND IS ALWAYS `≤ 10`!!**
   - What about `s = 9` with max branch `≤ 5`?
     - Since `s = 9` and max branch `≤ 5`, `r ≥ 2`!
     - For `v_lo` (`d^-(v_lo) ≥ 12`!): `forest_chunk_demand_le` with `s = 9, r ≥ 2` IMMEDIATELY gives `max 9 (2 * 9 - 2 * 2) = 14`? Wait: check `r = 2` vs `r ≥ 3`:
       * If `r ≥ 3`: `max 9 (18 - 6) = 12 ≤ 12` (`forest_chunk_demand_le` gives `≤ 12` in ONE LINE!!)!
       * If `r = 2` (`c₁ + c₂ = 9`, `c₁ ≤ 5`, `c₂ ≤ 5`): the ONLY pair is `(5, 4)`, which has chunk demand `max(2*5 - 2, 5 + 2*4 - 2) = max(8, 11) = 11 ≤ 12`!!
     **SO FOR `s = 9` WITH MAX BRANCH `≤ 5`, DEMAND IS ALWAYS `≤ 11 ≤ 12` (and `≤ 10` UNLESS `r = 2` with sizes `(5, 4)`)!!**
   - **AND CHECK THE `6`-BRANCH LEMMA (`demand_eq_ten_of_six_branch`)**:
     Suppose at a vertex `u₀`, ONE branch `B₀` has size `6`, and all OTHER branches on the SAME side have total size `s' ≤ 3` (`r'` branches)!
     Put `B₀` (`size 6`) as chunk `1` (`2 * 6 - 2 = 10`), and label the remaining `r'` branches (`total size s' ≤ 3`) as chunks `2, ..., r' + 1` in decreasing size order!
     Check chunk `i` (`i ≥ 2`): earlier chunks have size `6 + S'_{i-2}`, current chunk `c_i` has demand `≤ 4` on the `s' ≤ 3` part (`S'_{i-2} + 2 * c_i ≤ 4 + 2 = 6` if `c_i ≥ 2`, or if `c_i = 1` then `6 + S'_{i-2} + 2 * 1 = 6 + S'_{i-1} + 1 ≤ 6 + 3 + 1 = 10 <= 10 + 2`)!
     Wait: check EVERY possibility for `s' ≤ 3`:
     - `c_i = 1`: `(6 + S'_{i-2}) + 2 * 1 = 7 + S'_{i-1} ≤ 7 + 3 = 10 ≤ 12` (`= 10 + 2`), and total vertices `6 + s' ≤ 9 ≤ 10`!
     - `c_i = 2` (`i = 2`, `S'_0 = 0`): `6 + 2 * 2 = 10 ≤ 12`!
     - `c_i = 3` (`i = 2`, `S'_0 = 0`): `6 + 2 * 3 = 12 ≤ 12` (`= 10 + 2`)!!
     **SO `B₀` (SIZE `6`) PLUS ANY BRANCHES OF TOTAL SIZE `≤ 3` ALWAYS PACKS INTO CAPACITY `10` (`≤ 10 + 2` AND TOTAL SIZE `≤ 9 ≤ 10`)!!**

### Step 3: Centroid Existence & 4-Line Dispatch at `n = 10`
1. **Existence of a centroid `c : W` (`exists_centroid_ten`)**:
   Pick `c : W` minimizing the maximum component size of `T - c`. Show every component `C_i` of `T - c` (each corresponding to a neighbor `w` of `c` in `T`) has `C_i.card ≤ 5`!
   *(Proof: if neighbor `w` of `c` had branch `C_w` of size `≥ 6`, then moving from `c` to `w`, the branch containing `c` has size `10 - C_w.card ≤ 4 < C_w.card`, and every other branch at `w` is a strict subset of `C_w`, hence has size `< C_w.card`, contradicting minimality of `c`!)*
2. Let `x := (outBranch D c).card`, `y := (inBranch D c).card` (`x + y = 9`).
   - **Case 1 (`x ≤ 3`)**: Out-demand at `c` is `≤ 4` (`≤ d^+(v_lo)`), in-demand at `c` (`y ≤ 9`, max branch `≤ 5`) is `≤ 11 ≤ 12` (`≤ d^-(v_lo)`). Map `c ↦ v_lo`!
   - **Case 2 (`6 ≤ x ≤ 8`, so `y ≤ 3`)**: Out-demand at `c` (`x ≤ 8`, max branch `≤ 5`) is `≤ 10` (`≤ d^+(v_hi)`), in-demand at `c` (`y ≤ 3`) is `≤ 4` (`≤ d^-(v_hi)`). Map `c ↦ v_hi`!
   - **Case 3 (`x = 9`, `y = 0`)**:
     - If `r_out = #{w | D.Adj c w} ≥ 3`: `forest_chunk_demand_le` gives out-demand `max 9 (18 - 2*r_out) ≤ 12`? Wait: if `r_out ≥ 4`, `18 - 8 = 10 ≤ 10` (`c ↦ v_hi`!)! What if `r_out = 3` (`c₁ + c₂ + c₃ = 9`, `c₁ ≤ 5`)? Check: `(5, 3, 1) -> max(8, 5+4, 9) = 9 ≤ 10`, `(5, 2, 2) -> max(8, 5+2, 7+2) = 9 ≤ 10`, `(4, 4, 1) -> max(6, 4+6, 9) = 10 ≤ 10`, `(4, 3, 2) -> max(6, 4+4, 7+2) = 9 ≤ 10`, `(3, 3, 3) -> max(4, 3+4, 6+4) = 10 ≤ 10` — **ALL `r_out ≥ 3` HAVE OUT-DEMAND `≤ 10` (`c ↦ v_hi` WORKS!)**!
     - If `r_out = 2` (`c₁ + c₂ = 9`, `c₁ ≤ 5, c₂ ≤ 5`, so `{c₁, c₂} = {5, 4}`!): let `c'` be the out-neighbor of `c` whose branch has size `5` (`D.Adj c c'`). Removing `c'` gives ONE in-branch containing `c` of size `10 - 5 = 5`, and remaining branches inside `c'`'s subtree of total size `4` (hence every branch at `c'` has size `≤ 5` — `c'` is ALSO a centroid!). And at `c'`, since `D.Adj c c'`, the `5`-branch containing `c` is in `inBranch D c'`, so `(inBranch D c').card ≥ 5`!
       * If `(inBranch D c').card ≥ 6` (`(outBranch D c').card ≤ 3`): Case 1 at `c'` (`c' ↦ v_lo`)!
       * If `(inBranch D c').card = 5` (`(outBranch D c').card = 4`): falls into Case 4 below at `c'`!
   - **Case 4 (`(x, y) ∈ {(4, 5), (5, 4)}` at centroid `c`)**:
     Note `1 ≤ x` and `1 ≤ y`, so `1 ≤ a` (`a = #{w | D.Adj c w}`) and `1 ≤ b` (`b = #{w | D.Adj w c}`).
     By `embeds_of_mixed_root_excess`, if `(x - 2 * a) + (y - 2 * b) ≤ a + b`, we already have `Embeds D G`!
     Otherwise `(x - 2 * a) + (y - 2 * b) > a + b`, which since `(x, y) = (4, 5)` or `(5, 4)` and `a ≥ 1, b ≥ 1`, forces **`a = 1 ∧ b = 1`** (`omega`!)!
     Thus `c` has **one** out-neighbor and **one** in-neighbor; one of those two neighbors — call it `u₀` — roots the single branch `B_4` of size **`4`** (`B_4.card = 4`), and the complement `W \ B_4` (containing `c` and the `5`-branch) is a single connected subtree of size **`6`** attached to `u₀` via the single arc between `c` and `u₀`!
     At `u₀`, `W \ {u₀}` consists of the `6`-branch `W \ B_4` on one side, plus sub-branches of `B_4 \ {u₀}` of total size **`3`** (`4 - 1 = 3`) distributed arbitrarily between `outBranch D u₀` and `inBranch D u₀`!
     - If `D.Adj c u₀` (`W \ B_4` of size `6` is in `inBranch D u₀`!):
       `inBranch D u₀` consists of the `6`-branch plus `≤ 3` vertices (chunk demand `= 10 ≤ 12 = d^-(v_lo)` by `demand_eq_ten_of_six_branch`!), and `outBranch D u₀` has size `≤ 3` (chunk demand `≤ 4 ≤ d^+(v_lo)` by `demand_le_four_of_card_le_three`!). Map `u₀ ↦ v_lo`!
     - If `D.Adj u₀ c` (`W \ B_4` of size `6` is in `outBranch D u₀`!):
       `outBranch D u₀` consists of the `6`-branch plus `≤ 3` vertices (chunk demand `= 10 ≤ d^+(v_hi)`!), and `inBranch D u₀` has size `≤ 3` (chunk demand `≤ 4 ≤ d^-(v_hi)`!). Map `u₀ ↦ v_hi`!

Verify that `AnalyticOrderTen.lean` compiles with exit code 0, zero warnings, zero `sorry`, zero `axiom`, zero `"`. Summarize theorem names and line count when done.
