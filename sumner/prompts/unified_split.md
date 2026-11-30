# Task: Create and Verify `/Users/assafsternberg/code/math-proofs/sumner/UnifiedSplitAndCycle.lean`

You are working on proving theorems toward Sumner's Universal Tournament Conjecture in Lean 4 (`FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`).

Read the two existing kernel-verified Lean 4 modules in `/Users/assafsternberg/code/math-proofs/sumner/`:
1. `/Users/assafsternberg/code/math-proofs/sumner/ArcSplit.lean` (proves `embeds_of_canonical_arc_split`)
2. `/Users/assafsternberg/code/math-proofs/sumner/LandauAndNumericArcSplit.lean` (proves `landau_score_window`, `exists_disjoint_arc_regions_of_numeric`, and `exists_arc_few_three_cycles`)

Also inspect `/Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.lean` (for `embeds_of_split`) if helpful.

## Goal
Create a self-contained, zero-`sorry`, zero-`axiom`, linter-clean Lean 4 file:
`/Users/assafsternberg/code/math-proofs/sumner/UnifiedSplitAndCycle.lean`

Follow LeftToSolve formatting rules strictly:
- Line 1 MUST be `import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`
- Subsequent imports may ONLY be `import Mathlib` (or `import Mathlib...`) — do NOT import `ArcSplit` or `LandauAndNumericArcSplit` directly; include the needed lemmas cleanly so the file compiles standalone.
- NO double quotes `"` anywhere outside comments, NO `#check`/`#eval`, NO `sorry`/`admit`/`axiom`/`native_decide`, `set_option maxHeartbeats ... in` BEFORE docstrings.

Prove the following unified theorems in `UnifiedSplitAndCycle.lean`:

1. **`embeds_of_numeric_arc_split` (Theorem A6 — Numeric Arc-Split Criterion)**:
   Suppose strong induction `ih` holds for all `2 ≤ m < n`, `D` is an oriented tree on `n` vertices with cut arc `u → w` (`S_u` on `u`'s side, `W \ S_u` on `w`'s side), `G` is a tournament on `2n - 2` vertices with arc `x → y`, and `(φ1, φ2, φ3, φ4 : ℕ)` satisfy the numeric Hall conditions `(S)` and `(P)` from `exists_disjoint_arc_regions_of_numeric`:
   - `φ1 ≤ #{z | G.Adj x z ∧ z ≠ y}`, `φ4 ≤ #{z | G.Adj z x}`, `φ2 ≤ #{z | G.Adj y z}`, `φ3 ≤ #{z | G.Adj z y ∧ z ≠ x}`
   - `φ1 + φ2 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)}`
   - `φ3 + φ4 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)}`
   - `φ1 + φ3 ≤ #{z | G.Adj x z ∧ z ≠ y}`
   - `φ2 + φ4 ≤ #{z | G.Adj y z}`
   - `φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4`
   AND chunking maps `ρ_u, ρ_w : W → ℤ` satisfy the capacity bounds against `φ1`, `φ4`, `φ2`, `φ3` respectively (`U_x = R1 ∪ R4`, `U_y = R2 ∪ R3`, where `R1 ⊆ N^+(x) \ {y}` gives out-capacity `φ1` at `x`, `R4 ⊆ N^-(x)` gives in-capacity `φ4` at `x`, `R2 ⊆ N^+(y)` gives out-capacity `φ2` at `y`, and `R3 ⊆ N^-(y) \ {x}` gives in-capacity `φ3` at `y`!).
   Notice: `embeds_of_arc_split` in `ArcSplit.lean` ALREADY works with `#{z ∈ U_x | G.Adj x z}`, `#{z ∈ U_x | G.Adj z x}`, `#{z ∈ U_y | G.Adj y z}`, `#{z ∈ U_y | G.Adj z y}`! And since `R1 ⊆ {z | G.Adj x z ∧ z ≠ y}` and `R4 ⊆ {z | G.Adj z x}` are disjoint, for `U_x = R1 ∪ R4` we have `#{z ∈ U_x | G.Adj x z} = R1.card = φ1` and `#{z ∈ U_x | G.Adj z x} = R4.card = φ4`! Similarly for `U_y = R2 ∪ R3`, `#{z ∈ U_y | G.Adj y z} = φ2` and `#{z ∈ U_y | G.Adj z y} = φ3`!
   Prove `Embeds D G`!

2. **`embeds_of_few_three_cycles_arc_split` (Corollary C1 — Universal Few-3-Cycles Arc Split)**:
   Combine `exists_arc_few_three_cycles` (`∃ x y, G.Adj x y ∧ #{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2`) with `embeds_of_numeric_arc_split`!
   Specifically, if `G` is a tournament on `2n - 2` vertices (`2 ≤ n`), and for EVERY score pair `(dx, dy)` with `dx + dy ≤ 2 * n - 3 + (n - 1) / 2`? Wait: state it cleanly as:
   If for every `(dx, dy, b : ℕ)` with `dx ≤ 2 * n - 3`, `dy ≤ 2 * n - 3`, `b ≤ (n - 1) / 2`, `b ≤ dy`, `b + (2 * n - 3 - dx) ≤ 2 * n - 4` (or even simpler: quantify over `x y : V` with `G.Adj x y` and `#{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2`, OR state that if `∀ x y : V, G.Adj x y → #{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2 → ∃ u w S_u φ1 φ2 φ3 φ4 ρ_u ρ_w, ...`, then `Embeds D G`!).
   Even better: prove BOTH:
   - `four_class_identities_of_arc`: for any arc `x → y` in a tournament `G` on `2n - 2` vertices, writing `b = #{z | G.Adj y z ∧ G.Adj z x}` (`B`), `dx = #{z | G.Adj x z}`, `dy = #{z | G.Adj y z}`:
     - `#{z | G.Adj y z} = #{z | G.Adj x z ∧ G.Adj y z} + b` (`dy = a_out + b`)
     - `#{z | G.Adj x z ∧ z ≠ y} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj x z ∧ G.Adj z y}` (`dx - 1 = a_out + m`)
     - `#{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)} = dx - 1 + b`
     - `#{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)} = (2 * n - 4 - dy) + b`
   - `embeds_of_few_three_cycles_arc_split`: since `exists_arc_few_three_cycles` produces an arc `x → y` with `#{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2`, if such an arc admits `(u, w, S_u, φ1, φ2, φ3, φ4, ρ_u, ρ_w)` satisfying the numeric conditions, then `Embeds D G`!

3. **`embeds_of_strong_score_window_split` (Vertex-Split + Strong Landau Score Window)**:
   Combine `embeds_of_split` with `landau_score_window`: if `G` is a strong tournament (`∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v`, or 2-strong) on `2n - 2` vertices (`2 ≤ n`), and there exist `t : W`, `lo hi : ℕ`, and `ρ : W → ℤ` such that `lo + n ≤ hi + 3` (`hi ≤ 2 * n - 3`) and `ρ` satisfies the chunk capacity bounds at out-degree `lo` (i.e. `≤ lo + 2` and `≤ lo`) and in-degree `(2 * n - 3) - hi` (i.e. `≤ (2 * n - 3 - hi) + 2` and `≤ 2 * n - 3 - hi`), then `Embeds D G`!

## Compilation & Verification Command
Compile inside `/Users/assafsternberg/code/open-math-agents` using:
```bash
ELAN_HOME=/Users/assafsternberg/code/.lean-env/elan \
XDG_CACHE_HOME=/Users/assafsternberg/code/.lean-env/cache \
PATH="/Users/assafsternberg/code/.lean-env/elan/bin:$PATH" \
lake env lean /Users/assafsternberg/code/math-proofs/sumner/UnifiedSplitAndCycle.lean
```
Also run `/Users/assafsternberg/code/open-math-agents/tools/lint.py` if applicable (note: only check banned tokens / formatting).
Ensure compilation exits with code 0, zero warnings, zero `sorry`, zero `axiom`. Return a concise summary of all theorem names and line count.
