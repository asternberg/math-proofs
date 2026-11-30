# Task: Create and Kernel-Verify `/Users/assafsternberg/code/math-proofs/sumner/MatchingParity.lean`

You are proving a new self-contained Lean 4 module toward Sumner's Universal Tournament Conjecture (`FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`).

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
  lake env lean /Users/assafsternberg/code/math-proofs/sumner/MatchingParity.lean
  ```

## Mathematical Theorems to Prove

### 1. Universal `(2s + 1)!!` Odd-Parity Tournament Matching Theorem (`exists_universal_matching_set`)
Let `V` be a `Fintype` with `[DecidableEq V]`, `Fintype.card V = 2 * s + 1`, and `G : Digraph V` (`[DecidableRel G.Adj]`) satisfying `G.IsTournament`.
Prove that there exists `R : Finset V` with `R.card = s` such that for **every** sign prescription `σ : V → Bool`, there exists `g : V → V` satisfying:
- `∀ r ∈ R, g r ∉ R`
- `∀ r₁ ∈ R, ∀ r₂ ∈ R, g r₁ = g r₂ → r₁ = r₂`
- `∀ r ∈ R, (σ r = true → G.Adj r (g r)) ∧ (σ r = false → G.Adj (g r) r)`.

#### Clean Combinatorial Proof Blueprint for Lean 4
1. **Canonical representation of directed matchings from `R`**:
   For `R : Finset V` (`R.card = s`) and `σ : V → Bool`, define the finite set `Matchings G R σ : Finset (V → V)` of functions `g : V → V` such that:
   - `∀ x, x ∉ R → g x = x` (canonical outside `R` so each matching is a unique function!)
   - `∀ r ∈ R, g r ∉ R`
   - `∀ r₁ ∈ R, ∀ r₂ ∈ R, g r₁ = g r₂ → r₁ = r₂`
   - `∀ r ∈ R, if σ r then G.Adj r (g r) else G.Adj (g r) r`.

2. **Parity invariance under flipping one sign (`odd_matchings_iff_flip`)**:
   Suppose `R.card = s` (inside `Fintype.card V = 2 * s + 1`, so `(Finset.univ \ R).card = s + 1`), `r₀ ∈ R`, and `σ' = Function.update σ r₀ (!σ r₀)`.
   Prove `Odd (Matchings G R σ).card ↔ Odd (Matchings G R σ').card`!
   *How*: Define `PartialMatchings G R r₀ σ : Finset (V → V)` as functions `f₀ : V → V` canonical outside `R.erase r₀` (`∀ x, x ∉ R.erase r₀ → f₀ x = x`) mapping `R.erase r₀` injectively into `Finset.univ \ R` and respecting `σ` on `R.erase r₀`.
   Each `g ∈ Matchings G R σ` projects via `π g := Function.update g r₀ r₀` into `PartialMatchings G R r₀ σ`, and similarly for `σ'`.
   Notice `Matchings G R σ` and `Matchings G R σ'` are DISJOINT (because for `r₀ ∈ R`, `g r₀ ∉ R` implies `g r₀ ≠ r₀`, and `G.Adj r₀ (g r₀)` and `G.Adj (g r₀) r₀` cannot both hold in a tournament!).
   And for any fixed `f₀ ∈ PartialMatchings G R r₀ σ`, the set of unused outside vertices `U(f₀) := (Finset.univ \ R) \ (R.erase r₀).image f₀` has cardinality `(s + 1) - (s - 1) = 2`!
   Every `y ∈ U(f₀)` gives a valid completion `Function.update f₀ r₀ y` in **EXACTLY ONE** of `Matchings G R σ` or `Matchings G R σ'` (since `r₀ ≠ y` and `G` is a tournament, either `G.Adj r₀ y` or `G.Adj y r₀`, mutually exclusively!).
   Thus `(Matchings G R σ ∪ Matchings G R σ').card = 2 * (PartialMatchings G R r₀ σ).card`, so `(Matchings G R σ).card + (Matchings G R σ').card = 2 * (PartialMatchings G R r₀ σ).card`!
   Hence `Odd (Matchings G R σ).card ↔ Odd (Matchings G R σ').card`!
   By induction on `(R.filter (fun r => σ r = false)).card`, for EVERY `σ : V → Bool`, `Odd (Matchings G R σ).card ↔ Odd (Matchings G R (fun _ => true)).card`!

3. **Odd sum over all `R` for the all-outward sign `σ₀ := fun _ => true`**:
   Prove `Odd (∑ R ∈ (Finset.univ : Finset V).powersetCard s, (Matchings G R (fun _ => true)).card)`!
   *How*: The disjoint union (sigma type / biUnion) of `Matchings G R (fun _ => true)` over `R ∈ powersetCard s univ` is in **exact bijection** with the set of unordered `s`-edge matchings of `Finset.univ`!
   Even cleaner inductive proof without Sym2 if you prefer:
   Define an unordered `s`-matching of an arbitrary `A : Finset V` (`A.card = 2 * s + 1`) OR prove directly by induction on `s` that for ANY tournament `G` on `A : Finset V` with `A.card = 2 * s + 1`, the number of pairs `(R, g)` (`R ⊆ A`, `R.card = s`, `g` canonical outside `R`, mapping `R` injectively into `A \ R` with `∀ r ∈ R, G.Adj r (g r)`) is **ODD**!
   WAIT — CHECK THIS INDUCTION ON `s` DIRECTLY FOR DIRECTED OUTWARD MATCHINGS ON `A` (`A.card = 2 * s + 1`):
   - Base `s = 0`: `R = ∅`, `g = id`, count is `1` (`Odd 1`)!
   - Step `s → s + 1` (`A.card = 2 * s + 3`):
     In each valid `(R, g)` on `A` (`R.card = s + 1`, `(R ∪ R.image g).card = 2 * s + 2`), there is a **UNIQUE** unmatched vertex `u ∈ A \ (R ∪ R.image g)` (`A` has `2s + 3` elements, `R ∪ R.image g` has `2s + 2` elements)!
     Wait: on `B := A.erase u` (`B.card = 2 * s + 2`, nonempty since `2s + 2 ≥ 2`), pick `x₀ ∈ B` (e.g. via `B.Nonempty.choose`). In any perfect directed outward matching of `B` (`R ⊆ B`, `R.card = s + 1`, `R ∪ R.image g = B`), `x₀` is paired with a UNIQUE partner `y₀ ∈ B.erase x₀` (`(B.erase x₀).card = 2 * s + 1` — ODD!): either `x₀ ∈ R` and `g x₀ = y₀` (if `G.Adj x₀ y₀`), OR `y₀ ∈ R` and `g y₀ = x₀` (if `G.Adj y₀ x₀`) — **EXACTLY ONE** holds because `G` is a tournament! And removing `{x₀, y₀}` leaves a perfect directed outward matching on `(B.erase x₀).erase y₀` (`card = 2 * s`)!
     So first prove by induction on `k` (`B.card = 2 * k`) that the number of **perfect** directed outward matchings of `B` (`R ⊆ B`, `R.card = k`, `R ∪ R.image g = B`, `g` canonical outside `R`, `∀ r ∈ R, G.Adj r (g r)`) is **ODD** (`(2k - 1)!!` — each step peels one fixed `x₀ ∈ B` and sums over the `2k - 1` (odd!) partners `y₀ ∈ B.erase x₀`, each giving an odd count on `(B.erase x₀).erase y₀`!).
     Then for `A.card = 2 * s + 1`, partitioning by the unique unmatched vertex `u ∈ A` (`2 * s + 1` choices — ODD!) gives a sum of `2 * s + 1` odd numbers, which is **ODD**!!
   *Check that!* That avoids `Sym2` completely! Every object is just `(R, g) ∈ A.powersetCard k ×ˢ ...`!
   And if a sum of natural numbers over `R ∈ powersetCard s univ` is `Odd`, then at least one term `(Matchings G R (fun _ => true)).card` is `Odd` (otherwise every term is `Even`, so their sum is `Even`, contradiction)!
   Then by step 2, for THAT `R`, `(Matchings G R σ).card` is `Odd` (hence `≥ 1`) for **EVERY** `σ : V → Bool`!!

### 2. Pendant-Extension Tree Embedding Theorem (`embeds_of_pendant_extension`)
Let `n : ℕ` (`3 ≤ n`), `D : Digraph W` be an oriented tree on `Fintype.card W = n` vertices, and `G : Digraph V` be a tournament on `Fintype.card V = 2 * n - 2` vertices.
Suppose `L₀ : Finset W` is a set of leaves of `D` (`∀ l ∈ L₀, #{z | D.Adj l z ∨ D.Adj z l} = 1`) such that:
1. `W \ L₀` (`C₀ := Finset.univ \ L₀`) has `1 ≤ C₀.card` and `C₀.card ≤ n - 2` (or `D[C₀]` is an oriented tree that embeds into **every** tournament on `n - 2` vertices!).
   Wait: to avoid needing to prove `D[C₀]` is connected from scratch if easier, state BOTH:
   - General form (`embeds_of_induced_core_pendant_extension`): Suppose `C₀ : Finset W` is nonempty, `∀ a ∈ C₀, ∀ b ∈ C₀, ...` — actually, all we need for `Embeds D G` is:
     - Every vertex `l ∉ C₀` has **AT MOST ONE** (in fact, a unique) neighbor `p(l) ∈ C₀`, AND **NO** edges exist between vertices outside `C₀` (`∀ x ∉ C₀, ∀ y ∉ C₀, ¬ D.Adj x y`), AND **DISTINCT** vertices `l₁ ≠ l₂` outside `C₀` have **DISTINCT** neighbors in `C₀` (`∀ l₁ ∉ C₀, ∀ l₂ ∉ C₀, ∀ p ∈ C₀, (D.Adj l₁ p ∨ D.Adj p l₁) → (D.Adj l₂ p ∨ D.Adj p l₂) → l₁ = l₂`)!
     - AND the induced digraph `D.induce C₀` (`{w : W // w ∈ C₀}`) embeds into **every** tournament on `n - 2` vertices!
   Then `Embeds D G` holds!
   *Proof*: Pick any vertex `v_drop : V` (`Fintype.card V = 2 * n - 2 ≥ 4`, so `V` is nonempty). Restrict `G` to `{v : V // v ≠ v_drop}`, which has cardinality `2 * n - 3 = 2 * (n - 2) + 1`!
   Apply `exists_universal_matching_set` with `s = n - 2` to get `R` (`R.card = n - 2`).
   Embed `D.induce C₀` into `G.induce R` via `f₀ : D.induce C₀ ↪g G.induce R`!
   For each `r ∈ R`, if `r = f₀ c` for some (unique!) `c ∈ C₀` that is adjacent to some (unique!) `l ∉ C₀`, set `σ r := true` if `D.Adj c l` and `false` if `D.Adj l c` (and `true` otherwise).
   Apply `R`'s universal matching property for `σ` to get `g`, map `c ∈ C₀` to `f₀ c ∈ R` and `l ∉ C₀` (with neighbor `c ∈ C₀`) to `g (f₀ c) ∉ R`! Verify injectivity and adjacency preservation (`Embeds D G`)!

Also derive a clean corollary `embeds_of_distinct_leaf_parents_core_bound` specialized to `D : Digraph W` (`IsOrientedTree D`, `Fintype.card W = n`, `3 ≤ n`) when `L₀ ⊆ leaves(D)` (`2 ≤ (Finset.univ \ L₀).card`, distinct parents in `Finset.univ \ L₀`) and `D.induce (Finset.univ \ L₀)` embeds in every `(n - 2)`-tournament!

Verify that `MatchingParity.lean` compiles with exit code 0, zero warnings, zero `sorry`, zero `axiom`. Summarize the theorem names and line count when done.
