You are a Lean 4 formalization specialist working on Sumner's Universal Tournament Conjecture.
Read these reference files first to see the exact Lean 4.33.1 / Mathlib conventions and definitions used in this project:
- /Users/assafsternberg/code/.lean-env/formal-conjectures/FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean
- /Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.lean
- /Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.lean

Do NOT touch /Users/assafsternberg/code/open-math-agents. Instead, create a new Lean 4 file `/Users/assafsternberg/code/math-proofs/sumner/ArcSplit.lean` (starting with `import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture` and Mathlib imports, NO sorry, NO axiom, NO native_decide, NO double quotes) that formalizes and proves:
1. Self-contained helpers (`adj_ne_of_isOrientation`, `embeds_of_le_subdigraph`, `isTournament_induce`, `exists_orientedTree_of_acyclic`, `embeds_induced_forest_of_ih`, `embeds_chunks`).
2. `embeds_of_arc_split`: Let D be an oriented tree on n vertices, G a tournament on 2n-2 vertices, and assume the strong induction hypothesis `ih` for all 2 <= m < n. Suppose `u w : W` with `D.Adj u w` splits `W` into `S_u` (`u ∈ S_u`, `w ∉ S_u`, and for all `a ∈ S_u, b ∉ S_u`, `(D.Adj a b → a = u ∧ b = w) ∧ ¬ D.Adj b a`), and suppose `x y : V` with `G.Adj x y` and disjoint sets `U_x, U_y : Finset V` (with `x ∉ U_x`, `y ∉ U_y`, `x ∉ U_y`, `y ∉ U_x`, `Disjoint U_x U_y`) such that:
   - the chunks of `S_u.erase u` (encoded by `ρ_u : W → ℤ`, with `ρ_u z = 0` outside `S_u.erase u`, `< 0` for in-branches of `u`, `> 0` for out-branches of `u` inside `S_u`) pack into `U_x.filter (fun z => G.Adj z x)` and `U_x.filter (fun z => G.Adj x z)` using `embeds_chunks`, AND
   - the chunks of `S_uᶜ.erase w` (encoded by `ρ_w : W → ℤ`, with `ρ_w z = 0` outside `S_uᶜ.erase w`, `< 0` for in-branches of `w` inside `S_uᶜ`, `> 0` for out-branches of `w` inside `S_uᶜ`) pack into `U_y.filter (fun z => G.Adj z y)` and `U_y.filter (fun z => G.Adj y z)` using `embeds_chunks`!
   Prove that `Embeds D G` holds (mapping `u ↦ x`, `w ↦ y`, `S_u.erase u` via the `x`-side chunk map, and `S_uᶜ.erase w` via the `y`-side chunk map)!
3. Also prove a clean specialization `embeds_of_canonical_arc_split` where `U_x = univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ (G.Adj x z ∧ G.Adj z y) ∧ ...))` or where `M = univ.filter (fun z => G.Adj x z ∧ G.Adj z y)` is partitioned into `M_x ∪ M_y` (`Disjoint M_x M_y`), setting:
   - `U_x_in = univ.filter (fun z => z ≠ y ∧ G.Adj z x)`
   - `U_x_out = M_x` (subset of `N+(x) ∩ N-(y)`) or `M_x ∪ B_x` (where `B = univ.filter (fun z => G.Adj y z ∧ G.Adj z x)` is the back-arc triangle vertices!)
   Wait — notice that EVERY vertex `z ∉ {x, y}` is in one of 4 disjoint sets:
   - `A_in = {z | G.Adj z x ∧ G.Adj z y}` (beats both `x` and `y`)
   - `A_out = {z | G.Adj x z ∧ G.Adj y z}` (beaten by both `x` and `y`)
   - `M = {z | G.Adj x z ∧ G.Adj z y}` (`x -> z -> y`, transitive middle!)
   - `B = {z | G.Adj y z ∧ G.Adj z x}` (`y -> z -> x`, 3-cycle middle!)
   Notice `N-(x) \ {y} = A_in ∪ B`, `N+(x) \ {y} = A_out ∪ M`, `N-(y) \ {x} = A_in ∪ M`, `N+(y) \ {x} = A_out ∪ B`!
   So ANY partition of `A_in = A_in_x ∪ A_in_y`, `A_out = A_out_x ∪ A_out_y`, `M = M_x ∪ M_y` (where `M_x ⊆ N+(x)` and `M_y ⊆ N-(y)` BOTH work favorably!!), and `B = B_x ∪ B_y` (where `B_x ⊆ N-(x)` and `B_y ⊆ N+(y)` BOTH work favorably!!) gives disjoint `U_x` and `U_y`!!
   State and prove that `embeds_of_arc_split` handles ANY disjoint `U_x, U_y` avoiding `{x, y}`!

Compile and verify `/Users/assafsternberg/code/math-proofs/sumner/ArcSplit.lean` using:
`cd /Users/assafsternberg/code/.lean-env/formal-conjectures && ELAN_HOME=/Users/assafsternberg/code/.lean-env/elan XDG_CACHE_HOME=/Users/assafsternberg/code/.lean-env/cache PATH="/Users/assafsternberg/code/.lean-env/elan/bin:$PATH" lake env lean /Users/assafsternberg/code/math-proofs/sumner/ArcSplit.lean`
Iterate until it compiles with ZERO errors and ZERO sorrys, and print a clear summary of all proved theorems.
