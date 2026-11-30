You are a Lean 4 formalization specialist working on Sumner's Universal Tournament Conjecture.
Read these files first:
- `/Users/assafsternberg/code/math-proofs/sumner/claude_math_strategy.md` (specifically Lemma 2, Lemma A2, Lemma A4, Theorem A6, and Corollary C1)
- `/Users/assafsternberg/code/math-proofs/sumner/ArcSplit.lean` (already compiled and sorry-free!)
- `/Users/assafsternberg/code/open-math-agents/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.lean`

Do NOT touch `/Users/assafsternberg/code/open-math-agents`.
Create a new Lean 4 file `/Users/assafsternberg/code/math-proofs/sumner/LandauAndNumericArcSplit.lean` (starting with `import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture` and Mathlib imports, NO sorry, NO axiom, NO native_decide, NO double quotes) that formalizes and proves:

1. **`landau_score_window` (Lemma 2 from `claude_math_strategy.md`)**:
   Let `G` be a tournament on `2 * n - 2` vertices (`3 ≤ n`) that is strongly connected, i.e.,
   `∀ V1 : Finset V, V1.Nonempty → V1 ≠ Finset.univ → ∃ u ∈ V1, ∃ v ∉ V1, G.Adj u v` (note: in 2-strong tournaments with `S = ∅`, they have `∃ u ∈ V1, ∃ v ∉ V1, G.Adj v u`, which is equivalent by taking `V1ᶜ`!).
   Let `lo hi : ℕ` satisfy `lo ≤ hi`, `lo ≤ n - 1`, `n - 2 ≤ hi`, and `n - 3 ≤ hi - lo` (i.e. `lo + n ≤ hi + 3`).
   Prove that `∃ v : V, lo ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ hi`!
   (Also prove the non-strong version when `lo + n ≤ hi + 2`, i.e. `n - 2 ≤ hi - lo`.)

2. **`exists_disjoint_arc_regions_of_numeric` (Lemma A2 — Numeric Hall on the 4 arc classes)**:
   Given a tournament `G` on `2 * n - 2` vertices and an arc `x → y` (`G.Adj x y`), let
   - `s = #{z | G.Adj x z}`, `t = #{z | G.Adj y z}`,
   - `c = #{z | G.Adj y z ∧ G.Adj z x}` (number of 3-cycles through `x → y`),
   and let `φ1 φ2 φ3 φ4 : ℕ` satisfy `φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4`,
   - (S): `φ1 + 1 ≤ s`, `s + φ2 ≤ 2 * n - 3`, `φ3 ≤ t`, `t + φ4 ≤ 2 * n - 4`,
   - (P): `φ1 + φ3 + 1 ≤ s + c`, `φ2 + φ4 + t ≤ 2 * n - 4 + c`, `c + φ1 + φ4 ≤ 2 * n - 4`, `c + s + φ2 + φ3 ≤ 2 * n - 3 + t`.
   Prove using `Finset.all_card_le_biUnion_card_iff_exists_injective` (Hall's Marriage Theorem on `Fin φ1 ⊕ Fin φ2 ⊕ Fin φ3 ⊕ Fin φ4` into `Finset.univ \ {x, y}`) that there exist pairwise disjoint sets `R1 R2 R3 R4 : Finset V` avoiding `x` and `y` such that:
   - `#R1 = φ1` and `∀ z ∈ R1, G.Adj x z`,
   - `#R2 = φ2` and `∀ z ∈ R2, G.Adj z x`,
   - `#R3 = φ3` and `∀ z ∈ R3, G.Adj y z`,
   - `#R4 = φ4` and `∀ z ∈ R4, G.Adj z y`!
   (Note: then setting `U_x = R1 ∪ R2` and `U_y = R3 ∪ R4` directly feeds `embeds_of_arc_split`!)

3. **`sum_three_cycles_arc_identity` / `exists_arc_few_three_cycles` (Lemma A4)**:
   Prove that in any tournament `G` on `N = 2 * n - 2` vertices (`2 ≤ n`),
   there exists an arc `x y : V` with `G.Adj x y` and `#{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2`!
   (Hint: double-count directed 3-cycles vs transitive triples, or relate `∑_{x} ∑_{y ∈ N+(x)} c(x, y)` to `∑_{x} (∑_{y ∈ N+(x)} d+(y) - d+(x)*(d+(x)-1)/2)` = `(∑_v d+(v) * d-(v) - ∑_v d+(v)*(d+(v)-1)/2)`! Notice for every `v`, `d+(v) + d-(v) = 2n - 3`, and `2 * d+(v) * d-(v) - d+(v)*(d+(v)-1) = d+(v)*(4n - 5 - 3*d+(v))`! Check the exact integer identity:
   Each unordered triple `{a, b, c}` has score sum `3` inside `{a,b,c}`; it is transitive iff one vertex has out-degree 2 (count = `∑_v d+(v)*(d+(v)-1)/2`), else it is a cyclic 3-set contributing 3 directed arcs each counted once in `∑_{x->y} c(x, y)`! Even simpler algebraic identity without `Finset.powersetCard 3`:
   `∑_x ∑_{y : G.Adj x y} #{z | G.Adj y z ∧ G.Adj z x}`: for each ordered pair `(y, z)` with `G.Adj y z`, the number of `x` with `G.Adj x y ∧ G.Adj z x` is at most... wait: by Lemma A5,
   `∑_{x} ∑_{y : G.Adj x y} #{z | G.Adj y z ∧ G.Adj z x} = ∑_y d-(y) * d+(y) - ∑_x d+(x)*(d+(x)-1)`? Let's check on `N = 3` cycle: `∑ d- d+ = 3*1 = 3`, `∑ d+(d+-1) = 0`, `∑ c(x,y) = 3`! Wait: check transitive 3-tournament (`d+ = 2, 1, 0`, `d- = 0, 1, 2`): `∑ d- d+ = 0 + 1 + 0 = 1`, `∑ d+(d+-1)/2 = 1 + 0 + 0 = 1`, so `∑_{x->y} c(x,y) = (∑_v d+(v) * d-(v) - ∑_v d+(v)*(d+(v)-1)/2)`? Wait: on 3-cycle, `3 - 0 = 3`; on transitive 3-tournament, `1 - 1 = 0`! Wait: test `N = 4` transitive (`d+ = 3,2,1,0`, `d- = 0,1,2,3`): `∑ d+ d- = 0 + 2 + 2 + 0 = 4`, `∑ d+(d+-1)/2 = 3 + 1 + 0 + 0 = 4`, `4 - 4 = 0`!! IT IS AN EXACT IDENTITY FOR EVERY TOURNAMENT:
   `2 * ∑_x ∑_{y : G.Adj x y} #{z | G.Adj y z ∧ G.Adj z x} = 2 * ∑_v d+(v) * d-(v) - ∑_v d+(v) * (d+(v) - 1)`!!
   Let's verify WHY: `∑_{y ∈ N+(x)} d+(y)` counts `(x, y, z)` with `x -> y` and `y -> z`. For each such `(x, y, z)`, since `x ≠ z` (irreflexivity if `x = z` fails `G.Adj x y ∧ G.Adj y x`), EITHER `x -> z` (transitive triple `(x, y, z)`, counted once per pair `{y, z} ⊆ N+(x)`, so `d+(x)*(d+(x)-1)/2` per `x`!) OR `z -> x` (3-cycle `x -> y -> z -> x`, counted in `c(x, y)`!)! And `∑_x ∑_{y ∈ N+(x)} d+(y) = ∑_y d-(y) * d+(y)` by `Finset.sum_comm`!!
   THAT PROOF IS 20 LINES OF PURE `Finset.sum` ALGEBRA — ZERO `powersetCard` NEEDED!!
   And since `d+(v) + d-(v) = 2n - 3` (odd!), writing `d+(v) ≤ n - 2` or `d+(v) ≥ n - 1` gives `d+(v)*d-(v) ≤ (n-1)*(n-2)` and `∑ d+(v) = (n-1)*(2n-3)`!)

Compile `/Users/assafsternberg/code/math-proofs/sumner/LandauAndNumericArcSplit.lean` using:
`cd /Users/assafsternberg/code/.lean-env/formal-conjectures && ELAN_HOME=/Users/assafsternberg/code/.lean-env/elan XDG_CACHE_HOME=/Users/assafsternberg/code/.lean-env/cache PATH="/Users/assafsternberg/code/.lean-env/elan/bin:$PATH" lake env lean /Users/assafsternberg/code/math-proofs/sumner/LandauAndNumericArcSplit.lean`
Iterate until it compiles with ZERO errors and ZERO sorrys, and summarize all proved theorems.
