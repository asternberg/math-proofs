import SumnerInductionStep

/-!
# Sumner's conjecture through order ten

The proof combines the initial tournament and tree reductions of iskamag, the
formalized few-leaf and four-vertex-heart cases, and the balanced and unbalanced
tournament arguments in this directory. Strong induction supplies all smaller
embedding statements used by the tournament reduction and the order-ten argument.
-/

namespace SumnerOrderTen

open Digraph SumnerUniversalTournamentConjecture Finset

/-- An oriented tree on `2 ≤ n ≤ 10` vertices embeds in every tournament on `2 * n - 2`
vertices. The statement uses the graph and embedding definitions of the unrestricted
Sumner conjecture. -/
theorem sumner_through_ten :
    ∀ (n : ℕ), 2 ≤ n → n ≤ 10 →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn10 W _ _ D _ hW hD V _ _ G _ hV hG
    have smaller : SumnerLowDegree.lowdeg_IH n :=
      fun m hm2 hmn => ih m hmn hm2 (hmn.le.trans hn10)
    apply SumnerInduction.reduce_to_unbalanced hn smaller hW hD hV hG
    intro noIn noOut hmany hcore outside
    have hn_eq : n = 10 := by omega
    subst hn_eq
    exact embeds_order_ten_unbalanced hW hD noIn noOut hmany hcore smaller (by omega) hG
      (by obtain ⟨v, hv⟩ := outside; exact ⟨v, by omega⟩)

/-- Every tournament on 18 vertices contains every oriented tree on 10 vertices. -/
theorem sumner_order_ten
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = 10) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 18) (hG : G.IsTournament) : Embeds D G :=
  sumner_through_ten 10 (by omega) le_rfl D hW hD G (by omega) hG

end SumnerOrderTen
