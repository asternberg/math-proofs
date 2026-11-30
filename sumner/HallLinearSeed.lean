import SumnerFewLeaves

/-!
# The short components of the core

The formal Dross–Havet bound embeds a forest in a tournament with at least three times as
many vertices, by first extending the forest to a tree on its existing vertices.
-/

namespace SumnerHallConnector

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture

/-- The Dross–Havet bound for oriented trees gives a three-times-order forest bound. -/
theorem embeds_acyclic_orientation_of_three_mul
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (D : Digraph W) {T : SimpleGraph W} (hT : T.IsAcyclic) (hO : D.IsOrientation T)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.IsTournament)
    (hV : 3 * Fintype.card W ≤ Fintype.card V) : Embeds D G := by
  classical
  by_cases hn : 2 ≤ Fintype.card W
  · obtain ⟨D', hle, htree⟩ := OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1.exists_orientedTree_of_acyclic D hT hO
    have : DecidableRel D'.Adj := fun _ _ => Classical.propDecidable _
    apply OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1.embeds_of_le_subdigraph hle
    apply ProofWork.DrossHavet.embeds_dross_havet_three_halves hn D' rfl htree G hG
    have hcount := Finset.card_le_univ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D'.Adj w z ∨ D'.Adj z w)).card = 1))
    omega
  · have hn_pos : 0 < Fintype.card W := Fintype.card_pos
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨⟨fun _ => v, ?_⟩, ?_⟩
    · intro x y hxy
      exact ((T.ne_of_adj (hO.1 x y hxy)) (hsub.elim x y)).elim
    · intro x y _
      exact hsub.elim x y

end SumnerHallConnector
