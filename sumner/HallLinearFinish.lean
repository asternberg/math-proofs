import HallLinearIngredients

/-!
# Attaching leaves after pinning a majority of signs

Hall's theorem attaches the leaves if the core images provide enough candidates for one
direction. A small number of stronger directional neighborhoods handles smaller deficits.
-/

namespace SumnerHallConnector

open Finset Digraph

/-- Strong candidate lists at the anchors and moderately large lists throughout one sign
class suffice for a matching. Each list omits its parent image among the used vertices. -/
theorem exists_pendant_matching_of_majority {L V : Type*} [Fintype L] [DecidableEq V]
    (used : Finset V) (parentImage : L → V) (candidate : L → Finset V)
    (anchors minority : Finset L) {a j : ℕ} (hSize : 2 * a ≤ Fintype.card L)
    (hMinority : 2 * minority.card ≤ Fintype.card L) (hAnchors : j ≤ anchors.card)
    (hParentUsed : ∀ l, parentImage l ∈ used)
    (hParentOmitted : ∀ l, parentImage l ∉ candidate l)
    (hSemi : ∀ l, used.card - 1 + (Fintype.card L - a) ≤ (candidate l).card)
    (hGood : ∀ l ∉ minority,
      used.card - 1 + (Fintype.card L - j) ≤ (candidate l).card)
    (hStrong : ∀ l ∈ anchors, used.card - 1 + Fintype.card L ≤ (candidate l).card) :
    ∃ g : L → V, Function.Injective g ∧ ∀ l, g l ∈ candidate l ∧ g l ∉ used := by
  classical
  let choices (l : L) := candidate l \ used
  have hLoss (l : L) : (candidate l).card ≤ (choices l).card + (used.card - 1) := by
    have hsplit : (choices l).card + ((candidate l) ∩ used).card = (candidate l).card :=
      Finset.card_sdiff_add_card_inter (candidate l) used
    have hsub : candidate l ∩ used ⊆ used.erase (parentImage l) := by
      intro v hv
      have ⟨hvc, hvu⟩ := Finset.mem_inter.mp hv
      refine Finset.mem_erase.mpr ⟨?_, hvu⟩
      rintro rfl
      exact hParentOmitted l hvc
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (hParentUsed l)] at hcard
    omega
  have hHall : ∀ S : Finset L, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hViol
    have hScard := Finset.card_le_univ S
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hlt (l : L) (hl : l ∈ S) : (choices l).card < S.card :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl)) hViol
    obtain ⟨l, hl⟩ := hSne
    have hlarge : Fintype.card L - a < S.card := by
      have := hSemi l
      have := hLoss l
      have := hlt l hl
      omega
    have hdisj : Disjoint S anchors := by
      refine Finset.disjoint_left.mpr ?_
      intro u hu ha
      have := hStrong u ha
      have := hLoss u
      have := hlt u hu
      omega
    have hsmall : S.card ≤ Fintype.card L - j := by
      have ht := Finset.card_le_univ (S ∪ anchors)
      rw [Finset.card_union_of_disjoint hdisj] at ht
      omega
    have hsub : S ⊆ minority := by
      intro u hu
      by_contra! hn
      have := hGood u hn
      have := hLoss u
      have := hlt u hu
      omega
    have := Finset.card_le_card hsub
    omega
  obtain ⟨g, hInj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  exact ⟨g, hInj, fun l => Finset.mem_sdiff.mp (hg l)⟩

end SumnerHallConnector
