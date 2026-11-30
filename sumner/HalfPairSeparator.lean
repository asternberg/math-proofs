import LowDegreeAndRootSplit

/-! Packing an outward-closed cut of the tree across an arbitrary complete pair of host sets. -/

namespace SumnerHalfPair

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

/-- Label zero is the ideal. Positive labels are separate components (or unions of components);
the large host side needs only half its full order. -/
theorem embeds_of_half_pair_ideal {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2*m-2 → G.IsTournament → Embeds D G)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) (A B : Finset V)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : n-1 ≤ B.card)
    (κ : W → ℕ) (I : Finset W) (hI : ∀ w, κ w = 0 ↔ w ∈ I)
    (hIpos : 0 < I.card) (hIlt : I.card < n)
    (hApos : 0 < A.card) (hA : 2*I.card-2 ≤ A.card)
    (hdir : ∀ ⦃x y⦄, D.Adj x y → y ∈ I → x ∈ I)
    (hsame : ∀ x y, D.Adj x y → 0 < κ x → 0 < κ y → κ x = κ y)
    (hsmall : ∀ i, 0 < i → (univ.filter (fun w => κ w = i)).card ≤ I.card+1) :
    Embeds D G := by
  classical
  obtain ⟨t, ht⟩ := card_pos.mp hIpos
  obtain ⟨v, hv⟩ := card_pos.mp hApos
  obtain ⟨f₀, hf₀⟩ := SumnerLowDegree.embeds_induced_forest_of_ih ih hD hIpos hIlt hG hApos hA
  have cap (i : ℕ) (hi : 0 < i) :
      (univ.filter (fun w => 0 < κ w ∧ κ w < i)).card +
          2*(univ.filter (fun w => κ w = i)).card ≤ B.card+2 ∧
      (univ.filter (fun w => 0 < κ w ∧ κ w ≤ i)).card ≤ B.card := by
    let P := univ.filter (fun w => 0 < κ w ∧ κ w < i)
    let Q := univ.filter (fun w => κ w = i)
    let E := univ.filter (fun w => 0 < κ w ∧ κ w ≤ i)
    have eq : P ∪ Q = E := by ext w; simp [P,Q,E]; omega
    have hd : Disjoint P Q := by
      refine disjoint_left.mpr (fun x hx hy => ?_)
      have h1 := (mem_filter.mp hx).2.2
      have h2 := (mem_filter.mp hy).2
      omega
    have sub : E ⊆ univ \ I := by
      intro w hw
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => (Nat.ne_of_gt (mem_filter.mp hw).2.1) ((hI w).mpr h)⟩
    have he := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hW] at he
    have hc : P.card + Q.card = E.card := by rw [← card_union_of_disjoint hd, eq]
    have hq : Q.card ≤ I.card+1 := hsmall i hi
    change P.card+2*Q.card ≤ B.card+2 ∧ E.card ≤ B.card
    omega
  let M := ∑ w : W, κ w
  have hM (w : W) : κ w ≤ M := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
  obtain ⟨f₁, hfB, hf1inj, hf1arc⟩ := SumnerLowDegree.embeds_chunks ih hW hD hG v B κ t
    ((hI t).mpr ht) hsame cap M
  have hpos {w : W} (h : w ∉ I) : 0 < κ w := Nat.pos_of_ne_zero (fun e => h ((hI w).mp e))
  let f (w : W) : V := if hw : w ∈ I then (f₀ ⟨w, hw⟩).val else f₁ w
  have fin (w : W) (h : w ∈ I) : f w = (f₀ ⟨w,h⟩).val := by simp [f,h]
  have fout (w : W) (h : w ∉ I) : f w = f₁ w := by simp [f,h]
  have sep {w x : W} (hw : w ∈ I) (hx : x ∉ I) : f w ≠ f x := by
    have h := hAB (f w) (by rw [fin w hw]; exact (f₀ _).property)
      (f x) (by rw [fout x hx]; exact hfB _ (hpos hx) (hM x))
    exact fun e => hG.1 _ (e ▸ h)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro x y xy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · rw [fin _ hx, fin _ hy]
      exact f₀.map_adj' (u := ⟨x,hx⟩) (v := ⟨y,hy⟩) xy
    · rw [fin _ hx, fout _ hy]
      exact hAB _ (f₀ _).property _ (hfB _ (hpos hy) (hM _))
    · exact (hx (hdir xy hy)).elim
    · rw [fout _ hx, fout _ hy]
      exact hf1arc _ _ (hpos hx) (hM x) (hpos hy) (hM y) xy
  · intro x y he
    change f x = f y at he
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · rw [fin _ hx, fin _ hy] at he
      exact congrArg Subtype.val (hf₀ (Subtype.ext he))
    · exact (sep hx hy he).elim
    · exact (sep hy hx he.symm).elim
    · rw [fout _ hx, fout _ hy] at he
      exact hf1inj _ _ (hpos hx) (hM x) (hpos hy) (hM y) he

end SumnerHalfPair
