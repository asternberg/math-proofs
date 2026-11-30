import SumnerThroughTen

/-! # Reduction of order eleven to the geometric centroid step -/
namespace SumnerOrderEleven
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture SumnerLowDegree

private lemma sum_outdeg_twenty {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (hV : Fintype.card V = 20) :
    ∑ v : V, #{u | G.Adj v u} = 190 := by
  have hsum : ∑ u : V, #{z | G.Adj u z} = ∑ z : V, #{u | G.Adj u z} := by
    simp only [card_filter]; exact sum_comm
  have htot : ∀ u : V, #{z | G.Adj u z} + #{z | G.Adj z u} = 19 := by
    intro u
    have := out_add_in hG u
    omega
  have hboth : ∑ u : V, #{z | G.Adj u z} + ∑ u : V, #{z | G.Adj z u} = 20 * 19 := by
    rw [← sum_add_distrib, sum_congr rfl (fun u _ => htot u), sum_const, card_univ, hV,
      smul_eq_mul]
  omega

/-- Geometric core of the order-eleven step: a low-score and a high-score vertex
with semidegrees at least four. -/
def ExtremeCase : Prop :=
  ∀ (_ih : SumnerLowDegree.lowdeg_IH 11)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj],
    Fintype.card W = 11 → IsOrientedTree D →
    ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj],
    Fintype.card V = 20 → G.IsTournament →
    (∀ t : W, #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4) →
    ∀ vlo vhi : V, (4 ≤ #{u | G.Adj vlo u} ∧ #{u | G.Adj vlo u} ≤ 6) →
      (11 ≤ #{u | G.Adj vhi u} ∧ #{u | G.Adj vhi u} ≤ 15) → Embeds D G

private theorem embeds_of_low_out_vertex (extremes : ExtremeCase)
    (ih : ∀ m, 2 ≤ m → m < 11 →
      ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
        Fintype.card W' = m → IsOrientedTree D' →
        ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
          Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = 11) (hD : IsOrientedTree D)
    (hL : 4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (hcore : 5 ≤ 11 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 20) (hG : G.IsTournament)
    (hdeg : ∀ v : V, 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 15)
    (vlo : V) (hlo : #{u | G.Adj vlo u} ≤ 6) : Embeds D G := by
  classical
  have hV' : Fintype.card V = 2 * 11 - 2 := by omega
  by_cases hDegreeFour : ∀ t : W, #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4
  · by_cases hTen : ∀ v : V, #{u | G.Adj v u} ≤ 10
    · -- Use the score sum to bound the number of exceptional vertices.
      have hsum := sum_outdeg_twenty hG hV
      have hpt : ∀ v : V, #{u | G.Adj v u} +
          2 * (if (#{u | G.Adj v u} ≠ 11 - 2 ∧ #{u | G.Adj v u} ≠ 11 - 1) then 1 else 0) +
          2 * (if v = vlo then 1 else 0) ≤ 10 := by
        intro v
        have hTenv := hTen v
        by_cases hP : (#{u | G.Adj v u} ≠ 11 - 2 ∧ #{u | G.Adj v u} ≠ 11 - 1)
        · by_cases hv : v = vlo
          · have hSix : #{u | G.Adj v u} ≤ 6 := hv ▸ hlo
            rw [if_pos hP, if_pos hv]; omega
          · rw [if_pos hP, if_neg hv]; omega
        · by_cases hv : v = vlo
          · exfalso; apply hP
            have hSix : #{u | G.Adj v u} ≤ 6 := hv ▸ hlo
            omega
          · rw [if_neg hP, if_neg hv]; omega
      have hle : ∑ v : V, (#{u | G.Adj v u} +
          2 * (if (#{u | G.Adj v u} ≠ 11 - 2 ∧ #{u | G.Adj v u} ≠ 11 - 1) then 1 else 0) +
          2 * (if v = vlo then 1 else 0)) ≤ ∑ _v : V, 10 := sum_le_sum (fun v _ => hpt v)
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, hV,
        smul_eq_mul, hsum] at hle
      have hBc : ∑ v : V, (if (#{u | G.Adj v u} ≠ 11 - 2 ∧ #{u | G.Adj v u} ≠ 11 - 1)
          then 1 else 0) = #{v | (#{u | G.Adj v u} ≠ 11 - 2 ∧ #{u | G.Adj v u} ≠ 11 - 1)} :=
        (card_filter _ _).symm
      have hvc : ∑ v : V, (if v = vlo then 1 else 0) = 1 := by simp
      rw [hBc, hvc] at hle
      exact SumnerFewExc.few_branch 11 D hW hD (by omega) G hV' hG (by omega)
    · push Not at hTen
      obtain ⟨vhi, hvhi⟩ := hTen
      exact extremes ih hW hD hV hG hDegreeFour vlo vhi ⟨(hdeg vlo).1, hlo⟩
        ⟨by omega, (hdeg vhi).2⟩
  · push Not at hDegreeFour
    obtain ⟨t, ht⟩ := hDegreeFour
    exact embeds_of_degree_ge_half (n := 11) (by norm_num) ih hW hD hV' hG t (by omega)

private theorem embeds_unbalanced (extremes : ExtremeCase)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = 11) (hD : IsOrientedTree D)
    (hnotIn : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1)
    (hnotOut : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj w z} = 1)
    (hL : 4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (hcore : 5 ≤ 11 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (ih : ∀ m, 2 ≤ m → m < 11 →
      ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
        Fintype.card W' = m → IsOrientedTree D' →
        ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
          Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 20) (hG : G.IsTournament)
    (hx : ∃ x : V, #{u | G.Adj x u} < 7 ∨ 12 < #{u | G.Adj x u}) : Embeds D G := by
  classical
  have hV' : Fintype.card V = 2 * 11 - 2 := by omega
  by_cases hlow : ∃ x : V, #{u | G.Adj u x} ≤ 3 ∨ #{u | G.Adj x u} ≤ 3
  · exact embeds_of_min_semidegree_le_three (n := 11) (by norm_num) ih hW hD hnotIn hnotOut
      hV' hG hlow
  · push Not at hlow
    have hdeg : ∀ v : V, 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 15 := by
      intro v
      have h1 := out_add_in hG v
      have h2 := hlow v
      omega
    obtain ⟨x, hx | hx⟩ := hx
    · exact embeds_of_low_out_vertex extremes ih hW hD hL hcore hV hG hdeg x (by omega)
    · obtain ⟨T, hT, hO⟩ := id hD
      let Dr : Digraph W := ⟨fun u v => D.Adj v u⟩
      let Gr : Digraph V := ⟨fun u v => G.Adj v u⟩
      let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
      let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
      apply lowdeg_embeds_rev
      have hGr : Gr.IsTournament := ⟨hG.1, fun u v h => hG.2 v u h.symm⟩
      have hDr : IsOrientedTree Dr :=
        ⟨T, hT, ⟨fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩⟩
      have hleaf : ∀ w : W, #{z | Dr.Adj w z ∨ Dr.Adj z w} = #{z | D.Adj w z ∨ D.Adj z w} := by
        intro w
        congr 1
        ext z
        simp only [mem_filter, mem_univ, true_and]
        exact or_comm
      have hLset : #{w | #{z | Dr.Adj w z ∨ Dr.Adj z w} = 1} =
          #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} := by
        congr 1
        ext w
        simp only [mem_filter, mem_univ, true_and]
        rw [hleaf w]
      refine embeds_of_low_out_vertex extremes ih hW hDr (by rw [hLset]; exact hL)
        (by rw [hLset]; exact hcore) hV hGr ?_ x ?_
      · intro v
        have h1 := out_add_in hG v
        have h2 := hlow v
        change 4 ≤ #{u | G.Adj u v} ∧ #{u | G.Adj u v} ≤ 15
        omega
      · have h1 := out_add_in hG x
        change #{u | G.Adj u x} ≤ 6
        omega


/-- With the geometric case in hand, all tree and host side conditions at order eleven are discharged. -/
theorem sumner_order_eleven_of_extremes (extremes : ExtremeCase)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = 11) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 20) (hG : G.IsTournament) : Embeds D G := by
  classical
  have ih : lowdeg_IH 11 := fun m hm lt => SumnerOrderTen.sumner_through_ten m hm (by omega)
  apply SumnerInduction.reduce_to_unbalanced (by decide : 2 ≤ 11) ih hW hD (by omega) hG
  intro noIn noOut leaves core outside
  apply embeds_unbalanced extremes hW hD noIn noOut leaves core ih hV hG
  obtain ⟨v, hv⟩ := outside
  exact ⟨v, by omega⟩

end SumnerOrderEleven
