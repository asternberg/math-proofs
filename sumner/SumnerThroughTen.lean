import AnalyticOrderTen
import HallDeficitBandComplete
import SumnerFewLeaves
import SumnerHeartFour

/-!
# Sumner's conjecture through order ten

The proof combines the initial tournament and tree reductions of iskamag, the
formalized few-leaf and four-vertex-heart cases, and the balanced and unbalanced
tournament arguments in this directory. Strong induction supplies all smaller
embedding statements used by the tournament reduction and the order-ten argument.
-/

namespace SumnerOrderTen

open Digraph SumnerUniversalTournamentConjecture Finset

open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
  (sumner_n_eq_2 twoStrong_reduction embeds_internal_le_three
    card_leaves_ge_two embeds_bi_arborescence)
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1
  (hasHeart4_of_internal_eq_four embeds_heart_three)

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
    by_cases hn2 : n = 2
    · subst hn2
      exact sumner_n_eq_2 D hW hD G hV hG
    have hn3 : 3 ≤ n := by omega
    have smaller : SumnerLowDegree.lowdeg_IH n :=
      fun m hm2 hmn => ih m hmn hm2 (hmn.le.trans hn10)
    by_cases hstrong : ∀ S : Finset V, S.card ≤ 1 → ∀ A : Finset V,
        Disjoint S A → A.Nonempty → S ∪ A ≠ univ →
        ∃ a ∈ A, ∃ b, b ∉ S ∧ b ∉ A ∧ G.Adj b a
    swap
    · push Not at hstrong
      exact twoStrong_reduction hn3 smaller D hW hD G hV hG hstrong

    let L := univ.filter (fun w : W => #{z | D.Adj w z ∨ D.Adj z w} = 1)
    by_cases hsmall : n - L.card ≤ 3
    · exact embeds_internal_le_three hn3 D hW hD G hV hG hstrong hsmall
    have hcore : 4 ≤ n - L.card := by omega
    have hLeaves : 2 ≤ L.card := card_leaves_ge_two hn D hW hD
    have hn6 : 6 ≤ n := by omega

    have hIn : ∀ v : V, ∃ w : V, G.Adj w v := by
      intro v
      have hproper : (∅ : Finset V) ∪ {v} ≠ univ := by
        intro heq
        have hc := congrArg Finset.card heq
        simp [hV] at hc
        omega
      obtain ⟨a, ha, b, _, _, hba⟩ :=
        hstrong ∅ (by simp) {v} (disjoint_empty_left _) (singleton_nonempty v) hproper
      exact ⟨b, (mem_singleton.mp ha) ▸ hba⟩
    have hOut : ∀ v : V, ∃ w : V, G.Adj v w := by
      intro v
      have hnonempty : (univ.erase v : Finset V).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem (mem_univ v), card_univ, hV]
        omega)
      have hproper : (∅ : Finset V) ∪ univ.erase v ≠ univ := by
        intro heq
        have hv : v ∈ (∅ : Finset V) ∪ univ.erase v := by
          rw [heq]
          exact mem_univ v
        simp at hv
      obtain ⟨a, _, b, _, hb, hba⟩ :=
        hstrong ∅ (by simp) (univ.erase v) (disjoint_empty_left _) hnonempty hproper
      have hbv : b = v := by simpa using hb
      exact ⟨a, hbv ▸ hba⟩

    by_cases hfew : L.card ≤ 4
    · have hOutBound : ∀ v : V, #{u | G.Adj v u} ≤ 2 * n - 4 := by
        intro v
        obtain ⟨w, hw⟩ := hIn v
        have hpos : 0 < #{u | G.Adj u v} := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
        have hsum := SumnerLowDegree.out_add_in hG v
        omega
      have hInBound : ∀ v : V, #{u | G.Adj u v} ≤ 2 * n - 4 := by
        intro v
        obtain ⟨w, hw⟩ := hOut v
        have hpos : 0 < #{u | G.Adj v u} := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
        have hsum := SumnerLowDegree.out_add_in hG v
        omega
      exact ProofWork.DrossHavet.embeds_R1_H1 hn6 D hW hD G hV hG hOutBound hInBound hcore
        (Or.inl hfew)

    have hmany : 4 < L.card := by omega
    by_cases hband : ∀ v : V, n ≤ #{u | G.Adj v u} + 4 ∧ #{u | G.Adj v u} ≤ n + 1
    · exact SumnerHallMaster.embeds_band_alpha_three_all (by omega) D hW hD G hV hG
        hband hmany (le_trans (by norm_num : 2 ≤ 4) hcore)
    by_cases hfour : n - L.card = 4
    · obtain ⟨u, hu, hparent, A, hdisjoint, hA, hB, hcross⟩ :=
        hasHeart4_of_internal_eq_four hn6 D hW hD hfour
      exact ProofWork.HeartFourStep.embeds_heart_four D hW hD G hV hG hIn hOut
        (embeds_heart_three (by omega) D hW hD G hV hG hcore) u hu hparent A hdisjoint
        hA hB hcross

    have hcore5 : 5 ≤ n - L.card := by omega
    have hn_eq : n = 10 := by omega
    by_cases hparentIn : ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1
    · obtain ⟨r, hr⟩ := hparentIn
      refine embeds_bi_arborescence hn D hW hD G hV hG
        ⟨r, univ.erase r, by simp, fun w hw => hr w (mem_erase.mp hw).1, ?_, ?_⟩
      · exact fun w hwr hw => (hw (mem_erase.mpr ⟨hwr, mem_univ w⟩)).elim
      · exact fun _ _ w hwr hw => (hw (mem_erase.mpr ⟨hwr, mem_univ w⟩)).elim
    by_cases hparentOut : ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj w z} = 1
    · obtain ⟨r, hr⟩ := hparentOut
      exact embeds_bi_arborescence hn D hW hD G hV hG
        ⟨r, ∅, by simp, by simp, fun w hwr _ => hr w hwr, by simp⟩

    subst hn_eq
    have houtside : ∃ v : V, #{u | G.Adj v u} < 6 ∨ 11 < #{u | G.Adj v u} := by
      push Not at hband
      obtain ⟨v, hv⟩ := hband
      exact ⟨v, by omega⟩
    exact embeds_order_ten_unbalanced hW hD hparentIn hparentOut hmany hcore5 smaller
      (by omega) hG houtside

/-- Every tournament on 18 vertices contains every oriented tree on 10 vertices. -/
theorem sumner_order_ten
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = 10) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 18) (hG : G.IsTournament) : Embeds D G :=
  sumner_through_ten 10 (by omega) le_rfl D hW hD G (by omega) hG

end SumnerOrderTen
