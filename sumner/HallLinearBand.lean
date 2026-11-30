import HallLinearFinish
import HallLinearGreedy
import HallLinearHost
import HallLinearSeed
import HallLinearTree

/-!
# A linear semidegree band for Sumner's conjecture

The score estimate, weighted tree walk, formal Dross–Havet forest bound and Hall
completion together give an explicit all-orders band.
-/

namespace SumnerHallConnector

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

set_option maxHeartbeats 1200000 in
/-- The linear bound for oriented trees whose leaf count is at least one third of their order. -/
theorem embeds_of_linear_dense_leaf_band {n a : ℕ} (ha : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                   n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk : 96 * a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hfewCore : n ≤ 3 * (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  let L : Set W := {w | T.degree w = 1}
  let C : Set W := {w | T.degree w ≠ 1}
  let m := Fintype.card C
  let k := Fintype.card L
  have hDeg (w : W) : T.degree w = (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨SumnerHallMaster.adj_or_rev_orient hO, fun hz =>
      hz.elim (hO.1 w z) (fun h => (hO.1 z w h).symm)⟩
  have hkEq : k = (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card :=
    Fintype.card_of_subtype _ (fun w => by simp [L, hDeg w])
  have hmEq : m = n - k := by
    change Fintype.card {w : W // ¬ T.degree w = 1} = n - Fintype.card {w : W // T.degree w = 1}
    rw [Fintype.card_subtype_compl, hW]
  rw [← hkEq] at hk hfewCore
  have hkLe : k ≤ n := by rw [hkEq, ← hW]; exact Finset.card_le_univ _
  have hmn : m + k = n := by omega
  have hC : Nonempty C := by
    by_contra hNone
    have hdegrees (w : W) : T.degree w = 1 := by
      by_contra hdegree
      exact hNone ⟨⟨w, hdegree⟩⟩
    have hsum := T.sum_degrees_eq_twice_card_edges
    simp only [hdegrees, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one, hW] at hsum
    have hEdge := hT.card_edgeFinset
    rw [hW] at hEdge
    omega
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr hC
  let c₀ : C := Classical.choice hC
  have hCT := SumnerHallMaster.core_isTree T hT hC
  choose parent hparent using SumnerHallMaster.leaf_parent_exists T hT hC
  let Dc : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
  have hCO : Dc.IsOrientation (T.induce C) :=
    ⟨fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  let leafSign (l : L) := decide (D.Adj (parent l).val l.val)
  let plus : Finset L := Finset.univ.filter (fun l => leafSign l = true)
  let major : Bool := if 2 * plus.card ≤ k then false else true
  let majority : Finset L := Finset.univ.filter (fun l => leafSign l = major)
  let minority : Finset L := Finset.univ.filter (fun l => leafSign l ≠ major)
  have hCounts : majority.card + minority.card = k := by
    rw [show k = (Finset.univ : Finset L).card by simp [k]]
    exact Finset.card_filter_add_card_filter_not (fun l : L => leafSign l = major)
  have hMajor : k ≤ 2 * majority.card := by
    by_cases he : 2 * plus.card ≤ k
    · have hEq : minority = plus := by ext l; simp [minority, major, plus, he]
      rw [hEq] at hCounts
      omega
    · have hEq : majority = plus := by ext l; simp [majority, major, plus, he]
      rw [hEq]
      omega
  have hMinor : 2 * minority.card ≤ k := by omega
  obtain ⟨setup⟩ := exists_linear_host_setup G hG hV hmn hm (by omega) ha hk hSemi
  let weight (u : C) := (majority.filter (fun l => parent l = u)).card
  have hWeightSum : ∑ u : C, weight u = majority.card := by
    have hsum := Finset.sum_card_fiberwise_eq_card_filter majority (Finset.univ : Finset C) parent
    simpa only [Finset.mem_univ, Finset.filter_true] using hsum
  obtain ⟨S, hST, hSq, hSweight⟩ := exists_connected_set_with_weight (T.induce C) hCT c₀ weight
    (threshold := setup.threshold) setup.windowPositive setup.blocksPositive setup.coversWalk (by
      rw [hWeightSum]
      have := setup.weightCapacity
      omega)
  let H := highScore G n major
  let Ds : Digraph S := ⟨fun x y => Dc.Adj x.val y.val⟩
  let Gs : Digraph H := ⟨fun x y => G.Adj x.val y.val⟩
  have hSNonempty : Nonempty S := hST.connected.nonempty
  have hSO : Ds.IsOrientation ((T.induce C).induce (S : Set C)) :=
    ⟨fun _ _ h => hCO.1 _ _ h, fun _ _ h => hCO.2 _ _ h⟩
  have hSeedCapacity : 3 * Fintype.card S ≤ Fintype.card H := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact (Nat.mul_le_mul_left 3 hSq).trans (setup.highCapacity major)
  obtain ⟨seed, hSeedInj⟩ := embeds_acyclic_orientation_of_three_mul Ds hST.isAcyclic hSO Gs
    (OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1.isTournament_induce hG H) hSeedCapacity
  obtain ⟨s₀⟩ := hSNonempty
  let initial (u : C) : V := if hu : u ∈ S then (seed ⟨u, hu⟩).val else (seed s₀).val
  have hInitial (u : C) (hu : u ∈ S) : initial u = (seed ⟨u, hu⟩).val := dif_pos hu
  have hInitialInj : Set.InjOn initial (S : Set C) := by
    intro x hx y hy hxy
    rw [hInitial x hx, hInitial y hy] at hxy
    exact congrArg Subtype.val (hSeedInj (Subtype.ext hxy))
  have hInitialArc : ∀ x ∈ S, ∀ y ∈ S, Dc.Adj x y → G.Adj (initial x) (initial y) := by
    intro x hx y hy hxy
    rw [hInitial x hx, hInitial y hy]
    exact seed.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  let allowed : Finset V := Finset.univ \ setup.excluded
  have hAllowed (v : V) : m - 1 ≤ (allowed.filter (G.Adj v)).card ∧
      m - 1 ≤ (allowed.filter (fun u => G.Adj u v)).card := by
    constructor
    · have h := setup.allowedDegree v true
      have heq : directionalNeighbors G true v \ setup.excluded = allowed.filter (G.Adj v) := by
        ext z
        simp [directionalNeighbors, allowed, and_comm]
      simpa only [heq] using h
    · have h := setup.allowedDegree v false
      have heq : directionalNeighbors G false v \ setup.excluded = allowed.filter (fun u => G.Adj u v) := by
        ext z
        simp [directionalNeighbors, allowed, and_comm]
      simpa only [heq] using h
  obtain ⟨g, hgInj, hgArc, hgInitial, hgOther⟩ := extend_connected_embedding Dc hCT hCO G hG
    allowed hAllowed S hST.connected initial hInitialInj hInitialArc
  have hgHigh (u : C) (hu : u ∈ S) : n - 1 ≤ (directionalNeighbors G major (g u)).card := by
    have hmem := (seed ⟨u, hu⟩).property
    change (seed ⟨u, hu⟩).val ∈ highScore G n major at hmem
    rw [← hInitial u hu, ← hgInitial u hu] at hmem
    have hscore := (Finset.mem_filter.mp hmem).2
    omega
  let anchored := majority.filter (fun l => parent l ∈ S)
  have hAnchored : setup.threshold ≤ anchored.card := by
    have hs := Finset.sum_card_fiberwise_eq_card_filter majority S parent
    exact hSweight.trans_eq hs
  let used : Finset V := Finset.univ.image g
  have hUsed : used.card = m := by
    rw [Finset.card_image_of_injective _ hgInj, Finset.card_univ]
  let candidates (l : L) := directionalNeighbors G (leafSign l) (g (parent l))
  have hSeen (l : L) : g (parent l) ∈ used := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmSemi (l : L) : used.card - 1 + (Fintype.card L - a) ≤ (candidates l).card := by
    rw [hUsed]
    have hs : n - 1 - a ≤ (candidates l).card := by
      rcases h : leafSign l with _ | _
      · simpa [candidates, h, directionalNeighbors] using (hSemi (g (parent l))).2
      · simpa [candidates, h, directionalNeighbors] using (hSemi (g (parent l))).1
    change m - 1 + (k - a) ≤ _
    omega
  have hOmit (l : L) : g (parent l) ∉ candidates l := by
    rcases h : leafSign l with _ | _ <;> simp [candidates, h, directionalNeighbors, hG.1]
  have hGood (l : L) (hl : l ∉ minority) :
      used.card - 1 + (Fintype.card L - setup.threshold) ≤ (candidates l).card := by
    have hSign : leafSign l = major := by simpa [minority] using hl
    have hScore : n - 1 - setup.threshold ≤ (candidates l).card := by
      by_cases hs : parent l ∈ S
      · exact (Nat.sub_le _ _).trans (by simpa [candidates, hSign] using hgHigh (parent l) hs)
      · have hav := (Finset.mem_sdiff.mp (hgOther (parent l) hs)).2
        exact setup.goodScores _ hav _
    rw [hUsed]
    have := setup.thresholdLeLeaf
    change m - 1 + (k - setup.threshold) ≤ _
    omega
  have hStrong (l : L) (hl : l ∈ anchored) :
      used.card - 1 + Fintype.card L ≤ (candidates l).card := by
    have hP := (Finset.mem_filter.mp hl).2
    have hSign := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    have hs : n - 1 ≤ (candidates l).card := by simpa [candidates, hSign] using hgHigh (parent l) hP
    rw [hUsed]
    change m - 1 + k ≤ _
    omega
  have hTwoA : 2 * a ≤ Fintype.card L := by
    change 2 * a ≤ k
    omega
  obtain ⟨leafMap, hLeafInj, hLeaf⟩ := exists_pendant_matching_of_majority used (fun l => g (parent l))
    candidates anchored minority hTwoA hMinor hAnchored hSeen hOmit hmSemi hGood hStrong
  have hLeafOut (l : L) (hl : D.Adj (parent l).val l.val) : G.Adj (g (parent l)) (leafMap l) := by
    have hs : leafSign l = true := by simp [leafSign, hl]
    simpa [candidates, hs, directionalNeighbors] using (hLeaf l).1
  have hLeafIn (l : L) (hl : D.Adj l.val (parent l).val) : G.Adj (leafMap l) (g (parent l)) := by
    have hno := (hO.2 _ _ (hparent l)).mp hl
    have hs : leafSign l = false := by simp [leafSign, hno]
    simpa [candidates, hs, directionalNeighbors] using (hLeaf l).1
  let map (w : W) : V := if hw : T.degree w = 1 then leafMap ⟨w, hw⟩ else g ⟨w, hw⟩
  refine ⟨⟨map, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (SumnerHallMaster.no_adjacent_leaves T hT hC (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
        (hO.1 _ _ hxy)).elim
    · let l : L := ⟨x, hx⟩
      have e := SumnerHallMaster.unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have ec : (⟨y, hy⟩ : C) = parent l := Subtype.ext e
      have hi : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [map, hx, hy, ↓reduceDIte, ec]
      exact hLeafIn l hi
    · let l : L := ⟨y, hy⟩
      have e := SumnerHallMaster.unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have ec : (⟨x, hx⟩ : C) = parent l := Subtype.ext e
      have ho : D.Adj (parent l).val l.val := e ▸ hxy
      simp only [map, hx, hy, ↓reduceDIte, ec]
      exact hLeafOut l ho
    · simp only [map, hx, hy, ↓reduceDIte]
      exact hgArc ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · intro x y hxy
    change map x = map y at hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [map, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (hLeafInj hxy)
    · simp only [map, hx, hy, ↓reduceDIte] at hxy
      exact ((hLeaf ⟨x, hx⟩).2 (hxy ▸ Finset.mem_image_of_mem g (Finset.mem_univ (⟨y, hy⟩ : C)))).elim
    · simp only [map, hx, hy, ↓reduceDIte] at hxy
      exact ((hLeaf ⟨y, hy⟩).2 (hxy.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ (⟨x, hx⟩ : C)))).elim
    · simp only [map, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (hgInj hxy)

/-- Oriented trees with at least `96 * a` leaves embed when the minimum semidegree is at
least `n - 1 - a`. The case with fewer than one third leaves uses the few-leaf theorem. -/
theorem embeds_of_linear_leaf_band {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                   n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk : 96 * a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  let k := (Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card
  by_cases hFew : 3 * k ≤ n + 3
  · exact ProofWork.DrossHavet.embeds_dross_havet_3k_le_n_add_3 hn D hW hD G hV hG hFew
  · exact embeds_of_linear_dense_leaf_band ha D hW hD G hV hG hSemi hk
      (show n ≤ 3 * k by omega)

/-- The few-leaf case and the linear Hall band together permit a semidegree deficit of
`(n + 3) / 288` for every oriented tree. -/
theorem embeds_of_linear_semidegree_band {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a)
    (hBand : 288 * a ≤ n + 3)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                   n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card) :
    Embeds D G := by
  let k := (Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card
  by_cases hFew : 3 * k ≤ n + 3
  · exact ProofWork.DrossHavet.embeds_dross_havet_3k_le_n_add_3 hn D hW hD G hV hG hFew
  · exact embeds_of_linear_dense_leaf_band ha D hW hD G hV hG hSemi
      (show 96 * a ≤ k by omega) (show n ≤ 3 * k by omega)

end SumnerHallConnector
