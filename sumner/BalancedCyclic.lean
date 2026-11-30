import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import CyclicStarPacking
import CyclicTreeColor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

/-!
# Oriented trees in balanced cyclic compositions of tournaments

Match a largest tree color class to a largest tournament part. If that class is too large,
move pendant vertices into their parents' parts. Inside each part the new arcs form disjoint
stars with a common orientation.
-/

namespace SumnerBalancedCyclic

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture

private def cell {U : Type} [Fintype U] (c : U → Fin 3) (i : Fin 3) : Finset U :=
  univ.filter (fun v => c v = i)

@[simp] private lemma mem_cell {U : Type} [Fintype U] {c : U → Fin 3} {i : Fin 3} {v : U} :
    v ∈ cell c i ↔ c v = i := by simp [cell]

private lemma card_cells {U : Type} [Fintype U] (c : U → Fin 3) :
    #(cell c 0) + #(cell c 1) + #(cell c 2) = Fintype.card U := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset U) (univ : Finset (Fin 3)) c
  simpa [cell, Fin.sum_univ_three] using h

private lemma shifted_cell {U : Type} [Fintype U] (c : U → Fin 3) (j i : Fin 3) :
    cell (fun x => c x - j) i = cell c (i + j) := by
  ext x
  simp [sub_eq_iff_eq_add]

private lemma next_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private lemma color_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma eq_last_of_succ_zero (i : Fin 3) (h : i + 1 = 0) : i = 2 := by
  fin_cases i <;> revert h <;> decide

private lemma place_part
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsTournament) (g : V → Fin 3) (i : Fin 3) (fallback : V)
    (c : W → Fin 3) (M : Finset W) (p : W → W) (hp : ∀ w ∈ M, p w ∉ M)
    (hfit : #(cell c i \ M) ≤ #(cell g i) ∧
      #(cell c i \ M) + 2 * #(M.filter (fun w => c (p w) = i)) ≤ #(cell g i) + 1) :
    ∃ f : W → V,
      (∀ w, (if w ∈ M then c (p w) else c w) = i → g (f w) = i) ∧
      Set.InjOn f {w | (if w ∈ M then c (p w) else c w) = i} ∧
      ∀ w ∈ M, c (p w) = i →
        if i = 2 then G.Adj (f (p w)) (f w) else G.Adj (f w) (f (p w)) := by
  classical
  let C := cell c i \ M
  let L := M.filter (fun w => c (p w) = i)
  let H := cell g i
  let R : Digraph H := ⟨fun a b => G.Adj a.1 b.1⟩
  have hR : R.IsTournament :=
    ⟨fun a => hG.1 a.1, fun a b hab => hG.2 a.1 b.1 (fun h => hab (Subtype.ext h))⟩
  let parent : L → C := fun w =>
    ⟨p w.1, mem_sdiff.mpr
      ⟨mem_cell.mpr (mem_filter.mp w.2).2, hp w.1 (mem_filter.mp w.2).1⟩⟩
  have hc : Fintype.card C ≤ Fintype.card H := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hfit.1
  have ht : Fintype.card C + 2 * Fintype.card L ≤ Fintype.card H + 1 := by
    rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hfit.2
  obtain ⟨e, he, hedge⟩ := SumnerCyclic.pack_stars R hR parent (decide (i = 2)) hc ht
  let f : W → V := fun w =>
    if hl : w ∈ L then (e (.inr ⟨w, hl⟩)).1
    else if hc : w ∈ C then (e (.inl ⟨w, hc⟩)).1
    else fallback
  have leaf_mem : ∀ w ∈ M, c (p w) = i → w ∈ L :=
    fun w hw h => mem_filter.mpr ⟨hw, h⟩
  have center_mem : ∀ w, w ∉ M → c w = i → w ∈ C :=
    fun w hw h => mem_sdiff.mpr ⟨mem_cell.mpr h, hw⟩
  have leaf_not_mem : ∀ w, w ∉ M → w ∉ L :=
    fun w hw h => hw (mem_filter.mp h).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w hw
    by_cases h : w ∈ M
    · have hl := leaf_mem w h (by simpa [h] using hw)
      simpa [f, hl] using mem_cell.mp (e (.inr ⟨w, hl⟩)).2
    · have hL := leaf_not_mem w h
      have hc := center_mem w h (by simpa [h] using hw)
      simpa [f, hL, hc] using mem_cell.mp (e (.inl ⟨w, hc⟩)).2
  · intro a ha b hb hab
    change (if a ∈ M then c (p a) else c a) = i at ha
    change (if b ∈ M then c (p b) else c b) = i at hb
    by_cases ham : a ∈ M <;> by_cases hbm : b ∈ M
    · have hal := leaf_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hbl] using hab) :
        e (.inr ⟨a, hal⟩) = e (.inr ⟨b, hbl⟩))
      exact congrArg Subtype.val (Sum.inr.inj heq)
    · have hal := leaf_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_not_mem b hbm
      have hbc := center_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hbl, hbc] using hab) :
        e (.inr ⟨a, hal⟩) = e (.inl ⟨b, hbc⟩))
      cases heq
    · have hal := leaf_not_mem a ham
      have hac := center_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hac, hbl] using hab) :
        e (.inl ⟨a, hac⟩) = e (.inr ⟨b, hbl⟩))
      cases heq
    · have hal := leaf_not_mem a ham
      have hac := center_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_not_mem b hbm
      have hbc := center_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hac, hbl, hbc] using hab) :
        e (.inl ⟨a, hac⟩) = e (.inl ⟨b, hbc⟩))
      exact congrArg Subtype.val (Sum.inl.inj heq)
  · intro w hw hi
    have hwl := leaf_mem w hw hi
    have hpl := leaf_not_mem (p w) (hp w hw)
    have hpc := center_mem (p w) (hp w hw) hi
    by_cases h : i = 2
    · simpa [h, f, hwl, hpl, hpc, parent, R] using hedge ⟨w, hwl⟩
    · simpa [h, f, hwl, hpl, hpc, parent, R] using hedge ⟨w, hwl⟩

private theorem embeds_with_leaf_set_zero
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {T : SimpleGraph W} [DecidableRel T.Adj] (hO : D.IsOrientation T)
    {G : Digraph V} (hG : G.IsTournament) (fallback : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (M : Finset W) (hMsub : M ⊆ (cell c 0).filter (fun w => T.degree w = 1))
    (hroom : #(cell c 0 \ M) ≤ #(cell g 0))
    (hother : ∀ i, i ≠ 0 → #(cell c i) ≤ #(cell g i) ∧
      #(cell c i) + 2 * #M ≤ #(cell g i) + 1) : Embeds D G := by
  classical
  have hMc : ∀ w ∈ M, c w = 0 :=
    fun w hw => mem_cell.mp (mem_filter.mp (hMsub hw)).1
  have hMd : ∀ w ∈ M, T.degree w = 1 :=
    fun w hw => (mem_filter.mp (hMsub hw)).2
  have hp_ex : ∀ w ∈ M, ∃ p : W, T.Adj w p ∧ ∀ z, T.Adj w z → z = p := by
    intro w hw
    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hMd w hw)
  choose p' hp' using hp_ex
  let p (w : W) : W := if hw : w ∈ M then p' w hw else w
  have hp : ∀ w ∈ M, T.Adj w (p w) ∧ ∀ z, T.Adj w z → z = p w := by
    intro w hw
    simpa [p, hw] using hp' w hw
  have hp_color : ∀ w ∈ M, c (p w) ≠ 0 := by
    intro w hw h0
    have hwp := (hp w hw).1
    by_cases hd : D.Adj w (p w)
    · exact next_ne 0 (by simpa only [hMc w hw, h0] using (hc hd).symm)
    · have hd' : D.Adj (p w) w := by
        by_contra h
        exact hd ((hO.2 w (p w) hwp).mpr h)
      exact next_ne 0 (by simpa only [hMc w hw, h0] using (hc hd').symm)
  have hp_keep : ∀ w ∈ M, p w ∉ M := fun w hw h => hp_color w hw (hMc _ h)
  have hfit : ∀ i,
      #(cell c i \ M) ≤ #(cell g i) ∧
      #(cell c i \ M) + 2 * #(M.filter (fun w => c (p w) = i)) ≤ #(cell g i) + 1 := by
    intro i
    by_cases hi : i = 0
    · subst i
      have hz : M.filter (fun w => c (p w) = 0) = ∅ := by
        rw [filter_eq_empty_iff]
        intro w hw
        exact hp_color w hw
      rw [hz, card_empty]
      constructor <;> omega
    · have hcardC := card_le_card (sdiff_subset : cell c i \ M ⊆ cell c i)
      have hcardL := card_filter_le M (fun w => c (p w) = i)
      have hr := hother i hi
      constructor <;> omega
  choose F hFcolor hFinj hFarc using
    fun i => place_part hG g i fallback c M p hp_keep (hfit i)
  let c' : W → Fin 3 := fun w => if w ∈ M then c (p w) else c w
  let f : W → V := fun w => F (c' w) w
  have hf : ∀ w, g (f w) = c' w := fun w => hFcolor (c' w) w rfl
  have heq : ∀ i w, c' w = i → f w = F i w := fun i w h => by rw [show f w = F (c' w) w from rfl, h]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ M
    · have hb : b = p a := (hp a ha).2 b (hO.1 _ _ hab)
      subst b
      have hkeep := hp_keep a ha
      have h1 : c (p a) = 1 := by simpa only [hMc a ha, zero_add] using hc hab
      have ha' : c' a = 1 := by simp [c', ha, h1]
      have hb' : c' (p a) = 1 := by simp [c', hkeep, h1]
      rw [heq 1 a ha', heq 1 (p a) hb']
      simpa using hFarc 1 a ha h1
    · by_cases hb : b ∈ M
      · have haeq : a = p b := (hp b hb).2 a (hO.1 _ _ hab).symm
        subst a
        have hkeep := hp_keep b hb
        have h2 : c (p b) = 2 := eq_last_of_succ_zero _ ((hc hab).symm.trans (hMc b hb))
        have ha' : c' (p b) = 2 := by simp [c', hkeep, h2]
        have hb' : c' b = 2 := by simp [c', hb, h2]
        rw [heq 2 (p b) ha', heq 2 b hb']
        simpa using hFarc 2 b hb h2
      · apply hg
        rw [hf, hf]
        simpa [c', ha, hb] using hc hab
  · intro a b hab
    have hc' : c' a = c' b := (hf a).symm.trans ((congrArg g hab).trans (hf b))
    apply hFinj (c' b) hc' rfl
    rwa [← heq (c' b) a hc', ← heq (c' b) b rfl]

/-- Move exactly `t` leaves from one color class into their parents' classes. The bounds
for each recipient allow all `t` leaves to arrive in that class. -/
theorem embeds_after_moving_leaves
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {T : SimpleGraph W} [DecidableRel T.Adj] (hO : D.IsOrientation T)
    {G : Digraph V} (hG : G.IsTournament) (fallback : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (j : Fin 3) (t : ℕ)
    (hleaves : t ≤ #{w | c w = j ∧ T.degree w = 1})
    (hroom : #{w | c w = j} ≤ #{v | g v = j} + t)
    (hother : ∀ i, i ≠ j → #{w | c w = i} ≤ #{v | g v = i} ∧
      #{w | c w = i} + 2 * t ≤ #{v | g v = i} + 1) : Embeds D G := by
  classical
  let c' (w : W) := c w - j
  let g' (v : V) := g v - j
  have hc' : ∀ ⦃a b⦄, D.Adj a b → c' b = c' a + 1 := by
    intro a b hab
    dsimp only [c']
    rw [hc hab]
    abel
  have hg' : ∀ a b, g' b = g' a + 1 → G.Adj a b := by
    intro a b h
    apply hg
    calc
      g b = (g b - j) + j := (sub_add_cancel _ _).symm
      _ = (g a - j + 1) + j := congrArg (fun i => i + j) h
      _ = g a + 1 := by abel
  have hzero : cell c' 0 = cell c j := by rw [show cell c' 0 = cell c (0 + j) from shifted_cell c j 0, zero_add]
  have hzeroG : cell g' 0 = cell g j := by rw [show cell g' 0 = cell g (0 + j) from shifted_cell g j 0, zero_add]
  have ht : t ≤ #((cell c' 0).filter (fun w => T.degree w = 1)) := by
    rw [hzero]
    simpa only [cell, filter_filter] using hleaves
  obtain ⟨M, hM, hMcard⟩ := exists_subset_card_eq ht
  refine embeds_with_leaf_set_zero hO hG fallback c' hc' g' hg' M hM ?_ ?_
  · have hsub : M ⊆ cell c' 0 := fun _ hw => (mem_filter.mp (hM hw)).1
    rw [card_sdiff_of_subset hsub, hzero, hzeroG, hMcard]
    exact Nat.sub_le_iff_le_add.mpr hroom
  · intro i hi
    have hne : i + j ≠ j := fun h =>
      hi (add_right_cancel (h.trans (zero_add j).symm))
    rw [show cell c' i = cell c (i + j) from shifted_cell c j i,
      show cell g' i = cell g (i + j) from shifted_cell g j i, hMcard]
    exact hother (i + j) hne

private theorem embeds_of_largest_zero
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T)
    {G : Digraph V} (hG : G.IsTournament)
    (hn : 2 ≤ Fintype.card W) (hV : Fintype.card V = 2 * Fintype.card W - 2)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (hcmax : ∀ i, #(cell c i) ≤ #(cell c 0))
    (hLeaf : 2 * #(cell c 0) + 1 ≤ Fintype.card W +
      #((cell c 0).filter (fun w => T.degree w = 1)))
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hgmax : ∀ i, #(cell g i) ≤ #(cell g 0))
    (hhalf : ∀ i, Fintype.card W / 2 ≤ #(cell g i)) :
    Embeds D G := by
  classical
  let A := cell c 0
  let B := cell g 0
  let n := Fintype.card W
  have hC := card_cells c
  have hGsum := card_cells g
  have hmax1 := hcmax 1
  have hmax2 := hcmax 2
  have hhost1 := hgmax 1
  have hhost2 := hgmax 2
  have hnV : 2 ≤ Fintype.card V := by omega
  let fallback : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  have hAproper : #A ≤ n - 1 := by
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a⟩ := hT.connected.nonempty
    obtain ⟨b, hab⟩ := hT.connected.preconnected.exists_adj_of_nontrivial a
    have hx : ∃ x : W, c x ≠ 0 := by
      by_contra! h
      by_cases hd : D.Adj a b
      · exact next_ne 0 (by simpa only [h a, h b] using (hc hd).symm)
      · have hd' : D.Adj b a := by
          by_contra h'
          exact hd ((hO.2 a b hab).mpr h')
        exact next_ne 0 (by simpa only [h a, h b] using (hc hd').symm)
    obtain ⟨x, hx⟩ := hx
    have hsub : A ⊆ univ.erase x := by
      intro w hw
      refine mem_erase.mpr ⟨?_, mem_univ w⟩
      rintro rfl
      exact hx (mem_cell.mp hw)
    simpa [n, card_erase_of_mem (mem_univ x)] using card_le_card hsub
  have htbound : #A - #B ≤ #(A.filter (fun w => T.degree w = 1)) := by
    dsimp only [A, B]
    omega
  obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq htbound
  refine embeds_with_leaf_set_zero hO hG fallback c hc g hg M hMsub ?_ ?_
  · have hmA : M ⊆ A := fun w hw => (mem_filter.mp (hMsub hw)).1
    change #(A \ M) ≤ #B
    rw [card_sdiff_of_subset hmA, hMcard]
    omega
  · intro i hi
    have hclass := hcmax i
    have hcapacity := hhalf i
    have hi12 := (color_cases i).resolve_left hi
    have hotherC : #(cell c i) + #A ≤ n := by
      rcases hi12 with rfl | rfl <;> dsimp only [A, n] <;> omega
    by_cases hoversize : #B < #A
    · have hotherG : Fintype.card V ≤ 2 * #B + #(cell g i) := by
        rcases hi12 with rfl | rfl <;> dsimp only [B] <;> omega
      constructor <;> omega
    · have hm0 : #M = 0 := by omega
      have hpair : #(cell c i) + #(cell c i) ≤ Fintype.card W :=
        (Nat.add_le_add_left hclass _).trans hotherC
      have hsmall : #(cell c i) ≤ Fintype.card W / 2 := by omega
      have hfit := hsmall.trans hcapacity
      constructor <;> omega

/-- Every oriented tree of order `n` embeds into a tournament of order `2n - 2`
with a cyclic partition whose classes each have at least `n / 2` vertices. -/
private theorem embeds_of_cyclic_partition_aux
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T)
    {G : Digraph V} (hG : G.IsTournament)
    (hn : 2 ≤ Fintype.card W) (hV : Fintype.card V = 2 * Fintype.card W - 2)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (hLeaf : ∀ i, 2 * #(cell c i) + 1 ≤ Fintype.card W +
      #((cell c i).filter (fun w => T.degree w = 1)))
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hhalf : ∀ i, Fintype.card W / 2 ≤ #(cell g i)) :
    Embeds D G := by
  classical
  obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (Fin 3)) (fun i => #(cell c i))
    univ_nonempty
  obtain ⟨k, _, hk⟩ := exists_max_image (univ : Finset (Fin 3)) (fun i => #(cell g i))
    univ_nonempty
  refine embeds_of_largest_zero hT hO hG hn hV (fun w => c w - j) ?_ ?_ ?_
    (fun v => g v - k) ?_ ?_ ?_
  · intro a b hab
    rw [hc hab]
    abel
  · intro i
    rw [shifted_cell, shifted_cell, zero_add]
    exact hj _ (mem_univ _)
  · rw [shifted_cell, zero_add]
    exact hLeaf j
  · intro a b h
    apply hg
    calc
      g b = (g b - k) + k := (sub_add_cancel _ _).symm
      _ = (g a - k + 1) + k := congrArg (fun i => i + k) h
      _ = g a + 1 := by abel
  · intro i
    rw [shifted_cell, shifted_cell, zero_add]
    exact hk _ (mem_univ _)
  · intro i
    rw [shifted_cell]
    exact hhalf (i + k)

private theorem half_of_balanced {V : Type} [Fintype V] (g : V → Fin 3) {n : ℕ}
    (hV : Fintype.card V = 2 * n - 2)
    (hbal : ∀ i j, #(cell g i) ≤ #(cell g j) + 1)
    (hpos : ∀ i, (cell g i).Nonempty) :
    ∀ i, n / 2 ≤ #(cell g i) := by
  intro i
  have hi := card_pos.mpr (hpos i)
  have hsum := card_cells g
  have h0 := hbal 0 i
  have h1 := hbal 1 i
  have h2 := hbal 2 i
  have hsize : Fintype.card V ≤ 3 * #(cell g i) + 2 := by
    rcases color_cases i with rfl | rfl | rfl <;> omega
  omega

/-- Every oriented tree on `n ≥ 2` vertices embeds in a tournament on `2n - 2` vertices
with a cyclic three-part partition if each part has at least `⌊n / 2⌋` vertices. -/
theorem embeds_of_cyclic_partition
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} (hD : IsOrientedTree D) (hG : G.IsTournament)
    (hn : 2 ≤ Fintype.card W) (hV : Fintype.card V = 2 * Fintype.card W - 2)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hhalf : ∀ i, Fintype.card W / 2 ≤ (univ.filter (fun v => g v = i)).card) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  obtain ⟨c, hc⟩ := SumnerCyclicTreeColor.exists_color hT hO
  refine embeds_of_cyclic_partition_aux hT hO hG hn hV c hc ?_ g hg hhalf
  intro i
  simpa only [cell, filter_filter] using
    SumnerCyclicTreeColor.color_leaves_bound hT hO c hc i hn

/-- An oriented tree on `n ≥ 2` vertices embeds in any tournament on `2n - 2` vertices
partitioned into three nonempty parts with cyclic cross-arcs and sizes differing by at most one. -/
theorem embeds_of_balanced_cyclic_partition
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} (hD : IsOrientedTree D) (hG : G.IsTournament)
    (hn : 2 ≤ Fintype.card W) (hV : Fintype.card V = 2 * Fintype.card W - 2)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hbal : ∀ i j, (univ.filter (fun v => g v = i)).card
      ≤ (univ.filter (fun v => g v = j)).card + 1)
    (hpos : ∀ i, (univ.filter (fun v => g v = i)).Nonempty) :
    Embeds D G :=
  embeds_of_cyclic_partition hD hG hn hV g hg (half_of_balanced g hV hbal hpos)

end SumnerBalancedCyclic
