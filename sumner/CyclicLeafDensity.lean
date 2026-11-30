import BalancedCyclic
import CyclicLeafAbsorption
import CyclicPureCount

/-!
# Cyclic tournament partitions in the Sumner leaf-density range

When leaf absorption does not exhaust the smallest host part, rotate the tree's
cyclic coloring and move either leaves or vertices whose neighbors all have the
same color. The induced forest created by the latter move embeds by induction.
-/

namespace SumnerCyclicDensity

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

private abbrev Induction (n : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G

private def cell {U : Type} [Fintype U] (c : U → Fin 3) (i : Fin 3) : Finset U :=
  univ.filter (fun v => c v = i)

@[simp] private lemma mem_cell {U : Type} [Fintype U] {c : U → Fin 3} {i : Fin 3} {v : U} :
    v ∈ cell c i ↔ c v = i := by simp [cell]

private lemma next_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

private def align (i j : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun p := p + (j - i)
  invFun p := p - (j - i)
  left_inv p := add_sub_cancel_right p (j - i)
  right_inv p := sub_add_cancel p (j - i)

private lemma align_self (i j : Fin 3) : align i j i = j := by
  change i + (j - i) = j
  abel

private lemma align_next (i j k : Fin 3) : align i j (k + 1) = align i j k + 1 := by
  change k + 1 + (j - i) = k + (j - i) + 1
  abel

private lemma align_cell {W : Type} [Fintype W] (c : W → Fin 3) (i j k : Fin 3) :
    cell (align i j ∘ c) (align i j k) = cell c k := by
  ext w
  simp

private lemma third_index : ∀ (a b : Fin 3), a ≠ b → ∃ z, a ≠ z ∧ b ≠ z := by decide

private lemma three_cases : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
    ∀ i, i = a ∨ i = b ∨ i = c := by decide

private lemma alignment_cases : ∀ (x y a b m : Fin 3),
    x ≠ y → a ≠ b → a ≠ m → b ≠ m →
    (align y a x = b ∧ align x a y = m) ∨ (align y a x = m ∧ align x a y = b) := by
  decide

private lemma sum_class_cards {U : Type} [Fintype U] (S : Finset U) (c : U → Fin 3)
    (a b d : Fin 3) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    #(S.filter (fun v => c v = a)) + #(S.filter (fun v => c v = b)) +
      #(S.filter (fun v => c v = d)) = #S := by
  have hu : ({a, b, d} : Finset (Fin 3)) = univ := eq_univ_of_forall fun i => by
    simpa using three_cases a b d hab had hbd i
  have h := sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin 3)) c
  rw [← hu, sum_insert, sum_insert, sum_singleton] at h
  · simpa [add_assoc, hu] using h
  · simpa
  · simp [hab, had]

private lemma embed_cells {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} (v0 : V) (c : W → Fin 3) (g : V → Fin 3)
    (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a ∨ c b = c a + 1)
    (hpart : ∀ i, Embeds (⟨fun a b : cell c i => D.Adj a.1 b.1⟩ : Digraph (cell c i))
      (⟨fun a b : cell g i => G.Adj a.1 b.1⟩ : Digraph (cell g i))) : Embeds D G := by
  classical
  have he : ∀ i, ∃ f : W → V, (∀ w, c w = i → g (f w) = i) ∧
      Set.InjOn f {w | c w = i} ∧
      ∀ a b, c a = i → c b = i → D.Adj a b → G.Adj (f a) (f b) := by
    intro i
    obtain ⟨e, he⟩ := hpart i
    let f (w : W) : V := if h : c w = i then (e ⟨w, mem_cell.mpr h⟩).1 else v0
    refine ⟨f, ?_, ?_, ?_⟩
    · intro w hw
      simpa [f, hw] using mem_cell.mp (e ⟨w, mem_cell.mpr hw⟩).2
    · intro a ha b hb hab
      change c a = i at ha
      change c b = i at hb
      have heq : e ⟨a, mem_cell.mpr ha⟩ = e ⟨b, mem_cell.mpr hb⟩ :=
        Subtype.ext (by simpa [f, ha, hb] using hab)
      exact congrArg Subtype.val (he heq)
    · intro a b ha hb hab
      have h := e.map_adj' (u := ⟨a, mem_cell.mpr ha⟩) (v := ⟨b, mem_cell.mpr hb⟩) hab
      simpa [f, ha, hb] using h
  choose f hf hfi hfa using he
  let F (w : W) := f (c w) w
  have hF (w : W) : g (F w) = c w := hf _ _ rfl
  refine ⟨⟨F, ?_⟩, ?_⟩
  · intro a b hab
    rcases hc hab with h | h
    · change G.Adj (f (c a) a) (f (c b) b)
      rw [h]
      exact hfa (c a) a b rfl h hab
    · exact hg _ _ (by rw [hF, hF, h])
  · intro a b hab
    have h := (hF a).symm.trans ((congrArg g hab).trans (hF b))
    apply hfi (c b) h rfl
    change f (c a) a = f (c b) b at hab
    simpa only [h] using hab

private lemma independent_cell {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {D : Digraph W} {G : Digraph V} (c : W → Fin 3)
    (g : V → Fin 3) (i : Fin 3) (hcap : #(cell c i) ≤ #(cell g i))
    (hno : ∀ ⦃a b⦄, D.Adj a b → c a = i → c b = i → False) :
    Embeds (⟨fun a b : cell c i => D.Adj a.1 b.1⟩ : Digraph (cell c i))
      (⟨fun a b : cell g i => G.Adj a.1 b.1⟩ : Digraph (cell g i)) := by
  obtain ⟨e⟩ : Nonempty (↥(cell c i) ↪ ↥(cell g i)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcap)
  exact ⟨⟨e, fun {a b} hab => (hno hab (mem_cell.mp a.2) (mem_cell.mp b.2)).elim⟩, e.injective⟩

private lemma embed_direct {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {D : Digraph W} {G : Digraph V} (v0 : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hcap : ∀ i, #(cell c i) ≤ #(cell g i)) : Embeds D G := by
  apply embed_cells v0 c g hg (fun {a b} h => Or.inr (hc h))
  intro i
  apply independent_cell c g i (hcap i)
  intro a b hab ha hb
  exact next_ne i (by simpa only [ha, hb] using (hc hab).symm)

private lemma embed_pure_move {n : ℕ} (ih : Induction n)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hG : G.IsTournament) (v0 : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (i j : Fin 3) (hij : i ≠ j) (t : ℕ)
    (hpure : t ≤ #{w | c w = i ∧ ∀ a, T.Adj w a → c a = j})
    (hleft : #(cell c i) ≤ #(cell g i) + t)
    (hrec : 2 ≤ #(cell c j) + t) (hrec_lt : #(cell c j) + t < n)
    (hcap : 2 * (#(cell c j) + t) - 2 ≤ #(cell g j))
    (hother : ∀ k, k ≠ i → k ≠ j → #(cell c k) ≤ #(cell g k)) : Embeds D G := by
  classical
  obtain ⟨M, hM, hMt⟩ := exists_subset_card_eq hpure
  have hm (w : W) (hw : w ∈ M) := (mem_filter.mp (hM hw)).2
  let c' (w : W) := if w ∈ M then j else c w
  have hleftCell : cell c' i = cell c i \ M := by
    ext w
    by_cases hw : w ∈ M <;> simp [c', hw, hij.symm]
  have hrecCell : cell c' j = cell c j ∪ M := by
    ext w
    by_cases hw : w ∈ M <;> simp [c', hw]
  have hotherCell {k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) : cell c' k = cell c k := by
    ext w
    by_cases hw : w ∈ M
    · simp [c', hw, hkj.symm, (hm w hw).1, hki.symm]
    · simp [c', hw]
  have hrecDis : Disjoint (cell c j) M := disjoint_left.mpr fun w hw h =>
    hij ((hm w h).1.symm.trans (mem_cell.mp hw))
  have hrecCard : #(cell c' j) = #(cell c j) + t := by
    rw [hrecCell, card_union_of_disjoint hrecDis, hMt]
  have hleftFit : #(cell c' i) ≤ #(cell g i) := by
    rw [hleftCell, card_sdiff_of_subset (fun w h => mem_cell.mpr (hm w h).1), hMt]
    exact Nat.sub_le_iff_le_add.mpr hleft
  have hadj {a b} (hab : D.Adj a b) :
      (c' a = j ∧ c' b = j) ∨ c' b = c' a + 1 := by
    by_cases ha : a ∈ M
    · have hb := (hm a ha).2 b (hO.1 _ _ hab)
      exact Or.inl ⟨by simp [c', ha], by by_cases hbM : b ∈ M <;> simp [c', hbM, hb]⟩
    · by_cases hb : b ∈ M
      · have ha' := (hm b hb).2 a (hO.1 _ _ hab).symm
        exact Or.inl ⟨by simp [c', ha, ha'], by simp [c', hb]⟩
      · exact Or.inr (by simpa [c', ha, hb] using hc hab)
  apply embed_cells v0 c' g hg (fun {a b} hab =>
    (hadj hab).elim (fun h => Or.inl (h.2.trans h.1.symm)) Or.inr)
  intro k
  by_cases hkj : k = j
  · subst k
    have hpos : 1 ≤ #(cell c' j) := by rw [hrecCard]; omega
    have hlt : #(cell c' j) < n := by rwa [hrecCard]
    have hUpos : 1 ≤ #(cell g j) := by omega
    exact embeds_induced_forest_of_ih ih ⟨T, hT, hO⟩ hpos hlt hG hUpos
      (by rwa [hrecCard])
  · apply independent_cell c' g k
    · by_cases hki : k = i
      · rwa [hki]
      · rw [hotherCell hki hkj]
        exact hother k hki hkj
    · intro a b hab ha hb
      rcases hadj hab with h | h
      · exact hkj (ha.symm.trans h.1)
      · exact next_ne k (by simpa only [ha, hb] using h.symm)

private lemma proper_colors {W : Type} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) (c : W → Fin 3)
    (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1) :
    ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b := by
  classical
  intro a b hab heq
  by_cases hd : D.Adj a b
  · exact next_ne (c a) ((hc hd).symm.trans heq.symm)
  · have hd' : D.Adj b a := Classical.byContradiction fun hh => hd ((hO.2 a b hab).mpr hh)
    exact next_ne (c b) ((hc hd').symm.trans heq)

private lemma class_proper {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card W) (c : W → Fin 3)
    (hp : ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b) (i : Fin 3) :
    #(cell c i) ≤ Fintype.card W - 1 := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a⟩ := hT.connected.nonempty
  obtain ⟨b, hab⟩ := hT.connected.preconnected.exists_adj_of_nontrivial a
  have hw : ∃ w, c w ≠ i := by
    by_cases h : c a = i
    · exact ⟨b, fun hb => hp hab (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  obtain ⟨w, hw⟩ := hw
  have hsub : cell c i ⊆ univ.erase w := fun v hv =>
    mem_erase.mpr ⟨fun he => hw (he ▸ mem_cell.mp hv), mem_univ v⟩
  have h := card_le_card hsub
  rwa [card_erase_of_mem (mem_univ w), card_univ] at h

private def leaves_at {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (c : W → Fin 3) (i : Fin 3) : Finset W :=
  univ.filter (fun w => c w = i ∧ T.degree w = 1)

private def pure_at {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (c : W → Fin 3) (i j : Fin 3) : Finset W :=
  univ.filter (fun w => c w = i ∧ ∀ a, T.Adj w a → c a = j)

private lemma pure_bound {W : Type} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card W)
    (c : W → Fin 3) (hp : ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    #(cell c i) + 2 * #(cell c j) + 1 ≤ Fintype.card W + #(leaves_at T c j) +
      #(pure_at T c i j) := by
  classical
  let Q := univ.filter (fun v => c v = i ∧ ∃ w, T.Adj v w ∧ c w = k)
  have hQ : Q ⊆ cell c i := fun _ hv => mem_cell.mpr (mem_filter.mp hv).2.1
  have hP : pure_at T c i j = cell c i \ Q := by
    ext w
    simp only [pure_at, mem_filter, mem_univ, true_and, mem_sdiff, mem_cell, Q]
    refine ⟨fun ⟨hi, hw⟩ => ⟨hi, fun h => ?_⟩, fun ⟨hi, hnQ⟩ => ⟨hi, fun a ha => ?_⟩⟩
    · obtain ⟨a, hadj, hk⟩ := h.2
      exact hjk ((hw a hadj).symm.trans hk)
    · rcases three_cases i j k hij hik hjk (c a) with h | h | h
      · exact (hp ha (hi.trans h.symm)).elim
      · exact h
      · exact (hnQ ⟨hi, a, ha, h⟩).elim
  have hb := SumnerCyclicTreeColor.nonpure_count hT c hp i j k hij hik hjk hn
  change 2 * #(cell c j) + #Q + 1 ≤ Fintype.card W + #(leaves_at T c j) at hb
  have hQc := card_le_card hQ
  rw [hP, card_sdiff_of_subset hQ]
  omega

set_option maxHeartbeats 800000 in
private theorem embed_dense_large_min {n : ℕ} (ih : Induction n)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hG : G.IsTournament)
    (hW : Fintype.card W = n) (hn : 2 ≤ n) (hV : Fintype.card V = 2 * n - 2)
    (c : W → Fin 3) (hc : ∀ ⦃u v⦄, D.Adj u v → c v = c u + 1)
    (g : V → Fin 3) (hg : ∀ u v, g v = g u + 1 → G.Adj u v)
    (x y z a b m : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m)
    (hY : #(cell c y) ≤ #(cell c x)) (hZ : #(cell c z) ≤ #(cell c y))
    (hBM : #(cell g b) ≤ #(cell g m)) (hMA : #(cell g m) ≤ #(cell g a))
    (k : ℕ) (hk : (univ.filter (fun w : W => T.degree w = 1)).card = k)
    (hDens : n + 4 ≤ 3 * k) (hkB : k < #(cell g b)) :
    Embeds D G := by
  classical
  let X := #(cell c x)
  let Y := #(cell c y)
  let Z := #(cell c z)
  let A := #(cell g a)
  let B := #(cell g b)
  let M := #(cell g m)
  have hcs : X + Y + Z = n := by
    simpa [X, Y, Z, cell, hW] using sum_class_cards (univ : Finset W) c x y z hxy hxz hyz
  have hgs : A + B + M = 2 * n - 2 := by
    simpa [A, B, M, cell, hV] using sum_class_cards (univ : Finset V) g a b m hab ham hbm
  have hmin (i : Fin 3) : B ≤ #(cell g i) := by
    rcases three_cases a b m hab ham hbm i with rfl | rfl | rfl
    · exact hBM.trans hMA
    · exact le_rfl
    · exact hBM
  have v0 : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  have hcol := proper_colors hO c hc
  have h2W : 2 ≤ Fintype.card W := by rwa [hW]
  have ca (s : Fin 3) : ∀ ⦃u v⦄, D.Adj u v →
      (align s a ∘ c) v = (align s a ∘ c) u + 1 := by
    intro u v huv
    simp only [Function.comp_apply, hc huv, align_next]
  have direct (s : Fin 3) (hfit : ∀ i, #(cell c i) ≤ #(cell g (align s a i))) : Embeds D G := by
    apply embed_direct v0 (align s a ∘ c) (ca s) g hg
    intro i
    obtain ⟨j, rfl⟩ := (align s a).surjective i
    rw [align_cell]
    exact hfit j
  have move_leaf (s j : Fin 3) (t : ℕ) (ht : t ≤ #(leaves_at T c j))
      (hroom : #(cell c j) ≤ #(cell g (align s a j)) + t)
      (hfit : ∀ i, i ≠ j → #(cell c i) ≤ #(cell g (align s a i)) ∧
        #(cell c i) + 2 * t ≤ #(cell g (align s a i)) + 1) : Embeds D G := by
    refine SumnerBalancedCyclic.embeds_after_moving_leaves hO hG v0 (align s a ∘ c)
      (ca s) g hg (align s a j) t ?_ ?_ ?_
    · change t ≤ #(leaves_at T (align s a ∘ c) (align s a j))
      simpa [leaves_at, Function.comp_apply] using ht
    · change #(cell (align s a ∘ c) (align s a j)) ≤ _
      rwa [align_cell]
    · intro i hi
      obtain ⟨r, rfl⟩ := (align s a).surjective i
      change #(cell (align s a ∘ c) (align s a r)) ≤ _ ∧
        #(cell (align s a ∘ c) (align s a r)) + 2 * t ≤ _
      rw [align_cell]
      exact hfit r (fun h => hi (congrArg (align s a) h))
  have move_pure (i j r : Fin 3) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
      (t : ℕ) (ht : t ≤ #(pure_at T c i j))
      (hroom : #(cell c i) ≤ #(cell g (align j a i)) + t)
      (hsize : 2 ≤ #(cell c j) + t) (hslt : #(cell c j) + t < n)
      (hcap : 2 * (#(cell c j) + t) - 2 ≤ A) (hminor : #(cell c r) ≤ B) : Embeds D G := by
    refine embed_pure_move ih hT hO hG v0 (align j a ∘ c) (ca j) g hg (align j a i)
      (align j a j) ((align j a).injective.ne hij) t ?_ ?_ ?_ ?_ ?_ ?_
    · change t ≤ #(pure_at T (align j a ∘ c) (align j a i) (align j a j))
      simpa [pure_at, Function.comp_apply] using ht
    · rwa [align_cell]
    · rwa [align_cell]
    · rwa [align_cell]
    · rwa [align_cell, align_self]
    · intro p hpi hpj
      obtain ⟨q, rfl⟩ := (align j a).surjective p
      rw [align_cell]
      rcases three_cases i j r hij hir hjr q with rfl | rfl | rfl
      · exact (hpi rfl).elim
      · exact (hpj rfl).elim
      · exact hminor.trans (hmin _)
  by_cases hsmall : Y ≤ B
  · by_cases hXfit : X ≤ A
    · apply direct x
      intro i
      rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
      · rwa [align_self]
      · exact hsmall.trans (hmin _)
      · exact hZ.trans (hsmall.trans (hmin _))
    · have hproper := class_proper hT h2W c hcol x
      have hleaf : 2 * X + 1 ≤ n + #(leaves_at T c x) := by
        rw [← hW]
        exact SumnerCyclicTreeColor.color_leaves_bound hT hO c hc x h2W
      apply move_leaf x x (X - A)
      · omega
      · rw [align_self]; omega
      · intro i hi
        have hs := hmin (align x a i)
        rcases (three_cases x y z hxy hxz hyz i).resolve_left hi with rfl | rfl <;>
          constructor <;> omega
  have hFitX : X ≤ A := by omega
  have hFitY : Y ≤ A := hY.trans hFitX
  have hFitZ : Z ≤ B := by omega
  have hOpts := alignment_cases x y a b m hxy hab ham hbm
  have xy_room (hh : align x a y = m) (hy : Y ≤ M) : Embeds D G := by
    apply direct x
    intro i
    rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
    · rwa [align_self]
    · rwa [hh]
    · exact hFitZ.trans (hmin _)
  have yx_room (hy : X ≤ #(cell g (align y a x))) : Embeds D G := by
    apply direct y
    intro i
    rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
    · exact hy
    · rwa [align_self]
    · exact hFitZ.trans (hmin _)
  by_cases hmFit : X ≤ M
  · rcases hOpts with ⟨_, h⟩ | ⟨h, _⟩
    · exact xy_room h (hY.trans hmFit)
    · apply yx_room; rwa [h]
  by_cases hleaf : Y - B ≤ #(leaves_at T c y)
  · apply move_leaf x y (Y - B) hleaf
    · have := hmin (align x a y); omega
    · intro i hi
      have hminI := hmin (align x a i)
      rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
      · rw [align_self]
        constructor <;> omega
      · exact (hi rfl).elim
      · constructor <;> omega
  let S := #(cell g (align y a x))
  by_cases hXroom : X ≤ S
  · exact yx_room hXroom
  have hXS : B ≤ S := hmin _
  have hPureX := pure_bound hT h2W c hcol x y z hxy hxz hyz
  by_cases hSpace : 2 * (Y + (X - S)) - 2 ≤ A
  · apply move_pure x y z hxy hxz hyz (X - S)
    · omega
    · omega
    · omega
    · omega
    · exact hSpace
    · exact hFitZ
  obtain ⟨hXB, hYM⟩ : align y a x = b ∧ align x a y = m := by
    rcases hOpts with h | ⟨h, _⟩
    · exact h
    · have hSM : S = M := congrArg (fun i => #(cell g i)) h
      omega
  have hSB : S = B := congrArg (fun i => #(cell g i)) hXB
  have hmGap : B + 2 * Z < M := by omega
  by_cases hYMfit : Y ≤ M
  · exact xy_room hYM hYMfit
  have hLeafX : #(leaves_at T c x) ≤ k := by
    rw [← hk]
    exact card_le_card (fun _ hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩)
  have hPureY := pure_bound hT h2W c hcol y x z hxy.symm hyz hxz
  apply move_pure y x z hxy.symm hyz hxz (Y - M)
  · omega
  · rw [hYM]; omega
  · omega
  · omega
  · omega
  · exact hFitZ

private lemma sort_colors (f : Fin 3 → ℕ) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f z ≤ f y ∧ f y ≤ f x := by
  obtain ⟨x, _, hx⟩ := exists_max_image (univ : Finset (Fin 3)) f univ_nonempty
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 3)) x
  obtain ⟨y, hy, hymax⟩ := exists_max_image (univ.erase x) f ⟨v, mem_erase.mpr ⟨hv, mem_univ v⟩⟩
  have hxy := (mem_erase.mp hy).1.symm
  obtain ⟨z, hxz, hyz⟩ := third_index x y hxy
  exact ⟨x, y, z, hxy, hxz, hyz, hymax z (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩), hx y (mem_univ y)⟩

/-- Given smaller-order Sumner, a dense-leaved oriented tree embeds in every tournament
of the conjectured order with a nonempty cyclic three-part partition. -/
theorem embeds_of_cyclic_parts {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hDens : n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (g : V → Fin 3) (hg : ∀ u v, g v = g u + 1 → G.Adj u v)
    (hpos : ∀ i, (univ.filter (fun v => g v = i)).Nonempty) : Embeds D G := by
  classical
  obtain ⟨a, m, b, ham, hab, hmb, hBM, hMA⟩ := sort_colors (fun i => #(cell g i))
  have hsum := sum_class_cards (univ : Finset V) g a b m hab ham hmb.symm
  change #(cell g a) + #(cell g b) + #(cell g m) = (univ : Finset V).card at hsum
  rw [card_univ, hV] at hsum
  have hbpos : 0 < #(cell g b) := card_pos.mpr (hpos b)
  by_cases hsmall : #(cell g b) ≤ #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  · refine SumnerCyclicLeaves.embeds_of_smallest_block_leaves ih hW hD hV hG g hg b ?_
      hbpos ?_ hsmall
    · intro i
      rcases three_cases a b m hab ham hmb.symm i with rfl | rfl | rfl
      · exact hBM.trans hMA
      · exact le_rfl
      · exact hBM
    · change 2 ≤ n - #(cell g b)
      omega
  obtain ⟨T, hT, hO⟩ := hD
  obtain ⟨c, hc⟩ := SumnerCyclicTreeColor.exists_color hT hO
  obtain ⟨x, y, z, hxy, hxz, hyz, hZ, hY⟩ := sort_colors (fun i => #(cell c i))
  let k := #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  have hdeg (w : W) : #{z | D.Adj w z ∨ D.Adj z w} = T.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => h.elim (hO.1 w z) (fun h' => (hO.1 z w h').symm), ?_⟩
    intro h
    by_cases hw : D.Adj w z
    · exact Or.inl hw
    · exact Or.inr (Classical.byContradiction fun hz => hw ((hO.2 w z h).mpr hz))
  have hk : (univ.filter (fun w : W => T.degree w = 1)).card = k := by
    simp only [k, hdeg]
  exact embed_dense_large_min ih hT hO hG hW hn hV c hc g hg x y z a b m hxy hxz hyz
    hab ham hmb.symm hY hZ hBM hMA k hk hDens (lt_of_not_ge hsmall)

end SumnerCyclicDensity
