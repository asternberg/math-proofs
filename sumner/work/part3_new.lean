
namespace SumnerOrderTen

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture SumnerLowDegree

/- ## Branch sizes and the centroid -/

open Classical in
/-- The number of vertices in the branch of `T - t` that contains `w`. -/
noncomputable def bs {W : Type} [Fintype W] (T : SimpleGraph W) (t w : W) : ℕ :=
  #(univ.filter (fun z => z ≠ t ∧ SameBranch T t z w))

lemma sameBranch_induction {W : Type} {T : SimpleGraph W} {v : W} (P : W → Prop)
    (hstep : ∀ a b, T.Adj a b → a ≠ v → b ≠ v → P a → P b) {u z : W}
    (h : SameBranch T v u z) (hu : P u) : P z := by
  obtain ⟨hu', hz', hr⟩ := h
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ y : {w : W | w ≠ v},
      Relation.ReflTransGen (T.induce {w : W | w ≠ v}).Adj ⟨u, hu'⟩ y → P y.1 := by
    intro y hy
    induction hy with
    | refl => exact hu
    | @tail b c _ hbc ih => exact hstep b.1 c.1 hbc b.2 c.2 ih
  exact key _ hr

lemma branch_sub {W : Type} {T : SimpleGraph W} (hT : T.IsAcyclic) {c w u z : W}
    (hcw : T.Adj c w) (hwu : T.Adj w u) (huc : u ≠ c) (h : SameBranch T w u z) :
    z ≠ c ∧ SameBranch T c z w := by
  refine sameBranch_induction (v := w) (fun z => z ≠ c ∧ SameBranch T c z w) ?_ h
    ⟨huc, sameBranch_of_adj hwu.symm huc hcw.ne.symm⟩
  rintro a b hab haw hbw ⟨hac, hsa⟩
  have hbc : b ≠ c := by
    rintro rfl
    exact haw (eq_of_sameBranch_of_adj hT hab.symm hcw hsa)
  exact ⟨hbc, (sameBranch_of_adj hab.symm hbc hac).trans hsa⟩

lemma branch_disj {W : Type} {T : SimpleGraph W} (hT : T.IsAcyclic) {c w z : W}
    (hcw : T.Adj c w) (h : SameBranch T w c z) : z = c ∨ ¬ SameBranch T c z w := by
  refine sameBranch_induction (v := w) (fun z => z = c ∨ ¬ SameBranch T c z w) ?_ h
    (Or.inl rfl)
  rintro a b hab haw hbw ha
  by_cases hbc : b = c
  · exact Or.inl hbc
  · right
    intro hbs
    rcases ha with rfl | ha
    · exact hbw (eq_of_sameBranch_of_adj hT hab hcw hbs)
    · by_cases hac : a = c
      · subst hac
        exact hbw (eq_of_sameBranch_of_adj hT hab hcw hbs)
      · exact ha ((sameBranch_of_adj hab hac hbc).trans hbs)

lemma bs_add {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {c w : W} (hcw : T.Adj c w) : bs T c w + bs T w c = Fintype.card W := by
  classical
  unfold bs
  rw [← card_union_of_disjoint, ← card_univ]
  · congr 1
    ext z
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases hzc : z = c
    · right
      subst hzc
      exact ⟨hcw.ne, sameBranch_refl T hcw.ne⟩
    · by_cases hs : SameBranch T c z w
      · left; exact ⟨hzc, hs⟩
      · right
        have hzw : z ≠ w := by
          rintro rfl
          exact hs (sameBranch_refl T hcw.ne.symm)
        refine ⟨hzw, ?_⟩
        obtain ⟨u, hu, hsu⟩ := exists_nbr_sameBranch hT.connected hzw
        by_cases huc : u = c
        · subst huc; exact hsu
        · exact absurd (branch_sub hT.isAcyclic hcw hu huc hsu.symm).2 hs
  · rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    rcases branch_disj hT.isAcyclic hcw h2.2.symm with h | h
    · exact h1.1 h
    · exact h h1.2

lemma bs_lt {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {c w u : W} (hcw : T.Adj c w) (hwu : T.Adj w u) (huc : u ≠ c) :
    bs T w u < bs T c w := by
  classical
  unfold bs
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨w, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨hcw.ne.symm, sameBranch_refl T hcw.ne.symm⟩
    · simp
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact branch_sub hT.isAcyclic hcw hwu huc hz.2.symm

lemma exists_centroid {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) (hW : Fintype.card W = 10) :
    ∃ c, ∀ w, T.Adj c w → bs T c w ≤ 5 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k c w, T.Adj c w → 5 < bs T c w → bs T c w = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro c w hcw h5 hk
      obtain ⟨u, hwu, hu5⟩ := hcon w
      have hadd := bs_add hT hcw
      have huc : u ≠ c := by
        rintro rfl
        have := bs_add hT hwu
        omega
      have hlt := bs_lt hT hcw hwu huc
      exact ihk _ (by omega) w u hwu hu5 rfl
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c⟩ := hne
  obtain ⟨w, hw, hb⟩ := hcon c
  exact key _ c w hw hb rfl

/- ## Sorted chunk labelling, with the sorted chunk sizes exposed -/

theorem forest_chunk_data {W ι : Type} [Fintype W] [DecidableEq W] [DecidableEq ι]
    (cmp : W → ι) (X : Finset W) :
    ∃ (ρ : W → ℕ) (d : ℕ → ℕ),
      (∀ z, 0 < ρ z ↔ z ∈ X) ∧
      (∀ a ∈ X, ∀ b ∈ X, cmp a = cmp b → ρ a = ρ b) ∧
      (∀ K : ℕ, (X.image cmp).card ≤ 4 → X.card ≤ K → 2 * d 0 ≤ K + 2 →
        d 0 + 2 * d 1 ≤ K + 2 → d 0 + d 1 + 2 * d 2 ≤ K + 2 →
        d 0 + d 1 + d 2 + 2 * d 3 ≤ K + 2 →
        ∀ i : ℕ, 0 < i →
          #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ K + 2 ∧
          #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ K) ∧
      (d 1 ≤ d 0 ∧ d 2 ≤ d 1 ∧ d 3 ≤ d 2) ∧
      ((X.image cmp).card ≤ 4 → X.card = d 0 + d 1 + d 2 + d 3) ∧
      (∀ j, j < (X.image cmp).card → 1 ≤ d j) ∧
      (∀ j, (X.image cmp).card ≤ j → d j = 0) ∧
      (∀ c ∈ X.image cmp, #{z ∈ X | cmp z = c} ≤ d 0) ∧
      (∀ j, j < (X.image cmp).card → ∃ c ∈ X.image cmp, d j = #{z ∈ X | cmp z = c}) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : Finset ι, C = X.image cmp := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = C.card := ⟨_, rfl⟩
  rw [← hC, ← ha]
  let e : C ≃ Fin a := Finset.equivFin C |>.trans (finCongr ha.symm)
  let g : Fin a → ℕ := fun j => #{z ∈ X | cmp z = (e.symm j).1}
  let σ : Equiv.Perm (Fin a) := Tuple.sort (fun j => OrderDual.toDual (g j))
  have hmono : Monotone ((fun j => OrderDual.toDual (g j)) ∘ σ) := Tuple.monotone_sort _
  have hmemC : ∀ z ∈ X, cmp z ∈ C := fun z hz => by rw [hC]; exact mem_image_of_mem _ hz
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W → ℕ, ∀ z, ρ z =
      if h : z ∈ X then (σ.symm (e ⟨cmp z, hmemC z h⟩)).val + 1 else 0 := ⟨_, fun _ => rfl⟩
  have hρX : ∀ z (h : z ∈ X), ρ z = (σ.symm (e ⟨cmp z, hmemC z h⟩)).val + 1 := by
    intro z h; rw [hρ, dif_pos h]
  have hρn : ∀ z, z ∉ X → ρ z = 0 := by intro z h; rw [hρ, dif_neg h]
  have hρpos : ∀ z, 0 < ρ z ↔ z ∈ X := by
    intro z
    by_cases h : z ∈ X
    · rw [hρX z h]; simp [h]
    · rw [hρn z h]; simp [h]
  have hρle : ∀ z, ρ z ≤ a := by
    intro z
    by_cases h : z ∈ X
    · rw [hρX z h]; have := (σ.symm (e ⟨cmp z, hmemC z h⟩)).isLt; omega
    · rw [hρn z h]; omega
  let d : ℕ → ℕ := fun j => if h : j < a then g (σ ⟨j, h⟩) else 0
  have hfibre : ∀ j, #{z | ρ z = j + 1} = d j := by
    intro j
    by_cases hj : j < a
    · have : ({z | ρ z = j + 1} : Finset W) =
          {z ∈ X | cmp z = (e.symm (σ ⟨j, hj⟩)).1} := by
        ext z
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h
          have hz : z ∈ X := (hρpos z).mp (by omega)
          refine ⟨hz, ?_⟩
          rw [hρX z hz] at h
          have h1 : σ.symm (e ⟨cmp z, hmemC z hz⟩) = ⟨j, hj⟩ := Fin.ext (by simpa using h)
          have h2 : e ⟨cmp z, hmemC z hz⟩ = σ ⟨j, hj⟩ := by
            rw [← h1]; simp
          have h3 : (⟨cmp z, hmemC z hz⟩ : C) = e.symm (σ ⟨j, hj⟩) := by
            rw [← h2]; simp
          exact congrArg Subtype.val h3
        · rintro ⟨hz, hc⟩
          rw [hρX z hz]
          have h3 : (⟨cmp z, hmemC z hz⟩ : C) = e.symm (σ ⟨j, hj⟩) := Subtype.ext hc
          have h2 : e ⟨cmp z, hmemC z hz⟩ = σ ⟨j, hj⟩ := by rw [h3]; simp
          rw [h2]; simp
      rw [this]
      simp only [d, dif_pos hj, g]
    · have : ({z | ρ z = j + 1} : Finset W) = ∅ := by
        ext z; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := hρle z; omega
      rw [this]; simp [d, hj]
  have hA : ∀ i : ℕ, #{z | 0 < ρ z ∧ ρ z < i + 1} = ∑ j ∈ range i, d j := by
    intro i
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z => ρ z - 1) (t := range i)]
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [← hfibre j]
      congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and]
      omega
    · intro z hz
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, mem_range] at hz ⊢
      omega
  have hcardX : X.card = ∑ j ∈ range a, d j := by
    rw [← hA a]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    have := hρle z
    rw [← hρpos z]; omega
  have hpos : ∀ j, j < a → 1 ≤ d j := by
    intro j hj
    simp only [d, dif_pos hj, g]
    have hmem := (Finset.ext_iff.mp hC _).mp (e.symm (σ ⟨j, hj⟩)).2
    obtain ⟨z, hz, hzc⟩ := mem_image.mp hmem
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hzc⟩⟩
  have hzero : ∀ j, a ≤ j → d j = 0 := by
    intro j hj; simp [d]; omega
  have hanti : ∀ j k, j ≤ k → k < a → d k ≤ d j := by
    intro j k hjk hk
    have hj : j < a := by omega
    simp only [d, dif_pos hj, dif_pos hk]
    have := hmono (show (⟨j, hj⟩ : Fin a) ≤ ⟨k, hk⟩ from hjk)
    exact this
  have hanti' : ∀ j k, j ≤ k → d k ≤ d j := by
    intro j k hjk
    by_cases hk : k < a
    · exact hanti j k hjk hk
    · rw [hzero k (by omega)]; omega
  have hpartial : ∀ m, ∑ j ∈ range m, d j ≤ X.card := by
    intro m
    rw [← hA m]
    apply card_le_card
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    exact (hρpos z).mp hz.1
  refine ⟨ρ, d, hρpos, ?_, ?_, ⟨hanti' 0 1 (by omega), hanti' 1 2 (by omega),
    hanti' 2 3 (by omega)⟩, ?_, hpos, hzero, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [hρX p hp, hρX q hq]
    have : (⟨cmp p, hmemC p hp⟩ : C) = ⟨cmp q, hmemC q hq⟩ := Subtype.ext hpq
    rw [this]
  · intro K h4 hK h0 h1 h2 h3 i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [hfibre k, hA k]
    have h2' : #{z | 0 < ρ z ∧ ρ z ≤ k + 1} = #{z | 0 < ρ z ∧ ρ z < k + 1 + 1} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [h2', hA (k + 1)]
    have hp1 := hpartial (k + 1)
    have hp0 := hpartial k
    refine ⟨?_, by omega⟩
    by_cases hk4 : k < 4
    · interval_cases k <;> simp [Finset.sum_range_succ] <;> omega
    · have := hzero k (by omega)
      omega
  · intro h4
    have h : ∑ j ∈ range 4, d j = ∑ j ∈ range a, d j := by
      symm
      apply Finset.sum_subset (range_subset_range.mpr h4)
      intro j hj hj'
      simp only [mem_range] at hj hj'
      exact hzero j (by omega)
    rw [hcardX, ← h]
    simp [Finset.sum_range_succ]
  · intro c hc
    have hc' : c ∈ C := hc
    have hlt : (e ⟨c, hc'⟩ : Fin a).val < a := (e ⟨c, hc'⟩).isLt
    set k := σ.symm (e ⟨c, hc'⟩) with hk
    have hdk : d k.val = #{z ∈ X | cmp z = c} := by
      simp only [d, dif_pos k.isLt, g]
      have : σ ⟨k.val, k.isLt⟩ = e ⟨c, hc'⟩ := by
        have : (⟨k.val, k.isLt⟩ : Fin a) = k := rfl
        rw [this, hk]; simp
      rw [this]
      simp
    rw [← hdk]
    exact hanti 0 k.val (by omega) k.isLt
  · intro j hj
    refine ⟨(e.symm (σ ⟨j, hj⟩)).1, (e.symm (σ ⟨j, hj⟩)).2, ?_⟩
    simp only [d, dif_pos hj, g]

theorem branch_labeling_data {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) (v : W) (N : Finset W) (hN : ∀ w ∈ N, T.Adj v w) :
    ∃ (X : Finset W) (ρ : W → ℕ) (d : ℕ → ℕ),
      (∀ z, z ∈ X ↔ z ≠ v ∧ ∃ w ∈ N, SameBranch T v z w) ∧
      (∀ z, 0 < ρ z ↔ z ∈ X) ∧
      (∀ a b, T.Adj a b → 0 < ρ a → 0 < ρ b → ρ a = ρ b) ∧
      (∀ K : ℕ, N.card ≤ 4 → X.card ≤ K → 2 * d 0 ≤ K + 2 →
        d 0 + 2 * d 1 ≤ K + 2 → d 0 + d 1 + 2 * d 2 ≤ K + 2 →
        d 0 + d 1 + d 2 + 2 * d 3 ≤ K + 2 →
        ∀ i : ℕ, 0 < i →
          #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ K + 2 ∧
          #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ K) ∧
      (d 1 ≤ d 0 ∧ d 2 ≤ d 1 ∧ d 3 ≤ d 2) ∧
      (N.card ≤ 4 → X.card = d 0 + d 1 + d 2 + d 3) ∧
      (∀ j, j < N.card → 1 ≤ d j) ∧
      (∀ j, N.card ≤ j → d j = 0) ∧
      (∀ w ∈ N, bs T v w ≤ d 0) ∧
      (∀ j, j < N.card → ∃ w ∈ N, d j = bs T v w) := by
  classical
  have hac := hT.isAcyclic
  let cmp : W → W := fun z =>
    if h : ∃ w ∈ N, SameBranch T v z w then h.choose else v
  let X : Finset W := univ.filter (fun z => z ≠ v ∧ ∃ w ∈ N, SameBranch T v z w)
  have hX : ∀ z, z ∈ X ↔ z ≠ v ∧ ∃ w ∈ N, SameBranch T v z w := by
    intro z; simp [X]
  have hcmp : ∀ z, (∃ w ∈ N, SameBranch T v z w) → cmp z ∈ N ∧ SameBranch T v z (cmp z) := by
    intro z h
    have : cmp z = h.choose := by simp only [cmp, dif_pos h]
    rw [this]
    exact h.choose_spec
  have hcmpN : ∀ z ∈ X, cmp z ∈ N := fun z hz => (hcmp z ((hX z).mp hz).2).1
  have hnev : ∀ w ∈ N, w ≠ v := fun w hw h => by
    have := hN w hw; rw [h] at this; exact T.loopless.irrefl _ this
  have hcmpw : ∀ w ∈ N, cmp w = w := by
    intro w hw
    have h := hcmp w ⟨w, hw, sameBranch_refl T (hnev w hw)⟩
    exact br_key hac hN _ w w h.1 h.2 hw (sameBranch_refl T (hnev w hw))
  have hsame : ∀ a ∈ X, ∀ b ∈ X, SameBranch T v a b → cmp a = cmp b := by
    intro a ha b hb hab
    have h1 := hcmp a ((hX a).mp ha).2
    have h2 := hcmp b ((hX b).mp hb).2
    exact br_key hac hN (cmp a) a (cmp b) h1.1 h1.2 h2.1 (hab.trans h2.2)
  have himg : X.image cmp = N := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hcmpN z hz
    · intro hw
      exact ⟨w, (hX w).mpr ⟨hnev w hw, w, hw, sameBranch_refl T (hnev w hw)⟩, hcmpw w hw⟩
  have hchunk : ∀ c ∈ N, #{z ∈ X | cmp z = c} = bs T v c := by
    intro c hc
    unfold bs
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hz, hzc⟩
      have h1 := hcmp z ((hX z).mp hz).2
      refine ⟨((hX z).mp hz).1, ?_⟩
      rw [← hzc]; exact h1.2
    · rintro ⟨hzv, hzc⟩
      have hzX : z ∈ X := (hX z).mpr ⟨hzv, c, hc, hzc⟩
      refine ⟨hzX, ?_⟩
      have h1 := hcmp z ((hX z).mp hzX).2
      exact br_key hac hN (cmp z) z c h1.1 h1.2 hc hzc
  obtain ⟨ρ, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := forest_chunk_data cmp X
  rw [himg] at h3 h5 h6 h7 h8 h9
  refine ⟨X, ρ, d, hX, h1, ?_, h3, h4, h5, h6, h7, ?_, ?_⟩
  · intro a b hab ha hb
    have haX := (h1 a).mp ha
    have hbX := (h1 b).mp hb
    have hav := ((hX a).mp haX).1
    have hbv := ((hX b).mp hbX).1
    exact h2 a haX b hbX (hsame a haX b hbX (sameBranch_of_adj hab hav hbv))
  · intro w hw
    rw [← hchunk w hw]
    exact h8 w hw
  · intro j hj
    obtain ⟨c, hc, hdc⟩ := h9 j hj
    exact ⟨c, hc, by rw [hdc, hchunk c hc]⟩

/-- Out-side labelling at a vertex `t` of an oriented tree. -/
theorem out_data {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T) (t : W) :
    ∃ (ρ : W → ℕ) (d : ℕ → ℕ),
      (∀ z, 0 < ρ z ↔ z ∈ outBranch D t) ∧
      (∀ a b, D.Adj a b → 0 < ρ a → 0 < ρ b → ρ a = ρ b) ∧
      (∀ K : ℕ, #{w | D.Adj t w} ≤ 4 → #(outBranch D t) ≤ K → 2 * d 0 ≤ K + 2 →
        d 0 + 2 * d 1 ≤ K + 2 → d 0 + d 1 + 2 * d 2 ≤ K + 2 →
        d 0 + d 1 + d 2 + 2 * d 3 ≤ K + 2 →
        ∀ i : ℕ, 0 < i →
          #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ K + 2 ∧
          #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ K) ∧
      (d 1 ≤ d 0 ∧ d 2 ≤ d 1 ∧ d 3 ≤ d 2) ∧
      (#{w | D.Adj t w} ≤ 4 → #(outBranch D t) = d 0 + d 1 + d 2 + d 3) ∧
      (∀ j, j < #{w | D.Adj t w} → 1 ≤ d j) ∧
      (∀ j, #{w | D.Adj t w} ≤ j → d j = 0) ∧
      (∀ w, D.Adj t w → bs T t w ≤ d 0) ∧
      (∀ j, j < #{w | D.Adj t w} → ∃ w, D.Adj t w ∧ d j = bs T t w) := by
  classical
  obtain ⟨X, ρ, d, hX, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := branch_labeling_data hT t
    (univ.filter (fun w => D.Adj t w)) (fun w hw => hO.1 _ _ (mem_filter.mp hw).2)
  have hXeq : X = outBranch D t := by
    ext z
    rw [hX, root_mem_outBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  subst hXeq
  refine ⟨ρ, d, h1, fun a b hab ha hb => h2 a b (hO.1 _ _ hab) ha hb, h3, h4, h5, h6, h7, ?_, ?_⟩
  · intro w hw
    exact h8 w (by simpa using hw)
  · intro j hj
    obtain ⟨w, hw, hd⟩ := h9 j hj
    exact ⟨w, by simpa using hw, hd⟩

/-- In-side labelling at a vertex `t` of an oriented tree. -/
theorem in_data {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T) (t : W) :
    ∃ (ρ : W → ℕ) (d : ℕ → ℕ),
      (∀ z, 0 < ρ z ↔ z ∈ inBranch D t) ∧
      (∀ a b, D.Adj a b → 0 < ρ a → 0 < ρ b → ρ a = ρ b) ∧
      (∀ K : ℕ, #{w | D.Adj w t} ≤ 4 → #(inBranch D t) ≤ K → 2 * d 0 ≤ K + 2 →
        d 0 + 2 * d 1 ≤ K + 2 → d 0 + d 1 + 2 * d 2 ≤ K + 2 →
        d 0 + d 1 + d 2 + 2 * d 3 ≤ K + 2 →
        ∀ i : ℕ, 0 < i →
          #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ K + 2 ∧
          #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ K) ∧
      (d 1 ≤ d 0 ∧ d 2 ≤ d 1 ∧ d 3 ≤ d 2) ∧
      (#{w | D.Adj w t} ≤ 4 → #(inBranch D t) = d 0 + d 1 + d 2 + d 3) ∧
      (∀ j, j < #{w | D.Adj w t} → 1 ≤ d j) ∧
      (∀ j, #{w | D.Adj w t} ≤ j → d j = 0) ∧
      (∀ w, D.Adj w t → bs T t w ≤ d 0) ∧
      (∀ j, j < #{w | D.Adj w t} → ∃ w, D.Adj w t ∧ d j = bs T t w) := by
  classical
  obtain ⟨X, ρ, d, hX, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := branch_labeling_data hT t
    (univ.filter (fun w => D.Adj w t)) (fun w hw => (hO.1 _ _ (mem_filter.mp hw).2).symm)
  have hXeq : X = inBranch D t := by
    ext z
    rw [hX, root_mem_inBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  subst hXeq
  refine ⟨ρ, d, h1, fun a b hab ha hb => h2 a b (hO.1 _ _ hab) ha hb, h3, h4, h5, h6, h7, ?_, ?_⟩
  · intro w hw
    exact h8 w (by simpa using hw)
  · intro j hj
    obtain ⟨w, hw, hd⟩ := h9 j hj
    exact ⟨w, by simpa using hw, hd⟩

/- ## Embedding from a root with prescribed demands -/

lemma embeds_of_root_fit {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (t : W) (v : V) (ρo ρi : W → ℕ)
    (hout : ∀ z, 0 < ρo z ↔ z ∈ outBranch D t) (hin : ∀ z, 0 < ρi z ↔ z ∈ inBranch D t)
    (hso : ∀ a b, D.Adj a b → 0 < ρo a → 0 < ρo b → ρo a = ρo b)
    (hsi : ∀ a b, D.Adj a b → 0 < ρi a → 0 < ρi b → ρi a = ρi b)
    (Ko Ki : ℕ) (hKo : Ko ≤ #{u | G.Adj v u}) (hKi : Ki ≤ #{u | G.Adj u v})
    (hco : ∀ i : ℕ, 0 < i →
      #{z | 0 < ρo z ∧ ρo z < i} + 2 * #{z | ρo z = i} ≤ Ko + 2 ∧
        #{z | 0 < ρo z ∧ ρo z ≤ i} ≤ Ko)
    (hci : ∀ i : ℕ, 0 < i →
      #{z | 0 < ρi z ∧ ρi z < i} + 2 * #{z | ρi z = i} ≤ Ki + 2 ∧
        #{z | 0 < ρi z ∧ ρi z ≤ i} ≤ Ki) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  have hdis : ∀ z, ρo z = 0 ∨ ρi z = 0 := by
    intro z
    by_contra h
    push Not at h
    exact Finset.disjoint_left.mp (root_disjoint hT hO t) ((hout z).mp (by omega))
      ((hin z).mp (by omega))
  have hzo : ρo t = 0 := by
    by_contra h
    exact ((root_mem_outBranch hO t t).mp ((hout t).mp (by omega))).1 rfl
  have hzi : ρi t = 0 := by
    by_contra h
    exact ((root_mem_inBranch hO t t).mp ((hin t).mp (by omega))).1 rfl
  have hnz : ∀ z, z ≠ t → 0 < ρo z ∨ 0 < ρi z := by
    intro z hz
    rcases root_union hT hO t z hz with h | h
    · exact Or.inl ((hout z).mpr h)
    · exact Or.inr ((hin z).mpr h)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : W → ℤ, ∀ z, ρ z = (ρo z : ℤ) - (ρi z : ℤ) := ⟨_, fun _ => rfl⟩
  have hρt : ρ t = 0 := by rw [hρdef, hzo, hzi]; simp
  have hρne : ∀ z, ρ z ≠ 0 → z ≠ t := fun z hz h => hz (h ▸ hρt)
  have hPo : #{z ∈ (univ \ ({t} : Finset W).image (fun _ : W => v)) | G.Adj v z} =
      #{u | G.Adj v u} := by
    congr 1
    ext z
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, Finset.image_singleton, mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hz => hG.1 v (hz ▸ h), h⟩
  have hPi : #{z ∈ (univ \ ({t} : Finset W).image (fun _ : W => v)) | G.Adj z v} =
      #{u | G.Adj u v} := by
    congr 1
    ext z
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, Finset.image_singleton, mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hz => hG.1 v (hz ▸ h), h⟩
  refine embeds_of_glue ih hW hD hG t {t} (mem_singleton_self t) (fun _ => v) ?_ ?_ ρ ?_ ?_ ?_
    ?_ ?_
  · intro a ha b hb _
    rw [mem_singleton] at ha hb
    rw [ha, hb]
  · intro a ha b hb hab
    rw [mem_singleton] at ha hb
    subst ha; subst hb
    exact absurd rfl (adj_ne_of_isOrientation hO hab)
  · intro z
    rw [mem_singleton]
    constructor
    · intro h
      by_contra hne
      have h1 := hnz z hne
      have h2 := hdis z
      rw [hρdef] at h
      omega
    · rintro rfl; exact hρt
  · intro a b hab ha hb
    have hat := hρne a ha
    have hbt := hρne b hb
    have hd1 := hdis a
    have hd2 := hdis b
    rcases hnz a hat with h | h
    · have hao : a ∈ outBranch D t := (hout a).mp h
      have hbo : b ∈ outBranch D t := root_out_adj hO hab hat hbt hao
      have hbp := (hout b).mpr hbo
      have := hso a b hab h hbp
      rw [hρdef, hρdef]
      omega
    · have hai : a ∈ inBranch D t := (hin a).mp h
      have hbi : b ∈ inBranch D t := root_in_adj hO hab hat hbt hai
      have hbp := (hin b).mpr hbi
      have := hsi a b hab h hbp
      rw [hρdef, hρdef]
      omega
  · intro a b hab ha hb
    rw [mem_singleton] at ha hb
    subst ha
    refine ⟨rfl, ?_⟩
    have hbo : b ∈ outBranch D a := root_out_of_adj hO hab
    have hp := (hout b).mpr hbo
    have hd := hdis b
    rw [hρdef]
    omega
  · intro a b hab ha hb
    rw [mem_singleton] at ha hb
    subst hb
    refine ⟨rfl, ?_⟩
    have hai : a ∈ inBranch D b := root_in_of_adj hO hab
    have hp := (hin a).mpr hai
    have hd := hdis a
    rw [hρdef]
    omega
  · intro i
    rw [hPo, hPi]
    constructor
    · intro hi
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi.le).symm⟩
      have hj : 0 < j := by exact_mod_cast hi
      obtain ⟨h1, h2⟩ := hco j hj
      have e1 : #{z | 0 < ρ z ∧ ρ z < (j : ℤ)} = #{z | 0 < ρo z ∧ ρo z < j} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
        have := hdis z; rw [hρdef]; omega
      have e2 : #{z | ρ z = (j : ℤ)} = #{z | ρo z = j} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
        have := hdis z; rw [hρdef]; omega
      have e3 : #{z | 0 < ρ z ∧ ρ z ≤ (j : ℤ)} = #{z | 0 < ρo z ∧ ρo z ≤ j} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
        have := hdis z; rw [hρdef]; omega
      rw [e1, e2, e3]
      omega
    · intro hi
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
      have hj : 0 < j := by omega
      obtain ⟨h1, h2⟩ := hci j hj
      have e1 : #{z | -(j : ℤ) < ρ z ∧ ρ z < 0} = #{z | 0 < ρi z ∧ ρi z < j} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
        have := hdis z; rw [hρdef]; omega
      have e2 : #{z | ρ z = -(j : ℤ)} = #{z | ρi z = j} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
        have := hdis z; rw [hρdef]; omega
      have e3 : #{z | -(j : ℤ) ≤ ρ z ∧ ρ z < 0} = #{z | 0 < ρi z ∧ ρi z ≤ j} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
        have := hdis z; rw [hρdef]; omega
      rw [e1, e2, e3]
      omega

/-- Numeric side condition: sorted chunk sizes fit under the demand `Ko`. -/
def SideOK (Ko x a Mo Lo : ℕ) : Prop :=
  ∀ d0 d1 d2 d3 : ℕ, d1 ≤ d0 → d2 ≤ d1 → d3 ≤ d2 →
    (0 < a → 1 ≤ d0) → (1 < a → 1 ≤ d1) → (2 < a → 1 ≤ d2) → (3 < a → 1 ≤ d3) →
    (a ≤ 0 → d0 = 0) → (a ≤ 1 → d1 = 0) → (a ≤ 2 → d2 = 0) → (a ≤ 3 → d3 = 0) →
    d0 ≤ Mo → Lo ≤ d0 → d0 + d1 + d2 + d3 = x →
    x ≤ Ko ∧ 2 * d0 ≤ Ko + 2 ∧ d0 + 2 * d1 ≤ Ko + 2 ∧ d0 + d1 + 2 * d2 ≤ Ko + 2 ∧
      d0 + d1 + d2 + 2 * d3 ≤ Ko + 2

lemma embeds_of_root_numeric {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = n)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (t : W) (v : V) (Ko Ki Mo Lo Mi Li : ℕ)
    (hKo : Ko ≤ #{u | G.Adj v u}) (hKi : Ki ≤ #{u | G.Adj u v})
    (hMo : ∀ w, D.Adj t w → bs T t w ≤ Mo) (hLo : Lo = 0 ∨ ∃ w, D.Adj t w ∧ Lo ≤ bs T t w)
    (hMi : ∀ w, D.Adj w t → bs T t w ≤ Mi) (hLi : Li = 0 ∨ ∃ w, D.Adj w t ∧ Li ≤ bs T t w)
    (ha : #{w | D.Adj t w} ≤ 4) (hb : #{w | D.Adj w t} ≤ 4)
    (hso : SideOK Ko #(outBranch D t) #{w | D.Adj t w} Mo Lo)
    (hsi : SideOK Ki #(inBranch D t) #{w | D.Adj w t} Mi Li) : Embeds D G := by
  classical
  obtain ⟨ρo, d, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := out_data hT hO t
  obtain ⟨ρi, e, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := in_data hT hO t
  have hmaxo : d 0 ≤ Mo := by
    rcases Nat.eq_zero_or_pos #{w | D.Adj t w} with h | h
    · rw [o7 0 (by omega)]; omega
    · obtain ⟨w, hw, hd⟩ := o9 0 h
      rw [hd]; exact hMo w hw
  have hmaxi : e 0 ≤ Mi := by
    rcases Nat.eq_zero_or_pos #{w | D.Adj w t} with h | h
    · rw [i7 0 (by omega)]; omega
    · obtain ⟨w, hw, hd⟩ := i9 0 h
      rw [hd]; exact hMi w hw
  have hmino : Lo ≤ d 0 := by
    rcases hLo with h | ⟨w, hw, hl⟩
    · omega
    · exact hl.trans (o8 w hw)
  have hmini : Li ≤ e 0 := by
    rcases hLi with h | ⟨w, hw, hl⟩
    · omega
    · exact hl.trans (i8 w hw)
  have hok := hso (d 0) (d 1) (d 2) (d 3) o4.1 o4.2.1 o4.2.2 (fun h => o6 0 h) (fun h => o6 1 h)
    (fun h => o6 2 h) (fun h => o6 3 h) (fun h => o7 0 h) (fun h => o7 1 h) (fun h => o7 2 h)
    (fun h => o7 3 h) hmaxo hmino (o5 ha).symm
  have hoki := hsi (e 0) (e 1) (e 2) (e 3) i4.1 i4.2.1 i4.2.2 (fun h => i6 0 h) (fun h => i6 1 h)
    (fun h => i6 2 h) (fun h => i6 3 h) (fun h => i7 0 h) (fun h => i7 1 h) (fun h => i7 2 h)
    (fun h => i7 3 h) hmaxi hmini (i5 hb).symm
  exact embeds_of_root_fit ih hW ⟨T, hT, hO⟩ hG t v ρo ρi o1 i1 o2 i2 Ko Ki hKo hKi
    (o3 Ko ha hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2)
    (i3 Ki hb hoki.1 hoki.2.1 hoki.2.2.1 hoki.2.2.2.1 hoki.2.2.2.2)

/- ## The tree analysis at `n = 10` -/

structure TenCtx {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]
    (T : SimpleGraph W) (vlo vhi : V) : Prop where
  ih : ∀ m, 2 ≤ m → m < 10 →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G
  hW : Fintype.card W = 10
  hT : T.IsTree
  hO : D.IsOrientation T
  hG : G.IsTournament
  lo_out : 4 ≤ #{u | G.Adj vlo u}
  lo_in : 12 ≤ #{u | G.Adj u vlo}
  hi_out : 10 ≤ #{u | G.Adj vhi u}
  hi_in : 4 ≤ #{u | G.Adj u vhi}
  deg4 : ∀ t : W, #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4

section Cases

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} {vlo vhi : V}

omit [DecidableEq W] [DecidableRel D.Adj] in
lemma bs_le_out (hO : D.IsOrientation T) {t w : W} (h : D.Adj t w) :
    bs T t w ≤ #(outBranch D t) := by
  classical
  unfold bs
  apply card_le_card
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz
  exact (root_mem_outBranch hO t z).mpr ⟨hz.1, w, h, hz.2⟩

omit [DecidableEq W] [DecidableRel D.Adj] in
lemma bs_le_in (hO : D.IsOrientation T) {t w : W} (h : D.Adj w t) :
    bs T t w ≤ #(inBranch D t) := by
  classical
  unfold bs
  apply card_le_card
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz
  exact (root_mem_inBranch hO t z).mpr ⟨hz.1, w, h, hz.2⟩

lemma TenCtx.sum_xy (C : TenCtx D G T vlo vhi) (t : W) :
    #(outBranch D t) + #(inBranch D t) = 9 := by
  have := root_card_sum C.hT C.hO C.hW t
  omega

lemma TenCtx.hostLo (C : TenCtx D G T vlo vhi) (t : W) (Mo Lo Mi Li : ℕ)
    (hMo : ∀ w, D.Adj t w → bs T t w ≤ Mo) (hLo : Lo = 0 ∨ ∃ w, D.Adj t w ∧ Lo ≤ bs T t w)
    (hMi : ∀ w, D.Adj w t → bs T t w ≤ Mi) (hLi : Li = 0 ∨ ∃ w, D.Adj w t ∧ Li ≤ bs T t w)
    (hso : SideOK 4 #(outBranch D t) #{w | D.Adj t w} Mo Lo)
    (hsi : SideOK 12 #(inBranch D t) #{w | D.Adj w t} Mi Li) : Embeds D G := by
  have := C.deg4 t
  exact embeds_of_root_numeric C.ih C.hT C.hO C.hW C.hG t vlo 4 12 Mo Lo Mi Li C.lo_out C.lo_in
    hMo hLo hMi hLi (by omega) (by omega) hso hsi

lemma TenCtx.hostHi (C : TenCtx D G T vlo vhi) (t : W) (Mo Lo Mi Li : ℕ)
    (hMo : ∀ w, D.Adj t w → bs T t w ≤ Mo) (hLo : Lo = 0 ∨ ∃ w, D.Adj t w ∧ Lo ≤ bs T t w)
    (hMi : ∀ w, D.Adj w t → bs T t w ≤ Mi) (hLi : Li = 0 ∨ ∃ w, D.Adj w t ∧ Li ≤ bs T t w)
    (hso : SideOK 10 #(outBranch D t) #{w | D.Adj t w} Mo Lo)
    (hsi : SideOK 4 #(inBranch D t) #{w | D.Adj w t} Mi Li) : Embeds D G := by
  have := C.deg4 t
  exact embeds_of_root_numeric C.ih C.hT C.hO C.hW C.hG t vhi 10 4 Mo Lo Mi Li C.hi_out C.hi_in
    hMo hLo hMi hLi (by omega) (by omega) hso hsi

/-- A neighbour `u` of `c` whose branch at `c` has `4` vertices and lies on the out-side of `c`:
at `u` the branch of `c` has `6` vertices and lies on the in-side. -/
lemma TenCtx.u0_lo (C : TenCtx D G T vlo vhi) (c u : W) (hcu : D.Adj c u)
    (h4 : bs T c u = 4) : Embeds D G := by
  have hTcu : T.Adj c u := C.hO.1 _ _ hcu
  have hadd := bs_add C.hT hTcu
  rw [C.hW] at hadd
  have hcn : ¬ D.Adj u c := root_asymm C.hO hcu
  have hMo : ∀ w, D.Adj u w → bs T u w ≤ 3 := by
    intro w hw
    have hwc : w ≠ c := by rintro rfl; exact hcn hw
    have := bs_lt C.hT hTcu (C.hO.1 _ _ hw) hwc
    omega
  have hMi : ∀ w, D.Adj w u → bs T u w ≤ 6 := by
    intro w hw
    by_cases hwc : w = c
    · subst hwc; omega
    · have := bs_lt C.hT hTcu (C.hO.1 _ _ hw).symm hwc
      omega
  have hy := bs_le_in C.hO hcu
  have hxy := C.sum_xy u
  have hdeg := C.deg4 u
  exact C.hostLo u 3 0 6 6 hMo (Or.inl rfl) hMi (Or.inr ⟨c, hcu, by omega⟩)
    (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)

lemma TenCtx.u0_hi (C : TenCtx D G T vlo vhi) (c u : W) (hcu : D.Adj u c)
    (h4 : bs T c u = 4) : Embeds D G := by
  have hTcu : T.Adj c u := (C.hO.1 _ _ hcu).symm
  have hadd := bs_add C.hT hTcu
  rw [C.hW] at hadd
  have hcn : ¬ D.Adj c u := root_asymm C.hO hcu
  have hMi : ∀ w, D.Adj w u → bs T u w ≤ 3 := by
    intro w hw
    have hwc : w ≠ c := by rintro rfl; exact hcn hw
    have := bs_lt C.hT hTcu (C.hO.1 _ _ hw).symm hwc
    omega
  have hMo : ∀ w, D.Adj u w → bs T u w ≤ 6 := by
    intro w hw
    by_cases hwc : w = c
    · subst hwc; omega
    · have := bs_lt C.hT hTcu (C.hO.1 _ _ hw) hwc
      omega
  have hy := bs_le_out C.hO hcu
  have hxy := C.sum_xy u
  have hdeg := C.deg4 u
  exact C.hostHi u 6 6 3 0 hMo (Or.inr ⟨c, hcu, by omega⟩) hMi (Or.inl rfl)
    (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)

lemma TenCtx.centroid_not9 (C : TenCtx D G T vlo vhi) (c : W)
    (hc5 : ∀ w, T.Adj c w → bs T c w ≤ 5) (hx : #(outBranch D c) ≠ 9) : Embeds D G := by
  have hMo : ∀ w, D.Adj c w → bs T c w ≤ 5 := fun w h => hc5 w (C.hO.1 _ _ h)
  have hMi : ∀ w, D.Adj w c → bs T c w ≤ 5 := fun w h => hc5 w (C.hO.1 _ _ h).symm
  have hxy := C.sum_xy c
  have hdeg := C.deg4 c
  by_cases h3 : #(outBranch D c) ≤ 3
  · exact C.hostLo c 5 0 5 0 hMo (Or.inl rfl) hMi (Or.inl rfl) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)
  by_cases h68 : 6 ≤ #(outBranch D c)
  · exact C.hostHi c 5 0 5 0 hMo (Or.inl rfl) hMi (Or.inl rfl) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)
  by_cases h4 : #(outBranch D c) = 4
  · by_cases hs : ∀ w, D.Adj c w → bs T c w ≤ 3
    · exact C.hostLo c 3 0 5 0 hs (Or.inl rfl) hMi (Or.inl rfl) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)
    · push Not at hs
      obtain ⟨w, hw, hbw⟩ := hs
      have := bs_le_out C.hO hw
      exact C.u0_lo c w hw (by omega)
  · have h5 : #(outBranch D c) = 5 := by omega
    by_cases hs : ∀ w, D.Adj w c → bs T c w ≤ 3
    · exact C.hostHi c 5 0 3 0 hMo (Or.inl rfl) hs (Or.inl rfl) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)
    · push Not at hs
      obtain ⟨w, hw, hbw⟩ := hs
      have := bs_le_in C.hO hw
      exact C.u0_hi c w hw (by omega)

lemma TenCtx.centroid_9 (C : TenCtx D G T vlo vhi) (c : W)
    (hc5 : ∀ w, T.Adj c w → bs T c w ≤ 5) (hx : #(outBranch D c) = 9) : Embeds D G := by
  have hMo : ∀ w, D.Adj c w → bs T c w ≤ 5 := fun w h => hc5 w (C.hO.1 _ _ h)
  have hMi : ∀ w, D.Adj w c → bs T c w ≤ 5 := fun w h => hc5 w (C.hO.1 _ _ h).symm
  have hxy := C.sum_xy c
  have hdeg := C.deg4 c
  by_cases ha3 : 3 ≤ #{w | D.Adj c w}
  · exact C.hostHi c 5 0 5 0 hMo (Or.inl rfl) hMi (Or.inl rfl) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega) (by intro d0 d1 d2 d3 h1 h2 h3 p0 p1 p2 p3 z0 z1 z2 z3 m l s; omega)
  · obtain ⟨_, d, _, _, _, o4, o5, o6, o7, o8, o9⟩ := out_data C.hT C.hO c
    have hsum := o5 (by omega)
    have hpos : 0 < #{w | D.Adj c w} := by
      by_contra h
      have := o7 0 (by omega)
      have := o7 1 (by omega)
      have := o7 2 (by omega)
      have := o7 3 (by omega)
      omega
    obtain ⟨w, hw, hd⟩ := o9 0 hpos
    have hbw := hMo w hw
    have h2 := o7 2 (by omega)
    have h3 := o7 3 (by omega)
    have hbw5 : bs T c w = 5 := by
      have := o4.1
      omega
    have hTcw : T.Adj c w := C.hO.1 _ _ hw
    have hadd := bs_add C.hT hTcw
    rw [C.hW] at hadd
    have hc5' : ∀ u, T.Adj w u → bs T w u ≤ 5 := by
      intro u hu
      by_cases huc : u = c
      · subst huc; omega
      · have := bs_lt C.hT hTcw hu huc
        omega
    have hy := bs_le_in C.hO hw
    have hxy' := C.sum_xy w
    exact C.centroid_not9 w hc5' (by omega)

theorem TenCtx.embeds (C : TenCtx D G T vlo vhi) : Embeds D G := by
  obtain ⟨c, hc⟩ := exists_centroid C.hT C.hW
  by_cases hx : #(outBranch D c) = 9
  · exact C.centroid_9 c hc hx
  · exact C.centroid_not9 c hc hx

end Cases

/- ## Score reduction -/

lemma sum_outdeg {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 18) : ∑ v : V, #{u | G.Adj v u} = 153 := by
  have hsum : ∑ u : V, #{z | G.Adj u z} = ∑ z : V, #{u | G.Adj u z} := by
    simp only [card_filter]; exact sum_comm
  have htot : ∀ u : V, #{z | G.Adj u z} + #{z | G.Adj z u} = 17 := by
    intro u
    have := out_add_in hG u
    omega
  have hboth : ∑ u : V, #{z | G.Adj u z} + ∑ u : V, #{z | G.Adj z u} = 18 * 17 := by
    rw [← sum_add_distrib, sum_congr rfl (fun u _ => htot u), sum_const, card_univ, hV,
      smul_eq_mul]
  omega

theorem embeds_ten_of_low_out_vertex
    (ih : ∀ m, 2 ≤ m → m < 10 →
      ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
        Fintype.card W' = m → IsOrientedTree D' →
        ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
          Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = 10) (hD : IsOrientedTree D)
    (hL : 4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (hcore : 5 ≤ 10 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 18) (hG : G.IsTournament)
    (hdeg : ∀ v : V, 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 13)
    (vlo : V) (hlo : #{u | G.Adj vlo u} ≤ 5) : Embeds D G := by
  classical
  have hV' : Fintype.card V = 2 * 10 - 2 := by omega
  by_cases hdeg4 : ∀ t : W, #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4
  · by_cases h9 : ∀ v : V, #{u | G.Adj v u} ≤ 9
    · -- few exceptional vertices
      have hsum := sum_outdeg hG hV
      have hpt : ∀ v : V, #{u | G.Adj v u} +
          2 * (if (#{u | G.Adj v u} ≠ 10 - 2 ∧ #{u | G.Adj v u} ≠ 10 - 1) then 1 else 0) +
          2 * (if v = vlo then 1 else 0) ≤ 9 := by
        intro v
        have h9v := h9 v
        by_cases hP : (#{u | G.Adj v u} ≠ 10 - 2 ∧ #{u | G.Adj v u} ≠ 10 - 1)
        · by_cases hv : v = vlo
          · have h5 : #{u | G.Adj v u} ≤ 5 := hv ▸ hlo
            rw [if_pos hP, if_pos hv]; omega
          · rw [if_pos hP, if_neg hv]; omega
        · by_cases hv : v = vlo
          · exfalso; apply hP
            have h5 : #{u | G.Adj v u} ≤ 5 := hv ▸ hlo
            omega
          · rw [if_neg hP, if_neg hv]; omega
      have hle : ∑ v : V, (#{u | G.Adj v u} +
          2 * (if (#{u | G.Adj v u} ≠ 10 - 2 ∧ #{u | G.Adj v u} ≠ 10 - 1) then 1 else 0) +
          2 * (if v = vlo then 1 else 0)) ≤ ∑ _v : V, 9 := sum_le_sum (fun v _ => hpt v)
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, hV,
        smul_eq_mul, hsum] at hle
      have hBc : ∑ v : V, (if (#{u | G.Adj v u} ≠ 10 - 2 ∧ #{u | G.Adj v u} ≠ 10 - 1)
          then 1 else 0) = #{v | (#{u | G.Adj v u} ≠ 10 - 2 ∧ #{u | G.Adj v u} ≠ 10 - 1)} :=
        (card_filter _ _).symm
      have hvc : ∑ v : V, (if v = vlo then 1 else 0) = 1 := by simp
      rw [hBc, hvc] at hle
      exact SumnerFewExc.few_branch 10 D hW hD (by omega) G hV' hG (by omega)
    · push Not at h9
      obtain ⟨vhi, hvhi⟩ := h9
      obtain ⟨T, hT, hO⟩ := hD
      have h1 := out_add_in hG vlo
      have h2 := out_add_in hG vhi
      have h3 := hdeg vhi
      exact TenCtx.embeds (vlo := vlo) (vhi := vhi) ⟨ih, hW, hT, hO, hG, (hdeg vlo).1, by omega,
        by omega, by omega, hdeg4⟩
  · push Not at hdeg4
    obtain ⟨t, ht⟩ := hdeg4
    exact embeds_of_degree_ge_half (n := 10) (by norm_num) ih hW hD hV' hG t (by omega)

/-- **Order ten, outside the band `[6, 11]`.** An oriented tree on `10` vertices with exactly five
leaves, which is neither an out- nor an in-arborescence, embeds in every tournament on `18`
vertices that has a vertex with out-degree below `6` or above `11`, given the induction hypothesis
for smaller orders. -/
theorem embeds_order_ten_unbalanced
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = 10) (hD : IsOrientedTree D)
    (hnotIn : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1)
    (hnotOut : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj w z} = 1)
    (hL : 4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (hcore : 5 ≤ 10 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (ih : ∀ m, 2 ≤ m → m < 10 →
      ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
        Fintype.card W' = m → IsOrientedTree D' →
        ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
          Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 18) (hG : G.IsTournament)
    (hx : ∃ x : V, #{u | G.Adj x u} < 6 ∨ 11 < #{u | G.Adj x u}) : Embeds D G := by
  classical
  have hV' : Fintype.card V = 2 * 10 - 2 := by omega
  by_cases hlow : ∃ x : V, #{u | G.Adj u x} ≤ 3 ∨ #{u | G.Adj x u} ≤ 3
  · exact embeds_of_min_semidegree_le_three (n := 10) (by norm_num) ih hW hD hnotIn hnotOut
      hV' hG hlow
  · push Not at hlow
    have hdeg : ∀ v : V, 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 13 := by
      intro v
      have h1 := out_add_in hG v
      have h2 := hlow v
      omega
    obtain ⟨x, hx | hx⟩ := hx
    · exact embeds_ten_of_low_out_vertex ih hW hD hL hcore hV hG hdeg x (by omega)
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
      refine embeds_ten_of_low_out_vertex ih hW hDr (by rw [hLset]; exact hL)
        (by rw [hLset]; exact hcore) hV hGr ?_ x ?_
      · intro v
        have h1 := out_add_in hG v
        have h2 := hlow v
        change 4 ≤ #{u | G.Adj u v} ∧ #{u | G.Adj u v} ≤ 13
        omega
      · have h1 := out_add_in hG x
        change #{u | G.Adj u x} ≤ 5
        omega

end SumnerOrderTen
