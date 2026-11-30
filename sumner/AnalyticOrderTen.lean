import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib

/-!
# Low-degree vertices and root splits for Sumner's universal tournament conjecture

Self-contained: only the statement file of the conjecture and Mathlib are imported.
-/

namespace SumnerLowDegree

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

/- # Part 1: the arc-split lemma (from `ArcSplit.lean`) -/

/- ## Helpers -/

lemma adj_ne_of_isOrientation {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (h : D.Adj u v) : u ≠ v :=
  T.ne_of_adj (hO.1 u v h)

lemma embeds_of_le_subdigraph {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D1 D2 : Digraph W} {G : Digraph V} (hle : ∀ u v, D1.Adj u v → D2.Adj u v)
    (hemb : Embeds D2 G) : Embeds D1 G := by
  obtain ⟨f, hf⟩ := hemb
  exact ⟨⟨f.toFun, fun h => f.map_adj' (hle _ _ h)⟩, hf⟩

lemma isTournament_induce {V : Type*} {G : Digraph V} (hG : G.IsTournament) (S : Finset V) :
    (⟨fun u v : S => G.Adj u.1 v.1⟩ : Digraph S).IsTournament :=
  ⟨fun u => hG.1 u.1, fun u v huv => hG.2 u.1 v.1 (fun h => huv (Subtype.ext h))⟩

lemma exists_orientedTree_of_acyclic {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (D : Digraph W) {H : SimpleGraph W} (hH : H.IsAcyclic) (hO : D.IsOrientation H) :
    ∃ D' : Digraph W, (∀ u v, D.Adj u v → D'.Adj u v) ∧ IsOrientedTree D' := by
  classical
  have htop : (⊤ : SimpleGraph W).Connected := SimpleGraph.connected_top
  obtain ⟨F, hHF, _, hFtree⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  let e := Fintype.equivFin W
  let D' : Digraph W := ⟨fun u v =>
    if H.Adj u v then D.Adj u v
    else F.Adj u v ∧ (e u).val < (e v).val⟩
  refine ⟨D', ?_, F, hFtree, ?_, ?_⟩
  · intro u v huv
    have hHuv : H.Adj u v := hO.1 u v huv
    simp [D', hHuv, huv]
  · intro u v huv
    dsimp [D'] at huv
    split_ifs at huv with hHuv
    · exact hHF hHuv
    · exact huv.1
  · intro u v hFuv
    dsimp [D']
    by_cases hHuv : H.Adj u v
    · have hHvu : H.Adj v u := hHuv.symm
      simp only [hHuv, hHvu, ↓reduceIte]
      exact hO.2 u v hHuv
    · have hHvu : ¬ H.Adj v u := fun h => hHuv h.symm
      have hFvu : F.Adj v u := hFuv.symm
      have hne : u ≠ v := F.ne_of_adj hFuv
      have hne' : (e u).val ≠ (e v).val := fun h => hne (e.injective (Fin.ext h))
      simp only [hHuv, hHvu, ↓reduceIte, hFuv, hFvu, true_and]
      omega

lemma embeds_induced_forest_of_ih {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} (hD : IsOrientedTree D)
    {A : Finset W} (hA_pos : 1 ≤ A.card) (hA_lt : A.card < n)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} (hG : G.IsTournament)
    {U : Finset V} (hU_pos : 1 ≤ U.card) (hU_ge : 2 * A.card - 2 ≤ U.card) :
    Embeds (⟨fun x y : A => D.Adj x.1 y.1⟩ : Digraph A)
           (⟨fun x y : U => G.Adj x.1 y.1⟩ : Digraph U) := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  by_cases hA1 : A.card = 1
  · obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    refine ⟨⟨fun _ => ⟨u0, hu0⟩, ?_⟩, ?_⟩
    · intro x y hxy
      have hne : x.1 ≠ y.1 := adj_ne_of_isOrientation hO hxy
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hA1
      have hx : x.1 = w0 := by simpa [hw0] using x.2
      have hy : y.1 = w0 := by simpa [hw0] using y.2
      exact absurd (hx.trans hy.symm) hne
    · intro x y _
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hA1
      exact Subtype.ext (by
        have hx : x.1 = w0 := by simpa [hw0] using x.2
        have hy : y.1 = w0 := by simpa [hw0] using y.2
        exact hx.trans hy.symm)
  · have hA2 : 2 ≤ A.card := by omega
    have hAne : Nonempty A := (Finset.card_pos.mp (by omega)).to_subtype
    let DA : Digraph A := ⟨fun x y => D.Adj x.1 y.1⟩
    let TA : SimpleGraph A := T.induce (A : Set W)
    have hTA : TA.IsAcyclic := hT.isAcyclic.induce _
    have hOA : DA.IsOrientation TA := ⟨fun x y h => hO.1 x.1 y.1 h, fun x y h => hO.2 x.1 y.1 h⟩
    obtain ⟨DA', hle, hDA'_tree⟩ := exists_orientedTree_of_acyclic DA hTA hOA
    obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU_ge
    let GU' : Digraph U' := ⟨fun x y => G.Adj x.1 y.1⟩
    have hGU' : GU'.IsTournament := isTournament_induce hG U'
    have hcardA : Fintype.card A = A.card := Fintype.card_coe A
    have hcardU' : Fintype.card U' = 2 * A.card - 2 := by rw [Fintype.card_coe, hU'card]
    have hemb' : Embeds DA' GU' := ih A.card hA2 hA_lt DA' hcardA hDA'_tree GU' hcardU' hGU'
    have hembA : Embeds DA GU' := embeds_of_le_subdigraph hle hemb'
    obtain ⟨f, hf⟩ := hembA
    refine ⟨⟨fun x => ⟨(f x).1, hU'sub (f x).2⟩, fun h => f.map_adj' h⟩, ?_⟩
    intro x y hxy
    have hval : (f x).1 = (f y).1 := congrArg (fun z : U => z.1) hxy
    exact hf (Subtype.ext hval)

/-- Chunks `1, 2, …, m` (the fibres of `κ`) are embedded one after another inside `S`: chunk `i`
goes, by induction, into `2 c_i - 2` vertices of `S` not used by the earlier chunks. -/
lemma embeds_chunks {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v0 : V) (S : Finset V) (κ : W → ℕ) (t : W) (ht : κ t = 0)
    (hsame : ∀ x y, D.Adj x y → 0 < κ x → 0 < κ y → κ x = κ y)
    (hcap : ∀ i, 0 < i → #{w | 0 < κ w ∧ κ w < i} + 2 * #{w | κ w = i} ≤ S.card + 2 ∧
      #{w | 0 < κ w ∧ κ w ≤ i} ≤ S.card) :
    ∀ m : ℕ, ∃ φ : W → V, (∀ w, 0 < κ w → κ w ≤ m → φ w ∈ S) ∧
      (∀ x y, 0 < κ x → κ x ≤ m → 0 < κ y → κ y ≤ m → φ x = φ y → x = y) ∧
      (∀ x y, 0 < κ x → κ x ≤ m → 0 < κ y → κ y ≤ m → D.Adj x y → G.Adj (φ x) (φ y)) := by
  classical
  intro m
  induction m with
  | zero =>
    exact ⟨fun _ => v0, fun w h1 h2 => by omega, fun x y h1 h2 => by omega,
      fun x y h1 h2 => by omega⟩
  | succ m ihm =>
    obtain ⟨φ, hφS, hφinj, hφadj⟩ := ihm
    obtain ⟨X, hXdef⟩ : ∃ X : Finset W, X = ({w | κ w = m + 1} : Finset W) := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P : Finset W, P = ({w | 0 < κ w ∧ κ w ≤ m} : Finset W) := ⟨_, rfl⟩
    obtain ⟨U, hUdef⟩ : ∃ U : Finset V, U = S \ P.image φ := ⟨_, rfl⟩
    have hPX : #{w | 0 < κ w ∧ κ w < m + 1} = P.card := by
      rw [hPdef]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
    obtain ⟨hc1, hc2⟩ := hcap (m + 1) (by omega)
    have hXc : #{w | κ w = m + 1} = X.card := by rw [hXdef]
    have hUmem : ∀ x, x ∈ U ↔ x ∈ S ∧ x ∉ P.image φ := by intro x; rw [hUdef, mem_sdiff]
    have hPX2 : #{w | 0 < κ w ∧ κ w ≤ m + 1} = P.card + X.card := by
      rw [hPdef, hXdef, ← card_union_of_disjoint]
      · congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    have hU : S.card - P.card ≤ U.card := by
      rw [hUdef]
      have := le_card_sdiff (P.image φ) S
      have := card_image_le (s := P) (f := φ)
      omega
    by_cases hX0 : X.card = 0
    · have hnotX : ∀ w, κ w ≠ m + 1 := by
        intro w h
        have hw : w ∈ X := by rw [hXdef]; simp [h]
        rw [card_eq_zero] at hX0; rw [hX0] at hw; simp at hw
      refine ⟨φ, ?_, ?_, ?_⟩
      · intro w hw1 hw2
        have := hnotX w
        exact hφS w hw1 (by omega)
      · intro x y hx1 hx2 hy1 hy2 hxy
        have := hnotX x; have := hnotX y
        exact hφinj x y hx1 (by omega) hy1 (by omega) hxy
      · intro x y hx1 hx2 hy1 hy2 hxy
        have := hnotX x; have := hnotX y
        exact hφadj x y hx1 (by omega) hy1 (by omega) hxy
    · have htX : t ∉ X := by simp [hXdef, ht]
      have hXlt : X.card < n := by
        have : X ⊆ univ.erase t := fun w hw => mem_erase.mpr ⟨fun h => htX (h ▸ hw), mem_univ _⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_univ _), card_univ, hW] at this
        have : 0 < n := by
          have := Fintype.card_pos_iff.mpr ⟨t⟩; omega
        omega
      obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := X) (by omega) hXlt hG (U := U)
        (by omega) (by omega)
      let φ' : W → V := fun w => if h : w ∈ X then (f ⟨w, h⟩).1 else φ w
      have hfU : ∀ (w : W) (h : w ∈ X), (f ⟨w, h⟩).1 ∈ S ∧ (f ⟨w, h⟩).1 ∉ P.image φ :=
        fun w h => (hUmem _).mp (f ⟨w, h⟩).2
      refine ⟨φ', ?_, ?_, ?_⟩
      · intro w hw1 hw2
        by_cases h : w ∈ X
        · simp only [φ', dif_pos h]; exact (hfU w h).1
        · simp only [φ', dif_neg h]
          have : κ w ≠ m + 1 := fun h' => h (by simp [hXdef, h'])
          exact hφS w hw1 (by omega)
      · intro x y hx1 hx2 hy1 hy2 hxy
        by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
        · simp only [φ', dif_pos hx, dif_pos hy] at hxy
          have := hf (Subtype.ext hxy); exact congrArg Subtype.val this
        · exfalso
          simp only [φ', dif_pos hx, dif_neg hy] at hxy
          have h1 := (hfU x hx).2; rw [hxy] at h1
          have hy' : κ y ≠ m + 1 := fun h' => hy (by simp [hXdef, h'])
          exact h1 (mem_image.mpr ⟨y, by simp [hPdef]; omega, rfl⟩)
        · exfalso
          simp only [φ', dif_neg hx, dif_pos hy] at hxy
          have h1 := (hfU y hy).2; rw [← hxy] at h1
          have hx' : κ x ≠ m + 1 := fun h' => hx (by simp [hXdef, h'])
          exact h1 (mem_image.mpr ⟨x, by simp [hPdef]; omega, rfl⟩)
        · simp only [φ', dif_neg hx, dif_neg hy] at hxy
          have hx' : κ x ≠ m + 1 := fun h' => hx (by simp [hXdef, h'])
          have hy' : κ y ≠ m + 1 := fun h' => hy (by simp [hXdef, h'])
          exact hφinj x y hx1 (by omega) hy1 (by omega) hxy
      · intro x y hx1 hx2 hy1 hy2 hxy
        have hk := hsame x y hxy hx1 hy1
        by_cases hx : x ∈ X
        · have hy : y ∈ X := by simp [hXdef] at hx ⊢; omega
          simp only [φ', dif_pos hx, dif_pos hy]
          exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
        · have hy : y ∉ X := by simp [hXdef] at hx ⊢; omega
          simp only [φ', dif_neg hx, dif_neg hy]
          have hx' : κ x ≠ m + 1 := fun h' => hx (by simp [hXdef, h'])
          exact hφadj x y hx1 (by omega) hy1 (by omega) hxy

/- ## One side of the split -/

/-- **One side.** Let `ρ : W → ℤ` label some vertices of the tree by nonzero chunk numbers
(`ρ t = 0` for at least one vertex `t`; arcs between labelled vertices stay inside one chunk).
If the positive chunks pack into the out-neighbours of `v` inside `U` and the negative chunks pack
into the in-neighbours of `v` inside `U`, there is a map `g` which is injective and
arc-preserving on the labelled vertices, sends positive chunks into `U ∩ N⁺(v)` and negative
chunks into `U ∩ N⁻(v)`. -/
lemma exists_side_map {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (t : W) (v : V) (U : Finset V) (ρ : W → ℤ) (hρt : ρ t = 0)
    (hsame : ∀ a b, D.Adj a b → ρ a ≠ 0 → ρ b ≠ 0 → ρ a = ρ b)
    (hcap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ #{z ∈ U | G.Adj v z} + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ #{z ∈ U | G.Adj v z}) ∧
      (i < 0 → #{z | i < ρ z ∧ ρ z < 0} + 2 * #{z | ρ z = i} ≤ #{z ∈ U | G.Adj z v} + 2 ∧
        #{z | i ≤ ρ z ∧ ρ z < 0} ≤ #{z ∈ U | G.Adj z v})) :
    ∃ g : W → V,
      (∀ z, 0 < ρ z → g z ∈ U ∧ G.Adj v (g z)) ∧
      (∀ z, ρ z < 0 → g z ∈ U ∧ G.Adj (g z) v) ∧
      (∀ a b, ρ a ≠ 0 → ρ b ≠ 0 → g a = g b → a = b) ∧
      (∀ a b, ρ a ≠ 0 → ρ b ≠ 0 → D.Adj a b → G.Adj (g a) (g b)) := by
  classical
  -- out-side chunks
  obtain ⟨φp, hpS, hpinj, hpadj⟩ := embeds_chunks ih hW hD hG v ({z ∈ U | G.Adj v z} : Finset V)
    (fun w => (ρ w).toNat) t (by simp [hρt])
    (fun a b hab ha hb => by
      have := hsame a b hab (by omega) (by omega); omega)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := (hcap i).1 (by omega)
      have e1 : #{w | 0 < (ρ w).toNat ∧ (ρ w).toNat < i} = #{w | 0 < ρ w ∧ ρ w < (i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e2 : #{w | (ρ w).toNat = i} = #{w | ρ w = (i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e3 : #{w | 0 < (ρ w).toNat ∧ (ρ w).toNat ≤ i} = #{w | 0 < ρ w ∧ ρ w ≤ (i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      rw [e1, e2, e3]; exact ⟨h1, h2⟩)
    (univ.sup fun w => (ρ w).toNat)
  -- in-side chunks
  obtain ⟨φn, hnS, hninj, hnadj⟩ := embeds_chunks ih hW hD hG v ({z ∈ U | G.Adj z v} : Finset V)
    (fun w => (-ρ w).toNat) t (by simp [hρt])
    (fun a b hab ha hb => by
      have := hsame a b hab (by omega) (by omega); omega)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := (hcap (-(i : ℤ))).2 (by omega)
      have e1 : #{w | 0 < (-ρ w).toNat ∧ (-ρ w).toNat < i} = #{w | -(i : ℤ) < ρ w ∧ ρ w < 0} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e2 : #{w | (-ρ w).toNat = i} = #{w | ρ w = -(i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e3 : #{w | 0 < (-ρ w).toNat ∧ (-ρ w).toNat ≤ i} = #{w | -(i : ℤ) ≤ ρ w ∧ ρ w < 0} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      rw [e1, e2, e3]; exact ⟨h1, h2⟩)
    (univ.sup fun w => (-ρ w).toNat)
  have hpS' : ∀ z, 0 < ρ z → φp z ∈ U ∧ G.Adj v (φp z) := fun z hz =>
    mem_filter.mp (hpS z (by omega) (le_sup (f := fun w => (ρ w).toNat) (mem_univ z)))
  have hnS' : ∀ z, ρ z < 0 → φn z ∈ U ∧ G.Adj (φn z) v := fun z hz =>
    mem_filter.mp (hnS z (by omega) (le_sup (f := fun w => (-ρ w).toNat) (mem_univ z)))
  have hpinj' : ∀ a b, 0 < ρ a → 0 < ρ b → φp a = φp b → a = b := fun a b ha hb h =>
    hpinj a b (by omega) (le_sup (f := fun w => (ρ w).toNat) (mem_univ a)) (by omega)
      (le_sup (f := fun w => (ρ w).toNat) (mem_univ b)) h
  have hninj' : ∀ a b, ρ a < 0 → ρ b < 0 → φn a = φn b → a = b := fun a b ha hb h =>
    hninj a b (by omega) (le_sup (f := fun w => (-ρ w).toNat) (mem_univ a)) (by omega)
      (le_sup (f := fun w => (-ρ w).toNat) (mem_univ b)) h
  have hpadj' : ∀ a b, 0 < ρ a → 0 < ρ b → D.Adj a b → G.Adj (φp a) (φp b) := fun a b ha hb h =>
    hpadj a b (by omega) (le_sup (f := fun w => (ρ w).toNat) (mem_univ a)) (by omega)
      (le_sup (f := fun w => (ρ w).toNat) (mem_univ b)) h
  have hnadj' : ∀ a b, ρ a < 0 → ρ b < 0 → D.Adj a b → G.Adj (φn a) (φn b) := fun a b ha hb h =>
    hnadj a b (by omega) (le_sup (f := fun w => (-ρ w).toNat) (mem_univ a)) (by omega)
      (le_sup (f := fun w => (-ρ w).toNat) (mem_univ b)) h
  have hirr : ∀ a, ¬ G.Adj a a := hG.1
  have hanti : ∀ a b, G.Adj a b → ¬ G.Adj b a := fun a b h h' =>
    ((hG.2 a b (fun e => hirr a (e ▸ h))).mp h) h'
  obtain ⟨g, hg⟩ : ∃ g : W → V, ∀ z, g z = if 0 < ρ z then φp z else φn z := ⟨_, fun _ => rfl⟩
  have hgp : ∀ z, 0 < ρ z → g z = φp z := fun z hz => by rw [hg, if_pos hz]
  have hgn : ∀ z, ρ z < 0 → g z = φn z := fun z hz => by rw [hg, if_neg (by omega)]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro z hz; rw [hgp z hz]; exact hpS' z hz
  · intro z hz; rw [hgn z hz]; exact hnS' z hz
  · intro a b ha hb hab
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · rw [hgn a ha', hgn b hb'] at hab; exact hninj' a b ha' hb' hab
    · exfalso
      rw [hgn a ha', hgp b hb'] at hab
      have h1 := (hnS' a ha').2; rw [hab] at h1
      exact hanti _ _ h1 (hpS' b hb').2
    · exfalso
      rw [hgp a ha', hgn b hb'] at hab
      have h1 := (hpS' a ha').2; rw [hab] at h1
      exact hanti _ _ h1 (hnS' b hb').2
    · rw [hgp a ha', hgp b hb'] at hab; exact hpinj' a b ha' hb' hab
  · intro a b ha hb hab
    have he := hsame a b hab ha hb
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · have hb' : ρ b < 0 := by omega
      rw [hgn a ha', hgn b hb']; exact hnadj' a b ha' hb' hab
    · have hb' : 0 < ρ b := by omega
      rw [hgp a ha', hgp b hb']; exact hpadj' a b ha' hb' hab


/- ## Basic tournament facts -/

lemma adj_asymm {V : Type*} {G : Digraph V} (hG : G.IsTournament) {a b : V} (h : G.Adj a b) :
    ¬ G.Adj b a :=
  (hG.2 a b (by rintro rfl; exact hG.1 _ h)).mp h

lemma adj_or {V : Type*} {G : Digraph V} (hG : G.IsTournament) {a b : V} (hne : a ≠ b) :
    G.Adj a b ∨ G.Adj b a := by
  by_cases h : G.Adj a b
  · exact Or.inl h
  · exact Or.inr (not_not.mp fun h' => h ((hG.2 a b hne).mpr h'))

lemma out_add_in {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v : V) :
    #{u | G.Adj v u} + #{u | G.Adj u v} = Fintype.card V - 1 := by
  have hdisj : Disjoint (univ.filter fun u => G.Adj v u) (univ.filter fun u => G.Adj u v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact adj_asymm hG h1 h2
  have h : (univ.filter fun u => G.Adj v u) ∪ (univ.filter fun u => G.Adj u v) = univ.erase v := by
    ext u
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
    constructor
    · rintro (h | h)
      · rintro rfl; exact hG.1 _ h
      · rintro rfl; exact hG.1 _ h
    · intro hu
      exact adj_or hG (Ne.symm hu)
  rw [← card_union_of_disjoint hdisj, h, card_erase_of_mem (mem_univ _), card_univ]

/- ## Gluing a recursively embedded part to a chunk-packed part -/

/-- **Glue lemma.** The vertices of `A ∋ v` are embedded by `f`; the vertices outside `A` carry
nonzero chunk labels `ρ`, and are attached to `A` only through `v`, positive labels as
out-branches of `v`, negative labels as in-branches. If the chunks pack into the unused
out-neighbours or in-neighbours of `f v`, the whole tree embeds. -/
theorem embeds_of_glue {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v : W) (A : Finset W) (hvA : v ∈ A) (f : W → V)
    (hfinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b)
    (hfadj : ∀ a ∈ A, ∀ b ∈ A, D.Adj a b → G.Adj (f a) (f b))
    (ρ : W → ℤ) (hρA : ∀ z, ρ z = 0 ↔ z ∈ A)
    (hsame : ∀ a b, D.Adj a b → ρ a ≠ 0 → ρ b ≠ 0 → ρ a = ρ b)
    (hout : ∀ a b, D.Adj a b → a ∈ A → b ∉ A → a = v ∧ 0 < ρ b)
    (hin : ∀ a b, D.Adj a b → a ∉ A → b ∈ A → b = v ∧ ρ a < 0)
    (hcap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤
          #{z ∈ (univ \ A.image f) | G.Adj (f v) z} + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ #{z ∈ (univ \ A.image f) | G.Adj (f v) z}) ∧
      (i < 0 → #{z | i < ρ z ∧ ρ z < 0} + 2 * #{z | ρ z = i} ≤
          #{z ∈ (univ \ A.image f) | G.Adj z (f v)} + 2 ∧
        #{z | i ≤ ρ z ∧ ρ z < 0} ≤ #{z ∈ (univ \ A.image f) | G.Adj z (f v)})) :
    Embeds D G := by
  classical
  obtain ⟨g, gp, gn, ginj, gadj⟩ := exists_side_map ih hW hD hG v (f v) (univ \ A.image f) ρ
    ((hρA v).mpr hvA) hsame hcap
  have gU : ∀ z, z ∉ A → g z ∈ univ \ A.image f := by
    intro z hz
    have : ρ z ≠ 0 := fun h => hz ((hρA z).mp h)
    rcases lt_or_gt_of_ne this with h | h
    · exact (gn z h).1
    · exact (gp z h).1
  have gnot : ∀ z, z ∉ A → ∀ a ∈ A, g z ≠ f a := by
    intro z hz a ha h
    have := gU z hz
    rw [mem_sdiff] at this
    exact this.2 (mem_image.mpr ⟨a, ha, h.symm⟩)
  obtain ⟨F, hF⟩ : ∃ F : W → V, ∀ z, F z = if z ∈ A then f z else g z := ⟨_, fun _ => rfl⟩
  have hFA : ∀ z ∈ A, F z = f z := fun z hz => by rw [hF, if_pos hz]
  have hFn : ∀ z, z ∉ A → F z = g z := fun z hz => by rw [hF, if_neg hz]
  have hρne : ∀ z, z ∉ A → ρ z ≠ 0 := fun z hz h => hz ((hρA z).mp h)
  refine ⟨⟨F, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩
  · by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · rw [hFA a ha, hFA b hb]; exact hfadj a ha b hb hab
    · obtain ⟨rfl, hpos⟩ := hout a b hab ha hb
      rw [hFA _ ha, hFn b hb]
      exact (gp b hpos).2
    · obtain ⟨rfl, hneg⟩ := hin a b hab ha hb
      rw [hFA _ hb, hFn a ha]
      exact (gn a hneg).2
    · rw [hFn a ha, hFn b hb]
      exact gadj a b (hρne a ha) (hρne b hb) hab
  · change F a = F b at hab
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · rw [hFA a ha, hFA b hb] at hab; exact hfinj a ha b hb hab
    · rw [hFA a ha, hFn b hb] at hab; exact absurd hab.symm (gnot b hb a ha)
    · rw [hFn a ha, hFA b hb] at hab; exact absurd hab (gnot a ha b hb)
    · rw [hFn a ha, hFn b hb] at hab; exact ginj a b (hρne a ha) (hρne b hb) hab

/-- **Absorbing source leaves.** `S` is a set of `j ≥ 1` sources of `D` (`j + 2 ≤ n`), `Z` a set of
`2 j` vertices of `G`. The forest `D - S` embeds in `G - Z` by the induction hypothesis. If, for
every placement `φ` of the remaining vertices outside `Z`, the sources can be sent injectively
into `Z` so that each is joined to the images of its out-neighbours, then `D` embeds in `G`. -/
theorem embeds_of_absorbed_sources {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (S : Finset W) (hS1 : 1 ≤ S.card) (hSn : S.card + 2 ≤ n)
    (hsrc : ∀ s ∈ S, ∀ z, ¬ D.Adj z s)
    (Z : Finset V) (hZ : Z.card = 2 * S.card)
    (hc : ∀ φ : W → V, (∀ w, w ∉ S → φ w ∉ Z) →
      ∃ c : W → V, (∀ s ∈ S, c s ∈ Z) ∧ (∀ s ∈ S, ∀ t ∈ S, c s = c t → s = t) ∧
        ∀ s ∈ S, ∀ z, D.Adj s z → G.Adj (c s) (φ z)) :
    Embeds D G := by
  classical
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := Sᶜ)
    (by rw [card_compl, hW]; omega) (by rw [card_compl, hW]; omega) hG (U := Zᶜ)
    (by rw [card_compl, hV]; omega) (by rw [card_compl, card_compl, hV, hW, hZ]; omega)
  obtain ⟨φ, hφ⟩ : ∃ φ : W → V, ∀ w, φ w = if h : w ∈ Sᶜ then (f ⟨w, h⟩).1 else Classical.arbitrary V :=
    ⟨_, fun _ => rfl⟩
  have hφS : ∀ w (h : w ∈ Sᶜ), φ w = (f ⟨w, h⟩).1 := fun w h => by rw [hφ, dif_pos h]
  have hφZ : ∀ w, w ∉ S → φ w ∉ Z := by
    intro w hw
    have := (f ⟨w, mem_compl.mpr hw⟩).2
    rw [hφS w (mem_compl.mpr hw)]
    exact mem_compl.mp this
  obtain ⟨c, hcZ, hcinj, hcadj⟩ := hc φ hφZ
  obtain ⟨F, hF⟩ : ∃ F : W → V, ∀ z, F z = if z ∈ S then c z else φ z := ⟨_, fun _ => rfl⟩
  have hFS : ∀ z ∈ S, F z = c z := fun z hz => by rw [hF, if_pos hz]
  have hFn : ∀ z, z ∉ S → F z = φ z := fun z hz => by rw [hF, if_neg hz]
  refine ⟨⟨F, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩
  · have hb : b ∉ S := fun hb => hsrc b hb a hab
    by_cases ha : a ∈ S
    · rw [hFS a ha, hFn b hb]; exact hcadj a ha b hab
    · rw [hFn a ha, hFn b hb, hφS a (mem_compl.mpr ha), hφS b (mem_compl.mpr hb)]
      exact f.map_adj' (u := ⟨a, mem_compl.mpr ha⟩) (v := ⟨b, mem_compl.mpr hb⟩) hab
  · change F a = F b at hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [hFS a ha, hFS b hb] at hab; exact hcinj a ha b hb hab
    · rw [hFS a ha, hFn b hb] at hab; exact absurd (hab ▸ hcZ a ha) (hφZ b hb)
    · rw [hFn a ha, hFS b hb] at hab; exact absurd (hab ▸ hcZ b hb) (hφZ a ha)
    · rw [hFn a ha, hFn b hb, hφS a (mem_compl.mpr ha), hφS b (mem_compl.mpr hb)] at hab
      exact congrArg Subtype.val (hf (Subtype.ext hab))


lemma fcd_abstract (d : ℕ → ℕ) (a : ℕ) (hpos : ∀ j, j < a → 1 ≤ d j)
    (hzero : ∀ j, a ≤ j → d j = 0) (hanti : ∀ j k, j ≤ k → k < a → d k ≤ d j) (k : ℕ) :
    (∑ j ∈ range k, d j) + 2 * d k ≤
        max (∑ j ∈ range a, d j) (2 * ∑ j ∈ range a, d j - 2 * a) + 2 ∧
    (∑ j ∈ range k, d j) + d k ≤
        max (∑ j ∈ range a, d j) (2 * ∑ j ∈ range a, d j - 2 * a) := by
  by_cases hka : a ≤ k
  · have hS : ∑ j ∈ range k, d j = ∑ j ∈ range a, d j := by
      symm
      apply Finset.sum_subset (range_subset_range.mpr hka)
      intro j hj hj'
      simp only [mem_range] at hj hj'
      exact hzero j (by omega)
    have := hzero k hka
    rw [hS, this]
    omega
  · have hka : k < a := Nat.lt_of_not_le hka
    have hsplit : ∑ j ∈ range a, d j =
        ∑ j ∈ range k, d j + (d k + ∑ j ∈ Ico (k + 1) a, d j) := by
      rw [← Finset.sum_range_add_sum_Ico d hka.le, Finset.sum_eq_sum_Ico_succ_bot hka]
    have hR : a - (k + 1) ≤ ∑ j ∈ Ico (k + 1) a, d j := by
      have : ∑ j ∈ Ico (k + 1) a, 1 ≤ ∑ j ∈ Ico (k + 1) a, d j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hpos j (mem_Ico.mp hj).2
      simpa using this
    have hdk := hpos k hka
    have hS2 : 2 ≤ d k → 2 * k ≤ ∑ j ∈ range k, d j := by
      intro h2
      have : ∑ j ∈ range k, 2 ≤ ∑ j ∈ range k, d j := by
        apply Finset.sum_le_sum
        intro j hj
        have := hanti j k (mem_range.mp hj).le hka
        omega
      simpa [mul_comm] using this
    generalize ∑ j ∈ range a, d j = x at *
    generalize ∑ j ∈ range k, d j = S at *
    generalize ∑ j ∈ Ico (k + 1) a, d j = R at *
    by_cases h1 : d k = 1
    · omega
    · have := hS2 (by omega)
      omega

theorem forest_chunk_demand_le {W ι : Type} [Fintype W] [DecidableEq W] [DecidableEq ι]
    (cmp : W → ι) (X : Finset W) :
    ∃ ρ : W → ℕ,
      (∀ z, 0 < ρ z ↔ z ∈ X) ∧
      (∀ a ∈ X, ∀ b ∈ X, cmp a = cmp b → ρ a = ρ b) ∧
      (∀ i : ℕ, 0 < i →
        #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤
            max X.card (2 * X.card - 2 * (X.image cmp).card) + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ max X.card (2 * X.card - 2 * (X.image cmp).card)) := by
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
  -- fibres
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
  refine ⟨ρ, hρpos, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [hρX p hp, hρX q hq]
    have : (⟨cmp p, hmemC p hp⟩ : C) = ⟨cmp q, hmemC q hq⟩ := Subtype.ext hpq
    rw [this]
  · intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hab := fcd_abstract d a hpos hzero hanti k
    rw [← hcardX] at hab
    rw [hfibre k, hA k]
    have h2 : #{z | 0 < ρ z ∧ ρ z ≤ k + 1} = #{z | 0 < ρ z ∧ ρ z < k + 1 + 1} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [h2, hA (k + 1), Finset.sum_range_succ]
    exact ⟨hab.1, hab.2⟩



/-- `a` and `b` lie in the same branch of `T` at `v`: both differ from `v` and are joined by a walk
avoiding `v`. -/
def SameBranch {W : Type} (T : SimpleGraph W) (v a b : W) : Prop :=
  ∃ (ha : a ≠ v) (hb : b ≠ v),
    (T.induce {w | w ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩

lemma sameBranch_refl {W : Type} (T : SimpleGraph W) {v a : W} (ha : a ≠ v) :
    SameBranch T v a a :=
  ⟨ha, ha, SimpleGraph.Reachable.refl _⟩

lemma SameBranch.symm {W : Type} {T : SimpleGraph W} {v a b : W} (h : SameBranch T v a b) :
    SameBranch T v b a := by
  obtain ⟨ha, hb, h⟩ := h
  exact ⟨hb, ha, h.symm⟩

lemma SameBranch.trans {W : Type} {T : SimpleGraph W} {v a b c : W} (h : SameBranch T v a b)
    (h' : SameBranch T v b c) : SameBranch T v a c := by
  obtain ⟨ha, hb, h⟩ := h
  obtain ⟨hb', hc, h'⟩ := h'
  exact ⟨ha, hc, h.trans h'⟩

lemma SameBranch.ne_left {W : Type} {T : SimpleGraph W} {v a b : W} (h : SameBranch T v a b) :
    a ≠ v := h.1

lemma SameBranch.ne_right {W : Type} {T : SimpleGraph W} {v a b : W} (h : SameBranch T v a b) :
    b ≠ v := h.2.1

/-- Adjacent vertices other than `v` lie in the same branch. -/
lemma sameBranch_of_adj {W : Type} {T : SimpleGraph W} {v a b : W} (hab : T.Adj a b) (ha : a ≠ v)
    (hb : b ≠ v) : SameBranch T v a b :=
  ⟨ha, hb, SimpleGraph.Adj.reachable (by exact hab)⟩

/-- In a tree, two distinct neighbours of `v` lie in different branches. -/
lemma eq_of_sameBranch_of_adj {W : Type} {T : SimpleGraph W} (hT : T.IsAcyclic) {v w1 w2 : W}
    (h1 : T.Adj v w1) (h2 : T.Adj v w2) (h : SameBranch T v w1 w2) : w1 = w2 := by
  by_contra hne
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT) h1
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  obtain ⟨hw1, hw2, hr⟩ := h
  let f : T.induce {w | w ≠ v} →g (T.deleteEdges {s(v, w1)}) :=
    ⟨fun x => x.1, fun {x y} hxy => by
      have hxv : x.1 ≠ v := x.2
      have hyv : y.1 ≠ v := y.2
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hxy, ?_⟩
      intro he
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
      rcases he with ⟨h, -⟩ | ⟨-, h⟩
      · exact hxv h
      · exact hyv h⟩
  have hr' := hr.map f
  have hadj : (T.deleteEdges {s(v, w1)}).Adj v w2 := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨h2, ?_⟩
    intro he
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
    rcases he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hne h.symm
    · exact hw1 h.symm
  exact hadj.reachable.trans (by simpa [f] using hr'.symm)

lemma br_walk {W : Type} {T : SimpleGraph W} {z v : W} (p : T.Walk z v) (hz : z ≠ v) :
    ∃ w, T.Adj v w ∧ SameBranch T v z w := by
  induction p with
  | nil => exact absurd rfl hz
  | @cons a u b h p ih =>
    by_cases hu : u = b
    · subst hu
      exact ⟨a, h.symm, sameBranch_refl T hz⟩
    · obtain ⟨w, hw, hs⟩ := ih hu
      exact ⟨w, hw, (sameBranch_of_adj h hz hu).trans hs⟩

/-- In a connected graph, every vertex other than `v` shares a branch with a neighbour of `v`. -/
lemma exists_nbr_sameBranch {W : Type} {T : SimpleGraph W} (hT : T.Connected) {v z : W}
    (hz : z ≠ v) : ∃ w, T.Adj v w ∧ SameBranch T v z w := by
  obtain ⟨p⟩ := hT.preconnected z v
  exact br_walk p hz

lemma br_key {W : Type} {T : SimpleGraph W} (hT : T.IsAcyclic) {v : W} {N : Finset W}
    (hN : ∀ w ∈ N, T.Adj v w) (c z w : W) (hc : c ∈ N) (hzc : SameBranch T v z c)
    (hw : w ∈ N) (hzw : SameBranch T v z w) : c = w :=
  eq_of_sameBranch_of_adj hT (hN c hc) (hN w hw) (hzc.symm.trans hzw)

/-- **Branch labelling.** The branches of the tree `T` at `v` that contain a vertex of `N`
(a set of neighbours of `v`) get sorted chunk labels. -/
theorem exists_branch_labeling {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) (v : W) (N : Finset W) (hN : ∀ w ∈ N, T.Adj v w) :
    ∃ (X : Finset W) (ρ : W → ℕ),
      (∀ z, z ∈ X ↔ z ≠ v ∧ ∃ w ∈ N, SameBranch T v z w) ∧
      (∀ z, 0 < ρ z ↔ z ∈ X) ∧
      (∀ a b, T.Adj a b → 0 < ρ a → 0 < ρ b → ρ a = ρ b) ∧
      (∀ i : ℕ, 0 < i →
        #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤
            max X.card (2 * X.card - 2 * N.card) + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ max X.card (2 * X.card - 2 * N.card)) := by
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
  obtain ⟨ρ, h1, h2, h3⟩ := forest_chunk_demand_le cmp X
  rw [himg] at h3
  refine ⟨X, ρ, hX, h1, ?_, h3⟩
  intro a b hab ha hb
  have haX := (h1 a).mp ha
  have hbX := (h1 b).mp hb
  have hav := ((hX a).mp haX).1
  have hbv := ((hX b).mp hbX).1
  exact h2 a haX b hbX (hsame a haX b hbX (sameBranch_of_adj hab hav hbv))


/-- The strong induction hypothesis. -/
def lowdeg_IH (n : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m < n →
    ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
      Fintype.card W' = m → IsOrientedTree D' →
      ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
        Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G'

lemma lowdeg_embeds_rev {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W}
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (h : Embeds (⟨fun u v => D.Adj v u⟩ : Digraph W) (⟨fun u v => G.Adj v u⟩ : Digraph V)) :
    Embeds D G := by
  obtain ⟨f, hfinj⟩ := h
  exact ⟨⟨f, fun huv => f.map_adj' huv⟩, hfinj⟩

/- ## Case A -/

lemma lowdeg_caseA {n : ℕ} (hn : 6 ≤ n) (ih : lowdeg_IH n)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (t : W) (ht0 : #{z | D.Adj z t} = 0)
    (ht2 : 2 ≤ #{z | D.Adj t z}) (x : V) (hx : 2 * n - 6 ≤ #{u | G.Adj x u}) :
    Embeds D G := by
  classical
  have hD' := hD
  obtain ⟨T, hT, hO⟩ := hD
  have hno : ∀ z, ¬ D.Adj z t := fun z h => by
    have : z ∈ ({z | D.Adj z t} : Finset W) := by simp [h]
    rw [card_eq_zero] at ht0; rw [ht0] at this; simp at this
  obtain ⟨N, hNdef⟩ : ∃ N : Finset W, N = univ.filter fun w => D.Adj t w := ⟨_, rfl⟩
  have hN2 : 2 ≤ N.card := by rw [hNdef]; exact ht2
  obtain ⟨X, ρ, hXmem, hρX, hρadj, hcap⟩ :=
    exists_branch_labeling hT t N
      (fun w hw => hO.1 _ _ (by rw [hNdef] at hw; exact (mem_filter.mp hw).2))
  have hX : ∀ z, z ∈ X ↔ z ≠ t := by
    intro z
    constructor
    · exact fun h => ((hXmem z).mp h).1
    · intro hz
      refine (hXmem z).mpr ⟨hz, ?_⟩
      obtain ⟨w, hw, hs⟩ := exists_nbr_sameBranch hT.connected hz
      exact ⟨w, by rw [hNdef]; exact mem_filter.mpr ⟨mem_univ _, (hO.2 t w hw).mpr (fun h => hno w h)⟩, hs⟩
  have hXe : X = univ.erase t := by ext z; simp [hX z]
  have hXc : X.card = n - 1 := by
    rw [hXe, card_erase_of_mem (mem_univ _), card_univ, hW]
  have hK : max X.card (2 * X.card - 2 * N.card) ≤ #{u | G.Adj x u} := by
    rw [hXc]
    refine max_le ?_ ?_
    · exact le_trans (by omega) hx
    · have : 2 * (n - 1) - 2 * N.card ≤ 2 * n - 6 := by
        have h2 := hN2
        generalize N.card = k at h2 ⊢
        omega
      exact le_trans this hx
  have hρ0 : ∀ z, ρ z = 0 ↔ z ∈ ({t} : Finset W) := by
    intro z
    rw [mem_singleton]
    constructor
    · intro h
      by_contra hz
      have := (hρX z).mpr ((hX z).mpr hz)
      omega
    · intro h
      by_contra hz
      have h1 : 0 < ρ z := Nat.pos_of_ne_zero hz
      exact ((hX z).mp ((hρX z).mp h1)) h
  have hS : ((univ \ ({x} : Finset V)).filter fun z => G.Adj x z) =
      univ.filter fun z => G.Adj x z := by
    ext z
    simp only [mem_filter, mem_sdiff, mem_univ, mem_singleton, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun e => hG.1 x (by subst e; exact h), h⟩
  refine embeds_of_glue ih hW hD' hG t {t} (mem_singleton_self t) (fun _ => x) ?_ ?_
    (fun z => (ρ z : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha b hb _
    rw [mem_singleton] at ha hb
    rw [ha, hb]
  · intro a ha b hb hab
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) (SimpleGraph.ne_of_adj _ (hO.1 _ _ hab))
  · intro z
    have := hρ0 z
    constructor
    · intro h; exact this.mp (by exact_mod_cast h)
    · intro h; exact_mod_cast this.mpr h
  · intro a b hab ha hb
    have ha' : 0 < ρ a := by omega
    have hb' : 0 < ρ b := by omega
    exact congrArg _ (hρadj a b (hO.1 _ _ hab) ha' hb')
  · intro a b hab ha hb
    rw [mem_singleton] at ha
    subst ha
    refine ⟨rfl, ?_⟩
    have hbt : b ≠ a := fun e => SimpleGraph.ne_of_adj _ (hO.1 _ _ hab) e.symm
    have : b ∈ X := (hX b).mpr hbt
    have := (hρX b).mpr this
    exact_mod_cast this
  · intro a b hab ha hb
    rw [mem_singleton] at hb
    subst hb
    exact absurd hab (hno a)
  · intro i
    simp only [Finset.image_singleton]
    rw [hS]
    constructor
    · intro hi
      have e1 : #{z | 0 < (ρ z : ℤ) ∧ (ρ z : ℤ) < i} = #{z | 0 < ρ z ∧ ρ z < i.toNat} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
      have e2 : #{z | (ρ z : ℤ) = i} = #{z | ρ z = i.toNat} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
      have e3 : #{z | 0 < (ρ z : ℤ) ∧ (ρ z : ℤ) ≤ i} = #{z | 0 < ρ z ∧ ρ z ≤ i.toNat} := by
        congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
      obtain ⟨h1, h2⟩ := hcap i.toNat (by omega)
      rw [e1, e2, e3]
      constructor <;> omega
    · intro hi
      have e1 : #{z | i < (ρ z : ℤ) ∧ (ρ z : ℤ) < 0} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
      have e2 : #{z | (ρ z : ℤ) = i} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
      have e3 : #{z | i ≤ (ρ z : ℤ) ∧ (ρ z : ℤ) < 0} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
      rw [e1, e2, e3]
      constructor <;> omega

/- ## Facts on sources -/

lemma lowdeg_sum_indeg_le {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W}
    [DecidableRel D.Adj] (hD : IsOrientedTree D) :
    ∑ w, #{z | D.Adj z w} + 1 ≤ Fintype.card W := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have h1 : ∑ w, #{z | D.Adj z w} = #(univ.filter fun p : W × W => D.Adj p.1 p.2) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_filter]
  have h2 : #(univ.filter fun p : W × W => D.Adj p.1 p.2) ≤ #T.edgeFinset := by
    apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
    · intro p hp
      have hp' : D.Adj p.1 p.2 := by simpa using hp
      simpa using hO.1 _ _ hp'
    · intro p hp q hq hpq
      have hp' : D.Adj p.1 p.2 := by simpa using hp
      have hq' : D.Adj q.1 q.2 := by simpa using hq
      have hpq' : s(p.1, p.2) = s(q.1, q.2) := hpq
      rw [Sym2.eq_iff] at hpq'
      rcases hpq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · exfalso
        rw [← e1, ← e2] at hq'
        exact (hO.2 _ _ (hO.1 _ _ hp')).mp hp' hq'
  have h3 := hT.card_edgeFinset
  omega

lemma lowdeg_two_sources {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W}
    [DecidableRel D.Adj] (hD : IsOrientedTree D)
    (hnot : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1) :
    ∃ l1 l2 : W, l1 ≠ l2 ∧ #{z | D.Adj z l1} = 0 ∧ #{z | D.Adj z l2} = 0 := by
  classical
  have hsum := lowdeg_sum_indeg_le hD
  by_contra hcon
  push Not at hcon
  have hex : ∃ s, #{z | D.Adj z s} = 0 := by
    by_contra hall
    push Not at hall
    have : ∑ w : W, 1 ≤ ∑ w, #{z | D.Adj z w} :=
      Finset.sum_le_sum fun w _ => Nat.pos_of_ne_zero (hall w)
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨s1, hs1⟩ := hex
  have hge : ∀ w, w ≠ s1 → 1 ≤ #{z | D.Adj z w} := by
    intro w hw
    by_contra h
    exact hcon w s1 hw (by omega) hs1
  apply hnot
  refine ⟨s1, fun w hw => ?_⟩
  by_contra hne
  have hlt : ∑ i ∈ univ.erase s1, 1 < ∑ i ∈ univ.erase s1, #{z | D.Adj z i} :=
    Finset.sum_lt_sum (fun i hi => hge i (ne_of_mem_erase hi))
      ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩, by have := hge w hw; omega⟩
  have hsplit := Finset.add_sum_erase univ (fun w => #{z | D.Adj z w}) (mem_univ s1)
  simp only [sum_const, card_erase_of_mem (mem_univ s1), card_univ, smul_eq_mul, mul_one] at hlt
  omega

lemma lowdeg_source_leaf {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W}
    [DecidableRel D.Adj] (hD : IsOrientedTree D) (hn : 2 ≤ Fintype.card W) {s : W}
    (h0 : #{z | D.Adj z s} = 0) (h1 : #{z | D.Adj s z} ≤ 1) :
    ∃ p, D.Adj s p ∧ ∀ z, D.Adj s z → z = p := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hno : ∀ z, ¬ D.Adj z s := fun z h => by
    have : z ∈ ({z | D.Adj z s} : Finset W) := by simp [h]
    rw [card_eq_zero] at h0; rw [h0] at this; simp at this
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) s
  obtain ⟨p⟩ := hT.connected.preconnected s w
  have hex : ∃ u, T.Adj s u := by
    rcases p with _ | ⟨h, _⟩
    · exact absurd rfl hw
    · exact ⟨_, h⟩
  obtain ⟨u, hu⟩ := hex
  have hsu : D.Adj s u := (hO.2 s u hu).mpr (hno u)
  have hpos : 0 < #{z | D.Adj s z} := card_pos.mpr ⟨u, by simp [hsu]⟩
  obtain ⟨q, hq⟩ := card_eq_one.mp (by omega : #{z | D.Adj s z} = 1)
  refine ⟨q, ?_, fun z hz => ?_⟩
  · have : q ∈ ({q} : Finset W) := mem_singleton_self q
    rw [← hq] at this
    simpa using this
  · have : z ∈ ({z | D.Adj s z} : Finset W) := by simp [hz]
    rw [hq] at this
    simpa using this

/- ## Case B -/

lemma lowdeg_exists_y {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsTournament) (hV2 : 2 ≤ Fintype.card V) (x : V) (Nin : Finset V)
    (hNin : ∀ z, z ∈ Nin ↔ G.Adj z x) (hc : Nin.card ≤ 2) :
    ∃ y, y ≠ x ∧ ∀ z ∈ Nin.erase y, G.Adj y z := by
  have hnx : ∀ z ∈ Nin, z ≠ x := fun z hz e => hG.1 x (by subst e; exact (hNin z).mp hz)
  rcases (by omega : Nin.card = 0 ∨ Nin.card = 1 ∨ Nin.card = 2) with h | h | h
  · obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    refine ⟨y, hy, ?_⟩
    rw [card_eq_zero.mp h]
    simp
  · obtain ⟨a, ha⟩ := card_eq_one.mp h
    refine ⟨a, hnx a (by rw [ha]; exact mem_singleton_self a), ?_⟩
    rw [ha]
    simp
  · obtain ⟨a, b, hab, hNab⟩ := card_eq_two.mp h
    have ha : a ∈ Nin := by rw [hNab]; simp
    have hb : b ∈ Nin := by rw [hNab]; simp
    rcases adj_or hG hab with h' | h'
    · refine ⟨a, hnx a ha, fun z hz => ?_⟩
      rw [hNab] at hz
      rcases mem_erase.mp hz with ⟨hza, hz'⟩
      rw [mem_insert, mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact absurd rfl hza
      · exact h'
    · refine ⟨b, hnx b hb, fun z hz => ?_⟩
      rw [hNab] at hz
      rcases mem_erase.mp hz with ⟨hzb, hz'⟩
      rw [mem_insert, mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact h'
      · exact absurd rfl hzb

lemma lowdeg_caseB {n : ℕ} (hn : 6 ≤ n) (ih : lowdeg_IH n)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hnot : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1)
    (hB : ∀ s, #{z | D.Adj z s} = 0 → #{z | D.Adj s z} ≤ 1)
    (x : V) (hx : #{u | G.Adj u x} ≤ 3) : Embeds D G := by
  classical
  obtain ⟨l1, l2, hne, h1, h2⟩ := lowdeg_two_sources hD hnot
  obtain ⟨p1, hp1, hu1⟩ := lowdeg_source_leaf hD (by omega) h1 (hB _ h1)
  obtain ⟨p2, hp2, hu2⟩ := lowdeg_source_leaf hD (by omega) h2 (hB _ h2)
  have hno1 : ∀ z, ¬ D.Adj z l1 := fun z h => by
    have : z ∈ ({z | D.Adj z l1} : Finset W) := by simp [h]
    rw [card_eq_zero.mp h1] at this; simp at this
  have hno2 : ∀ z, ¬ D.Adj z l2 := fun z h => by
    have : z ∈ ({z | D.Adj z l2} : Finset W) := by simp [h]
    rw [card_eq_zero.mp h2] at this; simp at this
  have hirr : ∀ a b, D.Adj a b → a ≠ b := by
    obtain ⟨T, _, hO⟩ := hD
    exact fun a b h => adj_ne_of_isOrientation hO h
  obtain ⟨Nin, hNdef⟩ : ∃ Nin : Finset V, Nin = univ.filter fun u => G.Adj u x := ⟨_, rfl⟩
  have hNin : ∀ z, z ∈ Nin ↔ G.Adj z x := by intro z; rw [hNdef]; simp
  have hb : Nin.card ≤ 3 := by rw [hNdef]; exact hx
  have hxN : x ∉ Nin := fun h => hG.1 x ((hNin x).mp h)
  by_cases hB1 : ∃ y, y ≠ x ∧ ∀ z ∈ Nin.erase y, G.Adj y z
  · obtain ⟨y, hyx, hy⟩ := hB1
    refine embeds_of_absorbed_sources ih hW hD hV hG {l1} (by simp) (by rw [card_singleton]; omega)
      (fun s hs z => by rw [mem_singleton] at hs; subst hs; exact hno1 z) {x, y}
      (by rw [card_pair hyx.symm, card_singleton]) ?_
    intro φ hφ
    have hp : φ p1 ∉ ({x, y} : Finset V) :=
      hφ p1 (by rw [mem_singleton]; exact (hirr _ _ hp1).symm)
    rw [mem_insert, mem_singleton, not_or] at hp
    obtain ⟨hpx, hpy⟩ := hp
    have hdi : G.Adj x (φ p1) ∨ G.Adj y (φ p1) := by
      by_cases hm : φ p1 ∈ Nin
      · exact Or.inr (hy _ (mem_erase.mpr ⟨hpy, hm⟩))
      · exact Or.inl ((adj_or hG (fun e => hpx e.symm)).resolve_right
          (fun h => hm ((hNin _).mpr h)))
    rcases hdi with h | h
    · refine ⟨fun _ => x, ?_, ?_, ?_⟩
      · intro s _; simp
      · intro s hs t ht _; rw [mem_singleton] at hs ht; rw [hs, ht]
      · intro s hs z hz; rw [mem_singleton] at hs; subst hs; rw [hu1 z hz]; exact h
    · refine ⟨fun _ => y, ?_, ?_, ?_⟩
      · intro s _; simp
      · intro s hs t ht _; rw [mem_singleton] at hs ht; rw [hs, ht]
      · intro s hs z hz; rw [mem_singleton] at hs; subst hs; rw [hu1 z hz]; exact h
  · have hb3 : Nin.card = 3 := by
      by_contra hne3
      exact hB1 (lowdeg_exists_y hG (by omega) x Nin hNin (by omega))
    push Not at hB1
    have hZc : (insert x Nin).card = 2 * ({l1, l2} : Finset W).card := by
      rw [card_insert_of_notMem hxN, hb3, card_pair hne]
    have hin2 : ∀ u, u ∉ insert x Nin → G.Adj x u ∧ ∃ z ∈ Nin, G.Adj z u := by
      intro u hu
      rw [mem_insert, not_or] at hu
      obtain ⟨hux, huN⟩ := hu
      refine ⟨(adj_or hG (fun e => hux e.symm)).resolve_right
        (fun h => huN ((hNin u).mpr h)), ?_⟩
      obtain ⟨z, hz, hnz⟩ := hB1 u hux
      obtain ⟨hzu, hzN⟩ := mem_erase.mp hz
      exact ⟨z, hzN, (adj_or hG (fun e => hzu e.symm)).resolve_left hnz⟩
    refine embeds_of_absorbed_sources ih hW hD hV hG {l1, l2} (by rw [card_pair hne]; omega)
      (by rw [card_pair hne]; omega)
      (fun s hs z => by
        rw [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hno1 z
        · exact hno2 z) (insert x Nin) hZc ?_
    intro φ hφ
    have hp1S : p1 ∉ ({l1, l2} : Finset W) := by
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨(hirr _ _ hp1).symm, fun e => hno2 l1 (e ▸ hp1)⟩
    have hp2S : p2 ∉ ({l1, l2} : Finset W) := by
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hno1 l2 (e ▸ hp2), (hirr _ _ hp2).symm⟩
    obtain ⟨hxu1, _⟩ := hin2 _ (hφ p1 hp1S)
    obtain ⟨_, z, hz, hzu⟩ := hin2 _ (hφ p2 hp2S)
    refine ⟨fun s => if s = l1 then x else z, ?_, ?_, ?_⟩
    · intro s hs
      rw [mem_insert, mem_singleton] at hs
      beta_reduce
      rcases hs with rfl | rfl
      · rw [if_pos rfl]; exact mem_insert_self _ _
      · rw [if_neg hne.symm]; exact mem_insert_of_mem hz
    · intro s hs t ht h
      beta_reduce at h
      rw [mem_insert, mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · rfl
      · rw [if_pos rfl, if_neg hne.symm] at h
        exact absurd (h ▸ hz) hxN
      · rw [if_pos rfl, if_neg hne.symm] at h
        exact absurd (h ▸ hz) hxN
      · rfl
    · intro s hs w hw
      beta_reduce
      rw [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [if_pos rfl, hu1 w hw]; exact hxu1
      · rw [if_neg hne.symm, hu2 w hw]; exact hzu

/- ## Main theorems -/

/-- **Low in-degree vertex.** If the tournament has a vertex of in-degree at most `3` and the
oriented tree is not an out-arborescence, the tree embeds. -/
theorem embeds_of_inDeg_le_three {n : ℕ} (hn : 6 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
        Fintype.card W' = m → IsOrientedTree D' →
        ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
          Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hnot : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (x : V) (hx : #{u | G.Adj u x} ≤ 3) : Embeds D G := by
  have hio := out_add_in hG x
  by_cases hA : ∃ t, #{z | D.Adj z t} = 0 ∧ 2 ≤ #{z | D.Adj t z}
  · obtain ⟨t, ht0, ht2⟩ := hA
    exact lowdeg_caseA hn ih hW hD hG t ht0 ht2 x (by omega)
  · refine lowdeg_caseB hn ih hW hD hV hG hnot (fun s hs => ?_) x hx
    by_contra hlt
    exact hA ⟨s, hs, by omega⟩

/-- **Unrestricted low-degree theorem.** A tournament vertex with in-degree or out-degree at most
`3` suffices when the oriented tree is neither an out-arborescence nor an in-arborescence. -/
theorem embeds_of_min_semidegree_le_three {n : ℕ} (hn : 6 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W' : Type} [Fintype W'] [DecidableEq W'] (D' : Digraph W') [DecidableRel D'.Adj],
        Fintype.card W' = m → IsOrientedTree D' →
        ∀ {V' : Type} [Fintype V'] [DecidableEq V'] (G' : Digraph V') [DecidableRel G'.Adj],
          Fintype.card V' = 2 * m - 2 → G'.IsTournament → Embeds D' G')
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hnotIn : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj z w} = 1)
    (hnotOut : ¬ ∃ r : W, ∀ w : W, w ≠ r → #{z | D.Adj w z} = 1)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hx : ∃ x : V, #{u | G.Adj u x} ≤ 3 ∨ #{u | G.Adj x u} ≤ 3) : Embeds D G := by
  obtain ⟨x, hx | hx⟩ := hx
  · exact embeds_of_inDeg_le_three hn ih hW hD hnotIn hV hG x hx
  · classical
    obtain ⟨T, hT, hO⟩ := hD
    let Dr : Digraph W := ⟨fun u v => D.Adj v u⟩
    let Gr : Digraph V := ⟨fun u v => G.Adj v u⟩
    let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
    let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
    apply lowdeg_embeds_rev
    refine embeds_of_inDeg_le_three hn ih (D := Dr) (G := Gr) hW
      ⟨T, hT, ⟨fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩⟩ ?_ hV
      ⟨hG.1, fun u v h => hG.2 v u h.symm⟩ x ?_
    · rintro ⟨r, hr⟩
      exact hnotOut ⟨r, fun w hw => by have := hr w hw; convert this using 2⟩
    · convert hx using 2



open Classical in
noncomputable def outBranch {W : Type} [Fintype W] (D : Digraph W) (v : W) : Finset W :=
  univ.filter (fun z => z ≠ v ∧ ∃ w, D.Adj v w ∧ SameBranch (SimpleGraph.fromRel D.Adj) v z w)

open Classical in
noncomputable def inBranch {W : Type} [Fintype W] (D : Digraph W) (v : W) : Finset W :=
  univ.filter (fun z => z ≠ v ∧ ∃ w, D.Adj w v ∧ SameBranch (SimpleGraph.fromRel D.Adj) v z w)

lemma root_T0 {W : Type} {D : Digraph W} {T : SimpleGraph W} (hO : D.IsOrientation T) :
    SimpleGraph.fromRel D.Adj = T := by
  ext a b
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact hO.1 a b h
    · exact (hO.1 b a h).symm
  · intro h
    refine ⟨T.ne_of_adj h, ?_⟩
    by_cases h' : D.Adj a b
    · exact Or.inl h'
    · right
      by_contra h''
      exact h' ((hO.2 a b h).mpr h'')

lemma root_mem_outBranch {W : Type} [Fintype W] {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) (v z : W) :
    z ∈ outBranch D v ↔ z ≠ v ∧ ∃ w, D.Adj v w ∧ SameBranch T v z w := by
  simp only [outBranch, mem_filter, mem_univ, true_and, root_T0 hO]

lemma root_mem_inBranch {W : Type} [Fintype W] {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) (v z : W) :
    z ∈ inBranch D v ↔ z ≠ v ∧ ∃ w, D.Adj w v ∧ SameBranch T v z w := by
  simp only [inBranch, mem_filter, mem_univ, true_and, root_T0 hO]

lemma root_asymm {W : Type} {D : Digraph W} {T : SimpleGraph W} (hO : D.IsOrientation T)
    {a b : W} (h : D.Adj a b) : ¬ D.Adj b a :=
  (hO.2 a b (hO.1 a b h)).mp h

/- Adjacent vertices keep their branch. -/
lemma root_closed {W : Type} {T : SimpleGraph W} {v p q : W} {R : W → Prop} (hpq : T.Adj p q) (hp : p ≠ v) (hq : q ≠ v)
    (h : ∃ w, R w ∧ SameBranch T v p w) : ∃ w, R w ∧ SameBranch T v q w := by
  obtain ⟨w, hw, s⟩ := h
  exact ⟨w, hw, (sameBranch_of_adj hpq.symm hq hp).trans s⟩

section Partition

variable {W : Type} [Fintype W] {D : Digraph W} {T : SimpleGraph W}

lemma root_disjoint (hT : T.IsTree) (hO : D.IsOrientation T) (v : W) :
    Disjoint (outBranch D v) (inBranch D v) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  rw [root_mem_outBranch hO] at h1
  rw [root_mem_inBranch hO] at h2
  obtain ⟨-, w1, hw1, s1⟩ := h1
  obtain ⟨-, w2, hw2, s2⟩ := h2
  have := eq_of_sameBranch_of_adj hT.isAcyclic (hO.1 _ _ hw1) (hO.1 _ _ hw2).symm
    (s1.symm.trans s2)
  subst this
  exact root_asymm hO hw1 hw2

lemma root_union (hT : T.IsTree) (hO : D.IsOrientation T) (v z : W) (hz : z ≠ v) :
    z ∈ outBranch D v ∨ z ∈ inBranch D v := by
  obtain ⟨w, hw, hs⟩ := exists_nbr_sameBranch hT.connected hz
  by_cases h : D.Adj v w
  · left; exact (root_mem_outBranch hO v z).mpr ⟨hz, w, h, hs⟩
  · right
    have : D.Adj w v := by
      by_contra h'
      exact h ((hO.2 v w hw).mpr h')
    exact (root_mem_inBranch hO v z).mpr ⟨hz, w, this, hs⟩

lemma root_not_out_iff (hT : T.IsTree) (hO : D.IsOrientation T) (v z : W) :
    z ∉ outBranch D v ↔ z = v ∨ z ∈ inBranch D v := by
  constructor
  · intro h
    by_cases hz : z = v
    · exact Or.inl hz
    · exact Or.inr ((root_union hT hO v z hz).resolve_left h)
  · rintro (rfl | h) h'
    · exact ((root_mem_outBranch hO z z).mp h').1 rfl
    · exact Finset.disjoint_left.mp (root_disjoint hT hO v) h' h

lemma root_not_in_iff (hT : T.IsTree) (hO : D.IsOrientation T) (v z : W) :
    z ∉ inBranch D v ↔ z = v ∨ z ∈ outBranch D v := by
  constructor
  · intro h
    by_cases hz : z = v
    · exact Or.inl hz
    · exact Or.inr ((root_union hT hO v z hz).resolve_right h)
  · rintro (rfl | h) h'
    · exact ((root_mem_inBranch hO z z).mp h').1 rfl
    · exact Finset.disjoint_left.mp (root_disjoint hT hO v) h h'

lemma root_out_of_adj (hO : D.IsOrientation T) {v q : W} (h : D.Adj v q) :
    q ∈ outBranch D v :=
  (root_mem_outBranch hO v q).mpr ⟨(hO.1 _ _ h).ne.symm, q, h,
    sameBranch_refl T (hO.1 _ _ h).ne.symm⟩

lemma root_in_of_adj (hO : D.IsOrientation T) {v q : W} (h : D.Adj q v) :
    q ∈ inBranch D v :=
  (root_mem_inBranch hO v q).mpr ⟨(hO.1 _ _ h).ne, q, h,
    sameBranch_refl T (hO.1 _ _ h).ne⟩

lemma root_out_adj (hO : D.IsOrientation T) {v p q : W} (h : D.Adj p q) (hp : p ≠ v)
    (hq : q ≠ v) (hpo : p ∈ outBranch D v) : q ∈ outBranch D v := by
  rw [root_mem_outBranch hO] at hpo ⊢
  exact ⟨hq, root_closed (R := fun w => D.Adj v w) (hO.1 _ _ h) hp hq hpo.2⟩

lemma root_out_adj' (hO : D.IsOrientation T) {v p q : W} (h : D.Adj p q) (hp : p ≠ v)
    (hq : q ≠ v) (hqo : q ∈ outBranch D v) : p ∈ outBranch D v := by
  rw [root_mem_outBranch hO] at hqo ⊢
  exact ⟨hp, root_closed (R := fun w => D.Adj v w) (hO.1 _ _ h).symm hq hp hqo.2⟩

lemma root_in_adj (hO : D.IsOrientation T) {v p q : W} (h : D.Adj p q) (hp : p ≠ v)
    (hq : q ≠ v) (hpo : p ∈ inBranch D v) : q ∈ inBranch D v := by
  rw [root_mem_inBranch hO] at hpo ⊢
  exact ⟨hq, root_closed (R := fun w => D.Adj w v) (hO.1 _ _ h) hp hq hpo.2⟩

lemma root_in_adj' (hO : D.IsOrientation T) {v p q : W} (h : D.Adj p q) (hp : p ≠ v)
    (hq : q ≠ v) (hqo : q ∈ inBranch D v) : p ∈ inBranch D v := by
  rw [root_mem_inBranch hO] at hqo ⊢
  exact ⟨hp, root_closed (R := fun w => D.Adj w v) (hO.1 _ _ h).symm hq hp hqo.2⟩

lemma root_card_sum [DecidableEq W] (hT : T.IsTree) (hO : D.IsOrientation T) {n : ℕ}
    (hW : Fintype.card W = n) (v : W) :
    #(outBranch D v) + #(inBranch D v) = n - 1 := by
  rw [← card_union_of_disjoint (root_disjoint hT hO v)]
  have : outBranch D v ∪ inBranch D v = univ.erase v := by
    ext z
    simp only [mem_union, mem_erase, mem_univ, and_true]
    constructor
    · rintro (h | h)
      · exact ((root_mem_outBranch hO v z).mp h).1
      · exact ((root_mem_inBranch hO v z).mp h).1
    · exact root_union hT hO v z
  rw [this, card_erase_of_mem (mem_univ _), card_univ, hW]

lemma root_out_le [DecidableRel D.Adj] (hO : D.IsOrientation T) (v : W) :
    #{w | D.Adj v w} ≤ #(outBranch D v) :=
  card_le_card (fun _ hq => root_out_of_adj hO (mem_filter.mp hq).2)

lemma root_in_le [DecidableRel D.Adj] (hO : D.IsOrientation T) (v : W) :
    #{w | D.Adj w v} ≤ #(inBranch D v) :=
  card_le_card (fun _ hq => root_in_of_adj hO (mem_filter.mp hq).2)

end Partition

lemma root_hcap_pos {W : Type} [Fintype W] [DecidableEq W] (ρ' : W → ℕ) (c Kp Kn : ℕ)
    (hc : ∀ i : ℕ, 0 < i → #{z | 0 < ρ' z ∧ ρ' z < i} + 2 * #{z | ρ' z = i} ≤ c + 2 ∧
        #{z | 0 < ρ' z ∧ ρ' z ≤ i} ≤ c)
    (hK : c ≤ Kp) :
    ∀ i : ℤ,
      (0 < i → #{z | 0 < (ρ' z : ℤ) ∧ (ρ' z : ℤ) < i} + 2 * #{z | (ρ' z : ℤ) = i} ≤ Kp + 2 ∧
        #{z | 0 < (ρ' z : ℤ) ∧ (ρ' z : ℤ) ≤ i} ≤ Kp) ∧
      (i < 0 → #{z | i < (ρ' z : ℤ) ∧ (ρ' z : ℤ) < 0} + 2 * #{z | (ρ' z : ℤ) = i} ≤ Kn + 2 ∧
        #{z | i ≤ (ρ' z : ℤ) ∧ (ρ' z : ℤ) < 0} ≤ Kn) := by
  intro i
  constructor
  · intro hi
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi.le).symm⟩
    have hj : 0 < j := by exact_mod_cast hi
    obtain ⟨h1, h2⟩ := hc j hj
    have e1 : #{z | 0 < (ρ' z : ℤ) ∧ (ρ' z : ℤ) < (j : ℤ)} = #{z | 0 < ρ' z ∧ ρ' z < j} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    have e2 : #{z | (ρ' z : ℤ) = (j : ℤ)} = #{z | ρ' z = j} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    have e3 : #{z | 0 < (ρ' z : ℤ) ∧ (ρ' z : ℤ) ≤ (j : ℤ)} = #{z | 0 < ρ' z ∧ ρ' z ≤ j} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [e1, e2, e3]
    omega
  · intro hi
    have e1 : #{z | i < (ρ' z : ℤ) ∧ (ρ' z : ℤ) < 0} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
    have e2 : #{z | (ρ' z : ℤ) = i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
    have e3 : #{z | i ≤ (ρ' z : ℤ) ∧ (ρ' z : ℤ) < 0} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
    rw [e1, e2, e3]
    omega

lemma root_hcap_neg {W : Type} [Fintype W] [DecidableEq W] (ρ' : W → ℕ) (c Kp Kn : ℕ)
    (hc : ∀ i : ℕ, 0 < i → #{z | 0 < ρ' z ∧ ρ' z < i} + 2 * #{z | ρ' z = i} ≤ c + 2 ∧
        #{z | 0 < ρ' z ∧ ρ' z ≤ i} ≤ c)
    (hK : c ≤ Kn) :
    ∀ i : ℤ,
      (0 < i → #{z | 0 < -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) < i} + 2 * #{z | -(ρ' z : ℤ) = i} ≤ Kp + 2 ∧
        #{z | 0 < -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) ≤ i} ≤ Kp) ∧
      (i < 0 → #{z | i < -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) < 0} + 2 * #{z | -(ρ' z : ℤ) = i} ≤ Kn + 2 ∧
        #{z | i ≤ -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) < 0} ≤ Kn) := by
  intro i
  constructor
  · intro hi
    have e1 : #{z | 0 < -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) < i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
    have e2 : #{z | -(ρ' z : ℤ) = i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
    have e3 : #{z | 0 < -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) ≤ i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro z _; omega
    rw [e1, e2, e3]
    omega
  · intro hi
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
    have hj : 0 < j := by omega
    obtain ⟨h1, h2⟩ := hc j hj
    have e1 : #{z | -(j : ℤ) < -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) < 0} = #{z | 0 < ρ' z ∧ ρ' z < j} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    have e2 : #{z | -(ρ' z : ℤ) = -(j : ℤ)} = #{z | ρ' z = j} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    have e3 : #{z | -(j : ℤ) ≤ -(ρ' z : ℤ) ∧ -(ρ' z : ℤ) < 0} = #{z | 0 < ρ' z ∧ ρ' z ≤ j} := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; omega
    rw [e1, e2, e3]
    omega

lemma root_unused {W V : Type} [Fintype V] [DecidableEq V] [DecidableEq W] (f : W → V)
    (A A' : Finset W) (p : V → Prop) [DecidablePred p]
    (h : ∀ z ∈ A, p (f z) → z ∈ A') :
    #{u | p u} ≤ #{u ∈ (univ \ A.image f) | p u} + A'.card := by
  calc #{u | p u} ≤ #((univ \ A.image f).filter p ∪ A'.image f) := by
        apply card_le_card
        intro u hu
        have hpu : p u := (mem_filter.mp hu).2
        rw [mem_union]
        by_cases hm : u ∈ A.image f
        · right
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
          exact mem_image.mpr ⟨z, h z hz hpu, rfl⟩
        · left
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hm⟩, hpu⟩
    _ ≤ #{u ∈ (univ \ A.image f) | p u} + A'.card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma root_exists_high {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) {m : ℕ} (hV : Fintype.card V = 2 * m - 2)
    (hm : 2 ≤ m) :
    (∃ w, m - 1 ≤ #{z | G.Adj w z}) ∧ (∃ w, m - 1 ≤ #{z | G.Adj z w}) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
  have hsum : ∑ u : V, #{z | G.Adj u z} = ∑ z : V, #{u | G.Adj u z} := by
    simp only [card_filter]; exact sum_comm
  have htot : ∀ u : V, #{z | G.Adj u z} + #{z | G.Adj z u} = 2 * t + 1 := by
    intro u
    have := out_add_in hG u
    omega
  have hboth : ∑ u : V, #{z | G.Adj u z} + ∑ u : V, #{z | G.Adj z u} =
      (2 * t + 2) * (2 * t + 1) := by
    rw [← sum_add_distrib, sum_congr rfl (fun u _ => htot u), sum_const, card_univ, hV,
      smul_eq_mul]
    congr 1
  constructor
  · by_contra hcon0
    have hcon : ∀ u, #{z | G.Adj u z} < t + 1 := fun u => by
      by_contra h; exact hcon0 ⟨u, by omega⟩
    have : ∑ u : V, #{z | G.Adj u z} ≤ (2 * t + 2) * t := by
      calc ∑ u : V, #{z | G.Adj u z} ≤ ∑ _u : V, t :=
            sum_le_sum (fun u _ => by have := hcon u; omega)
        _ = (2 * t + 2) * t := by rw [sum_const, card_univ, hV, smul_eq_mul]; congr 1
    nlinarith
  · by_contra hcon0
    have hcon : ∀ u, #{z | G.Adj z u} < t + 1 := fun u => by
      by_contra h; exact hcon0 ⟨u, by omega⟩
    have : ∑ u : V, #{z | G.Adj z u} ≤ (2 * t + 2) * t := by
      calc ∑ u : V, #{z | G.Adj z u} ≤ ∑ _u : V, t :=
            sum_le_sum (fun u _ => by have := hcon u; omega)
        _ = (2 * t + 2) * t := by rw [sum_const, card_univ, hV, smul_eq_mul]; congr 1
    nlinarith

/-- First half of the mixed-root excess split: the in-branches are embedded recursively into a
set `H'` of high out-degree vertices, the out-branches are packed into the unused out-neighbours
of the image of the root. -/
lemma root_case_out {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v : W)
    (ha : 1 ≤ #{w | D.Adj v w}) (hb : 1 ≤ #{w | D.Adj w v})
    (H' : Finset V) (hH'card : H'.card = 2 * #(inBranch D v))
    (hHdeg : ∀ u ∈ H', #(outBranch D v) + (#(outBranch D v) - 2 * #{w | D.Adj v w}) +
        #(inBranch D v) - #{w | D.Adj w v} ≤ #{z | G.Adj u z}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  have hpart := root_card_sum hT hO hW v
  have hax := root_out_le hO v
  have hby := root_in_le hO v
  have hvin : v ∉ inBranch D v := fun h => ((root_mem_inBranch hO v v).mp h).1 rfl
  obtain ⟨A, hAdef⟩ : ∃ A : Finset W, A = insert v (inBranch D v) := ⟨_, rfl⟩
  have hvA : v ∈ A := by rw [hAdef]; exact mem_insert_self _ _
  have hAcard : A.card = #(inBranch D v) + 1 := by
    rw [hAdef, card_insert_of_notMem hvin]
  have hAmem : ∀ z, z ∈ A ↔ z = v ∨ z ∈ inBranch D v := by
    intro z; rw [hAdef, mem_insert]
  obtain ⟨u0, -⟩ := card_pos.mp (by omega : 0 < H'.card)
  have hVne : Nonempty V := ⟨u0⟩
  obtain ⟨f0, hf0⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := H') (by omega) (by omega)
  obtain ⟨f, hf⟩ : ∃ f : W → V, ∀ z, f z =
      if h : z ∈ A then (f0 ⟨z, h⟩).1 else Classical.arbitrary V := ⟨_, fun _ => rfl⟩
  have hfA : ∀ z (h : z ∈ A), f z = (f0 ⟨z, h⟩).1 := fun z h => by rw [hf, dif_pos h]
  have hfH : ∀ z ∈ A, f z ∈ H' := fun z h => by rw [hfA z h]; exact (f0 ⟨z, h⟩).2
  have hfinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
    intro a ha b hb hab
    rw [hfA a ha, hfA b hb] at hab
    exact congrArg Subtype.val (hf0 (Subtype.ext hab))
  have hfadj : ∀ a ∈ A, ∀ b ∈ A, D.Adj a b → G.Adj (f a) (f b) := by
    intro a ha b hb hab
    rw [hfA a ha, hfA b hb]
    exact f0.map_adj' (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
  obtain ⟨X, ρ', hXmem, hρpos, hρadj, hρcap⟩ := exists_branch_labeling hT v
    (univ.filter (fun w => D.Adj v w))
    (fun w hw => hO.1 _ _ (mem_filter.mp hw).2)
  have hXeq : X = outBranch D v := by
    ext z
    rw [hXmem, root_mem_outBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  rw [hXeq] at hρcap hρpos
  have hρA : ∀ z, (ρ' z : ℤ) = 0 ↔ z ∈ A := by
    intro z
    have h1 := hρpos z
    rw [hAmem, ← root_not_out_iff hT hO v z]
    constructor
    · intro h hm; have := h1.mpr hm; omega
    · intro h; by_contra hne; exact h (h1.mp (by omega))
  have hsame : ∀ a b, D.Adj a b → (ρ' a : ℤ) ≠ 0 → (ρ' b : ℤ) ≠ 0 → (ρ' a : ℤ) = ρ' b := by
    intro a b hab ha hb
    have := hρadj a b (hO.1 _ _ hab) (by omega) (by omega)
    exact_mod_cast this
  have hout : ∀ a b, D.Adj a b → a ∈ A → b ∉ A → a = v ∧ 0 < (ρ' b : ℤ) := by
    intro a b hab haA hbA
    have hbo : b ∈ outBranch D v := by
      by_contra hno
      exact hbA ((hAmem b).mpr ((root_not_out_iff hT hO v b).mp hno))
    have hbv : b ≠ v := ((root_mem_outBranch hO v b).mp hbo).1
    refine ⟨?_, by have := (hρpos b).mpr hbo; omega⟩
    rcases (hAmem a).mp haA with h | h
    · exact h
    · exfalso
      have hav : a ≠ v := ((root_mem_inBranch hO v a).mp h).1
      exact Finset.disjoint_left.mp (root_disjoint hT hO v) (root_out_adj' hO hab hav hbv hbo) h
  have hin : ∀ a b, D.Adj a b → a ∉ A → b ∈ A → b = v ∧ (ρ' a : ℤ) < 0 := by
    intro a b hab haA hbA
    exfalso
    have hao : a ∈ outBranch D v := by
      by_contra hno
      exact haA ((hAmem a).mpr ((root_not_out_iff hT hO v a).mp hno))
    have hav : a ≠ v := ((root_mem_outBranch hO v a).mp hao).1
    rcases (hAmem b).mp hbA with h | h
    · subst h
      exact Finset.disjoint_left.mp (root_disjoint hT hO b) hao (root_in_of_adj hO hab)
    · have hbv : b ≠ v := ((root_mem_inBranch hO v b).mp h).1
      exact Finset.disjoint_left.mp (root_disjoint hT hO v) (root_out_adj hO hab hav hbv hao) h
  -- counting the unused out-neighbours of the image of the root
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset W, A' = A.filter (fun z => z ≠ v ∧ ¬ D.Adj z v) :=
    ⟨_, rfl⟩
  have hA'sub : A' ⊆ inBranch D v := by
    intro z hz
    rw [hA'def, mem_filter] at hz
    rcases (hAmem z).mp hz.1 with h | h
    · exact absurd h hz.2.1
    · exact h
  have hBsub : (univ.filter (fun q => D.Adj q v)) ⊆ inBranch D v :=
    fun q hq => root_in_of_adj hO (mem_filter.mp hq).2
  have hdisj : Disjoint A' (univ.filter (fun q => D.Adj q v)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [hA'def, mem_filter] at h1
    exact h1.2.2 (mem_filter.mp h2).2
  have hA'card : A'.card + #{w | D.Adj w v} ≤ #(inBranch D v) := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hA'sub hBsub)
  have hun := root_unused f A A' (fun u => G.Adj (f v) u) (by
    intro z hz hzp
    rw [hA'def, mem_filter]
    refine ⟨hz, ?_, ?_⟩
    · rintro rfl; exact hG.1 _ hzp
    · intro hzv
      exact adj_asymm hG (hfadj z hz v hvA hzv) hzp)
  have hdegv := hHdeg (f v) (hfH v hvA)
  have hK : max #(outBranch D v) (2 * #(outBranch D v) - 2 * #{w | D.Adj v w}) ≤
      #{z ∈ (univ \ A.image f) | G.Adj (f v) z} := by
    omega
  exact embeds_of_glue ih hW hD hG v A hvA f hfinj hfadj (fun z => (ρ' z : ℤ)) hρA hsame hout hin
    (root_hcap_pos ρ' _ _ #{z ∈ (univ \ A.image f) | G.Adj z (f v)} hρcap hK)

/-- Second half of the mixed-root excess split: the out-branches are embedded recursively into a
set `L'` of low out-degree vertices, the in-branches are packed into the unused in-neighbours
of the image of the root. -/
lemma root_case_in {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) (v : W)
    (ha : 1 ≤ #{w | D.Adj v w}) (hb : 1 ≤ #{w | D.Adj w v})
    (hexc : (#(outBranch D v) - 2 * #{w | D.Adj v w}) +
      (#(inBranch D v) - 2 * #{w | D.Adj w v}) ≤ #{w | D.Adj v w} + #{w | D.Adj w v})
    (L' : Finset V) (hL'card : L'.card = 2 * #(outBranch D v))
    (hLdeg : ∀ u ∈ L', #{z | G.Adj u z} < #(outBranch D v) +
        (#(outBranch D v) - 2 * #{w | D.Adj v w}) + #(inBranch D v) - #{w | D.Adj w v}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  have hpart := root_card_sum hT hO hW v
  have hax := root_out_le hO v
  have hby := root_in_le hO v
  have hvout : v ∉ outBranch D v := fun h => ((root_mem_outBranch hO v v).mp h).1 rfl
  obtain ⟨A, hAdef⟩ : ∃ A : Finset W, A = insert v (outBranch D v) := ⟨_, rfl⟩
  have hvA : v ∈ A := by rw [hAdef]; exact mem_insert_self _ _
  have hAcard : A.card = #(outBranch D v) + 1 := by
    rw [hAdef, card_insert_of_notMem hvout]
  have hAmem : ∀ z, z ∈ A ↔ z = v ∨ z ∈ outBranch D v := by
    intro z; rw [hAdef, mem_insert]
  obtain ⟨u0, -⟩ := card_pos.mp (by omega : 0 < L'.card)
  have hVne : Nonempty V := ⟨u0⟩
  obtain ⟨f0, hf0⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := L') (by omega) (by omega)
  obtain ⟨f, hf⟩ : ∃ f : W → V, ∀ z, f z =
      if h : z ∈ A then (f0 ⟨z, h⟩).1 else Classical.arbitrary V := ⟨_, fun _ => rfl⟩
  have hfA : ∀ z (h : z ∈ A), f z = (f0 ⟨z, h⟩).1 := fun z h => by rw [hf, dif_pos h]
  have hfH : ∀ z ∈ A, f z ∈ L' := fun z h => by rw [hfA z h]; exact (f0 ⟨z, h⟩).2
  have hfinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
    intro a ha b hb hab
    rw [hfA a ha, hfA b hb] at hab
    exact congrArg Subtype.val (hf0 (Subtype.ext hab))
  have hfadj : ∀ a ∈ A, ∀ b ∈ A, D.Adj a b → G.Adj (f a) (f b) := by
    intro a ha b hb hab
    rw [hfA a ha, hfA b hb]
    exact f0.map_adj' (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab
  obtain ⟨X, ρ', hXmem, hρpos, hρadj, hρcap⟩ := exists_branch_labeling hT v
    (univ.filter (fun w => D.Adj w v))
    (fun w hw => (hO.1 _ _ (mem_filter.mp hw).2).symm)
  have hXeq : X = inBranch D v := by
    ext z
    rw [hXmem, root_mem_inBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  rw [hXeq] at hρcap hρpos
  have hρA : ∀ z, -(ρ' z : ℤ) = 0 ↔ z ∈ A := by
    intro z
    have h1 := hρpos z
    rw [hAmem, ← root_not_in_iff hT hO v z]
    constructor
    · intro h hm; have := h1.mpr hm; omega
    · intro h; by_contra hne; exact h (h1.mp (by omega))
  have hsame : ∀ a b, D.Adj a b → -(ρ' a : ℤ) ≠ 0 → -(ρ' b : ℤ) ≠ 0 →
      -(ρ' a : ℤ) = -(ρ' b : ℤ) := by
    intro a b hab ha hb
    have := hρadj a b (hO.1 _ _ hab) (by omega) (by omega)
    omega
  have hout : ∀ a b, D.Adj a b → a ∈ A → b ∉ A → a = v ∧ 0 < -(ρ' b : ℤ) := by
    intro a b hab haA hbA
    exfalso
    have hbi : b ∈ inBranch D v := by
      by_contra hno
      exact hbA ((hAmem b).mpr ((root_not_in_iff hT hO v b).mp hno))
    have hbv : b ≠ v := ((root_mem_inBranch hO v b).mp hbi).1
    rcases (hAmem a).mp haA with h | h
    · subst h
      exact Finset.disjoint_left.mp (root_disjoint hT hO a) (root_out_of_adj hO hab) hbi
    · have hav : a ≠ v := ((root_mem_outBranch hO v a).mp h).1
      exact Finset.disjoint_left.mp (root_disjoint hT hO v) (root_out_adj hO hab hav hbv h) hbi
  have hin : ∀ a b, D.Adj a b → a ∉ A → b ∈ A → b = v ∧ -(ρ' a : ℤ) < 0 := by
    intro a b hab haA hbA
    have hai : a ∈ inBranch D v := by
      by_contra hno
      exact haA ((hAmem a).mpr ((root_not_in_iff hT hO v a).mp hno))
    have hav : a ≠ v := ((root_mem_inBranch hO v a).mp hai).1
    refine ⟨?_, by have := (hρpos a).mpr hai; omega⟩
    rcases (hAmem b).mp hbA with h | h
    · exact h
    · exfalso
      have hbv : b ≠ v := ((root_mem_outBranch hO v b).mp h).1
      exact Finset.disjoint_left.mp (root_disjoint hT hO v) (root_out_adj' hO hab hav hbv h) hai
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset W, A' = A.filter (fun z => z ≠ v ∧ ¬ D.Adj v z) :=
    ⟨_, rfl⟩
  have hA'sub : A' ⊆ outBranch D v := by
    intro z hz
    rw [hA'def, mem_filter] at hz
    rcases (hAmem z).mp hz.1 with h | h
    · exact absurd h hz.2.1
    · exact h
  have hBsub : (univ.filter (fun q => D.Adj v q)) ⊆ outBranch D v :=
    fun q hq => root_out_of_adj hO (mem_filter.mp hq).2
  have hdisj : Disjoint A' (univ.filter (fun q => D.Adj v q)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [hA'def, mem_filter] at h1
    exact h1.2.2 (mem_filter.mp h2).2
  have hA'card : A'.card + #{w | D.Adj v w} ≤ #(outBranch D v) := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hA'sub hBsub)
  have hun := root_unused f A A' (fun u => G.Adj u (f v)) (by
    intro z hz hzp
    rw [hA'def, mem_filter]
    refine ⟨hz, ?_, ?_⟩
    · rintro rfl; exact hG.1 _ hzp
    · intro hzv
      exact adj_asymm hG (hfadj v hvA z hz hzv) hzp)
  have hdegv := hLdeg (f v) (hfH v hvA)
  have hoi := out_add_in hG (f v)
  have hK : max #(inBranch D v) (2 * #(inBranch D v) - 2 * #{w | D.Adj w v}) ≤
      #{z ∈ (univ \ A.image f) | G.Adj z (f v)} := by
    omega
  exact embeds_of_glue ih hW hD hG v A hvA f hfinj hfadj (fun z => -(ρ' z : ℤ)) hρA hsame hout hin
    (root_hcap_neg ρ' _ #{z ∈ (univ \ A.image f) | G.Adj (f v) z} _ hρcap hK)

/-- **Mixed-root excess theorem.** -/
theorem embeds_of_mixed_root_excess {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) (v : W)
    (ha : 1 ≤ #{w | D.Adj v w}) (hb : 1 ≤ #{w | D.Adj w v})
    (hexc : (#(outBranch D v) - 2 * #{w | D.Adj v w}) +
      (#(inBranch D v) - 2 * #{w | D.Adj w v}) ≤ #{w | D.Adj v w} + #{w | D.Adj w v}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  have hpart := root_card_sum hT hO hW v
  have hax := root_out_le hO v
  have hby := root_in_le hO v
  obtain ⟨H, hHdef⟩ : ∃ H : Finset V, H = univ.filter (fun u => #(outBranch D v) +
      (#(outBranch D v) - 2 * #{w | D.Adj v w}) + #(inBranch D v) - #{w | D.Adj w v} ≤
        #{z | G.Adj u z}) := ⟨_, rfl⟩
  have hHL := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun u => #(outBranch D v) + (#(outBranch D v) - 2 * #{w | D.Adj v w}) +
      #(inBranch D v) - #{w | D.Adj w v} ≤ #{z | G.Adj u z})
  rw [← hHdef, card_univ, hV] at hHL
  by_cases hc : 2 * #(inBranch D v) ≤ H.card
  · obtain ⟨H', hH'sub, hH'card⟩ := Finset.exists_subset_card_eq hc
    refine root_case_out ih hW hD hG v ha hb H' hH'card ?_
    intro u hu
    have := hH'sub hu
    rw [hHdef, mem_filter] at this
    exact this.2
  · have hc := not_le.mp hc
    have hc2 : 2 * #(outBranch D v) ≤ (univ.filter (fun u => ¬ (#(outBranch D v) +
      (#(outBranch D v) - 2 * #{w | D.Adj v w}) + #(inBranch D v) - #{w | D.Adj w v} ≤
        #{z | G.Adj u z}))).card := by omega
    obtain ⟨L', hL'sub, hL'card⟩ := Finset.exists_subset_card_eq hc2
    refine root_case_in hn ih hW hD hV hG v ha hb hexc L' hL'card ?_
    intro u hu
    have := hL'sub hu
    rw [mem_filter] at this
    omega

/-- Pure out-root: `v` has no in-neighbours and `2 * deg(v) ≥ n - 1`. -/
lemma root_pure_out {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) (v : W)
    (hb0 : #{w | D.Adj w v} = 0) (hdeg : n - 1 ≤ 2 * #{w | D.Adj v w}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  have hpart := root_card_sum hT hO hW v
  have hbd : ∀ q, ¬ D.Adj q v := by
    intro q h
    have hq : q ∈ (univ.filter (fun w => D.Adj w v)) := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [card_eq_zero.mp hb0] at hq
    simp at hq
  have hnoin : ∀ z, z ∉ inBranch D v := by
    intro z hz
    obtain ⟨-, w, hw, -⟩ := (root_mem_inBranch hO v z).mp hz
    exact hbd w hw
  have hy : #(inBranch D v) = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem hnoin)
  obtain ⟨⟨w0, hw0⟩, -⟩ := root_exists_high hG hV (by omega : 2 ≤ n)
  have hvA : v ∈ ({v} : Finset W) := mem_singleton_self v
  obtain ⟨X, ρ', hXmem, hρpos, hρadj, hρcap⟩ := exists_branch_labeling hT v
    (univ.filter (fun w => D.Adj v w))
    (fun w hw => hO.1 _ _ (mem_filter.mp hw).2)
  have hXeq : X = outBranch D v := by
    ext z
    rw [hXmem, root_mem_outBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  rw [hXeq] at hρcap hρpos
  have hρA : ∀ z, (ρ' z : ℤ) = 0 ↔ z ∈ ({v} : Finset W) := by
    intro z
    have h1 := hρpos z
    rw [mem_singleton]
    have h2 := root_not_out_iff hT hO v z
    constructor
    · intro h
      have : z ∉ outBranch D v := fun hm => by have := h1.mpr hm; omega
      rcases h2.mp this with h3 | h3
      · exact h3
      · exact absurd h3 (hnoin z)
    · intro h
      have : z ∉ outBranch D v := h2.mpr (Or.inl h)
      by_contra hne; exact this (h1.mp (by omega))
  have hsame : ∀ a b, D.Adj a b → (ρ' a : ℤ) ≠ 0 → (ρ' b : ℤ) ≠ 0 → (ρ' a : ℤ) = ρ' b := by
    intro a b hab ha hb
    have := hρadj a b (hO.1 _ _ hab) (by omega) (by omega)
    exact_mod_cast this
  have hout : ∀ a b, D.Adj a b → a ∈ ({v} : Finset W) → b ∉ ({v} : Finset W) →
      a = v ∧ 0 < (ρ' b : ℤ) := by
    intro a b hab haA hbA
    refine ⟨mem_singleton.mp haA, ?_⟩
    have hbo : b ∈ outBranch D v := by
      by_contra hno
      rcases (root_not_out_iff hT hO v b).mp hno with h | h
      · exact hbA (mem_singleton.mpr h)
      · exact hnoin b h
    have := (hρpos b).mpr hbo
    omega
  have hin : ∀ a b, D.Adj a b → a ∉ ({v} : Finset W) → b ∈ ({v} : Finset W) →
      b = v ∧ (ρ' a : ℤ) < 0 := by
    intro a b hab haA hbA
    rw [mem_singleton] at hbA
    subst hbA
    exact absurd hab (hbd a)
  have hfinj : ∀ a ∈ ({v} : Finset W), ∀ b ∈ ({v} : Finset W), (fun _ : W => w0) a =
      (fun _ : W => w0) b → a = b := by
    intro a ha b hb _
    rw [mem_singleton] at ha hb
    rw [ha, hb]
  have hfadj : ∀ a ∈ ({v} : Finset W), ∀ b ∈ ({v} : Finset W), D.Adj a b →
      G.Adj ((fun _ : W => w0) a) ((fun _ : W => w0) b) := by
    intro a ha b hb hab
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) (hO.1 _ _ hab).ne
  have hun := root_unused (fun _ : W => w0) ({v} : Finset W) ∅
    (fun u => G.Adj w0 u) (by
      intro z _ hzp
      exact absurd hzp (hG.1 w0))
  have hK : max #(outBranch D v) (2 * #(outBranch D v) - 2 * #{w | D.Adj v w}) ≤
      #{z ∈ (univ \ ({v} : Finset W).image (fun _ : W => w0)) |
        G.Adj w0 z} := by
    simp only [card_empty, add_zero] at hun
    have := hw0.trans hun
    omega
  exact embeds_of_glue ih hW hD hG v {v} hvA (fun _ => w0) hfinj hfadj (fun z => (ρ' z : ℤ)) hρA
    hsame hout hin
    (root_hcap_pos ρ' _ _
      #{z ∈ (univ \ ({v} : Finset W).image (fun _ : W => w0)) | G.Adj z ((fun _ : W => w0) v)}
      hρcap hK)

/-- Pure in-root: `v` has no out-neighbours and `2 * deg(v) ≥ n - 1`. -/
lemma root_pure_in {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) (v : W)
    (ha0 : #{w | D.Adj v w} = 0) (hdeg : n - 1 ≤ 2 * #{w | D.Adj w v}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := id hD
  have hpart := root_card_sum hT hO hW v
  have had : ∀ q, ¬ D.Adj v q := by
    intro q h
    have hq : q ∈ (univ.filter (fun w => D.Adj v w)) := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [card_eq_zero.mp ha0] at hq
    simp at hq
  have hnoout : ∀ z, z ∉ outBranch D v := by
    intro z hz
    obtain ⟨-, w, hw, -⟩ := (root_mem_outBranch hO v z).mp hz
    exact had w hw
  have hx : #(outBranch D v) = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem hnoout)
  obtain ⟨-, ⟨w0, hw0⟩⟩ := root_exists_high hG hV (by omega : 2 ≤ n)
  have hvA : v ∈ ({v} : Finset W) := mem_singleton_self v
  obtain ⟨X, ρ', hXmem, hρpos, hρadj, hρcap⟩ := exists_branch_labeling hT v
    (univ.filter (fun w => D.Adj w v))
    (fun w hw => (hO.1 _ _ (mem_filter.mp hw).2).symm)
  have hXeq : X = inBranch D v := by
    ext z
    rw [hXmem, root_mem_inBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  rw [hXeq] at hρcap hρpos
  have hρA : ∀ z, -(ρ' z : ℤ) = 0 ↔ z ∈ ({v} : Finset W) := by
    intro z
    have h1 := hρpos z
    rw [mem_singleton]
    have h2 := root_not_in_iff hT hO v z
    constructor
    · intro h
      have : z ∉ inBranch D v := fun hm => by have := h1.mpr hm; omega
      rcases h2.mp this with h3 | h3
      · exact h3
      · exact absurd h3 (hnoout z)
    · intro h
      have : z ∉ inBranch D v := h2.mpr (Or.inl h)
      by_contra hne; exact this (h1.mp (by omega))
  have hsame : ∀ a b, D.Adj a b → -(ρ' a : ℤ) ≠ 0 → -(ρ' b : ℤ) ≠ 0 →
      -(ρ' a : ℤ) = -(ρ' b : ℤ) := by
    intro a b hab ha hb
    have := hρadj a b (hO.1 _ _ hab) (by omega) (by omega)
    omega
  have hout : ∀ a b, D.Adj a b → a ∈ ({v} : Finset W) → b ∉ ({v} : Finset W) →
      a = v ∧ 0 < -(ρ' b : ℤ) := by
    intro a b hab haA hbA
    rw [mem_singleton] at haA
    subst haA
    exact absurd hab (had b)
  have hin : ∀ a b, D.Adj a b → a ∉ ({v} : Finset W) → b ∈ ({v} : Finset W) →
      b = v ∧ -(ρ' a : ℤ) < 0 := by
    intro a b hab haA hbA
    refine ⟨mem_singleton.mp hbA, ?_⟩
    have hai : a ∈ inBranch D v := by
      by_contra hno
      rcases (root_not_in_iff hT hO v a).mp hno with h | h
      · exact haA (mem_singleton.mpr h)
      · exact hnoout a h
    have := (hρpos a).mpr hai
    omega
  have hfinj : ∀ a ∈ ({v} : Finset W), ∀ b ∈ ({v} : Finset W), (fun _ : W => w0) a =
      (fun _ : W => w0) b → a = b := by
    intro a ha b hb _
    rw [mem_singleton] at ha hb
    rw [ha, hb]
  have hfadj : ∀ a ∈ ({v} : Finset W), ∀ b ∈ ({v} : Finset W), D.Adj a b →
      G.Adj ((fun _ : W => w0) a) ((fun _ : W => w0) b) := by
    intro a ha b hb hab
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) (hO.1 _ _ hab).ne
  have hun := root_unused (fun _ : W => w0) ({v} : Finset W) ∅
    (fun u => G.Adj u w0) (by
      intro z _ hzp
      exact absurd hzp (hG.1 w0))
  have hK : max #(inBranch D v) (2 * #(inBranch D v) - 2 * #{w | D.Adj w v}) ≤
      #{z ∈ (univ \ ({v} : Finset W).image (fun _ : W => w0)) |
        G.Adj z w0} := by
    simp only [card_empty, add_zero] at hun
    have := hw0.trans hun
    omega
  exact embeds_of_glue ih hW hD hG v {v} hvA (fun _ => w0) hfinj hfadj (fun z => -(ρ' z : ℤ)) hρA
    hsame hout hin
    (root_hcap_neg ρ' _
      #{z ∈ (univ \ ({v} : Finset W).image (fun _ : W => w0)) | G.Adj ((fun _ : W => w0) v) z}
      _ hρcap hK)

/-- **Mixed degree bound.** -/
theorem embeds_of_mixed_degree_bound {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) (v : W)
    (ha : 1 ≤ #{w | D.Adj v w}) (hb : 1 ≤ #{w | D.Adj w v})
    (hdeg : n - 1 ≤ 2 * (#{w | D.Adj v w} + #{w | D.Adj w v}) +
      min #{w | D.Adj v w} #{w | D.Adj w v}) :
    Embeds D G := by
  obtain ⟨T, hT, hO⟩ := id hD
  have hpart := root_card_sum hT hO hW v
  have hax := root_out_le hO v
  have hby := root_in_le hO v
  exact embeds_of_mixed_root_excess hn ih hW hD hV hG v ha hb (by omega)

/-- **Degree at least half.** -/
theorem embeds_of_degree_ge_half {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) (v : W)
    (hdeg : n - 1 ≤ 2 * (#{w | D.Adj v w} + #{w | D.Adj w v})) :
    Embeds D G := by
  by_cases hb0 : #{w | D.Adj w v} = 0
  · by_cases ha0 : #{w | D.Adj v w} = 0
    · omega
    · exact root_pure_out hn ih hW hD hV hG v hb0 (by omega)
  · by_cases ha0 : #{w | D.Adj v w} = 0
    · exact root_pure_in hn ih hW hD hV hG v ha0 (by omega)
    · exact embeds_of_mixed_degree_bound hn ih hW hD hV hG v (by omega) (by omega)
        (by omega)


end SumnerLowDegree

namespace SumnerFewExc

open SimpleGraph Digraph SumnerUniversalTournamentConjecture

-- The rooted greedy embedding lemma comes from iskamag, PR 1552.
lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

-- Every oriented tree on m vertices (1 <= m <= d + 1) embeds into any irreflexive digraph G
-- with min(outdeg, indeg) >= d, sending a prescribed root r to ANY prescribed vertex v0!
lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · -- Base case: |W| = 1, every vertex equals r!
      subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w
        by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · -- Inductive step: |W| = m' + 1 >= 2. Pick a leaf l != r!
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      -- Unique neighbor p of l in T
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      -- Remove l: T' = T.induce {l}ᶜ is a tree on m' vertices containing r and p!
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l)) ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      -- Choose image z of l in N+(f' p) \ img or N-(f' p) \ img!
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal
          have hbp : b = p := hl_uniq b (hO.1 a b hab)
          subst hbp
          simp only [f, hbl, ↓reduceDIte]
          exact hz_in hab
        · subst hbl
          have hap : a = p := hl_uniq a (hO.1 a b hab).symm
          subst hap
          simp only [f, hal, ↓reduceDIte]
          exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]
          exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]
        exact hf'_r

theorem degree_sum {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (v : V) :
    (Finset.univ.filter (G.Adj v)).card + (Finset.univ.filter (fun u => G.Adj u v)).card = Fintype.card V - 1 := by
  have hdisj : Disjoint (Finset.univ.filter (G.Adj v))
      (Finset.univ.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hv =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hunion : Finset.univ.filter (G.Adj v) ∪
      Finset.univ.filter (fun u => G.Adj u v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact (ne_of_adj_tourn hG h).symm
      · exact ne_of_adj_tourn hG h
    · intro h
      exact adj_or_rev_tourn hG h.symm
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hc
  exact hc

section Tree

variable {W : Type} [Fintype W] [DecidableEq W]
variable (T : SimpleGraph W) [DecidableRel T.Adj]


theorem degree_ge_two {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

theorem unique_neighbor {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

theorem path_stays_in_core {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) → ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h
          apply hno
          subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1
        omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

theorem core_isTree (hT : T.IsTree) (hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W))) :
    (T.induce (({w : W | T.degree w ≠ 1} : Set W))).IsTree := by
  have hpre : (T.induce (({w : W | T.degree w ≠ 1} : Set W))).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

theorem path_of_adjacent_leaves {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

theorem no_adjacent_leaves (hT : T.IsTree) (hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W)))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

theorem leaf_parent_exists (hT : T.IsTree) (hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W))) (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) := fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

theorem distinct_leaf_parents (hT : (T.induce (({w : W | T.degree w ≠ 1} : Set W))).IsTree)
    (hsmall : 1 < Fintype.card (({w : W | T.degree w ≠ 1} : Set W)))
    (parent : ({w : W | T.degree w = 1} : Set W) → ({w : W | T.degree w ≠ 1} : Set W)) (hp : ∀ a, T.Adj a.val (parent a).val) :
    ∃ a b : ({w : W | T.degree w = 1} : Set W), parent a ≠ parent b := by
  classical
  have : Nontrivial (({w : W | T.degree w ≠ 1} : Set W)) := Fintype.one_lt_card_iff_nontrivial.mp hsmall
  obtain ⟨p, q, hpq, hdp, hdq⟩ := hT.exists_ne_and_degree_eq_one
  have hasLeaf (v : ({w : W | T.degree w ≠ 1} : Set W)) (hv : (T.induce (({w : W | T.degree w ≠ 1} : Set W))).degree v = 1) :
      ∃ a : ({w : W | T.degree w = 1} : Set W), parent a = v := by
    by_contra! h
    have hs : T.neighborSet v.val ⊆ ({w : W | T.degree w ≠ 1} : Set W) := by
      intro w hw
      show T.degree w ≠ 1
      intro hleaf
      let a : ({w : W | T.degree w = 1} : Set W) := ⟨w, hleaf⟩
      have e := unique_neighbor T hleaf (T.adj_symm hw) (hp a)
      exact h a (Subtype.ext e.symm)
    have he := SimpleGraph.degree_induce_of_neighborSet_subset hs
    exact v.property (he.symm.trans hv)
  obtain ⟨a, ha⟩ := hasLeaf p hdp
  obtain ⟨b, hb⟩ := hasLeaf q hdq
  exact ⟨a, b, fun h => hpq (ha.symm.trans (h.trans hb))⟩

end Tree


theorem match_leaves {L V : Type} [Fintype L] [DecidableEq V]
    (used : Finset V) (raw : L → Finset V) (pivot : L → V)
    (hp : ∀ l, pivot l ∈ used ∧ pivot l ∉ raw l)
    (hdeg : ∀ l, used.card + Fintype.card L ≤ (raw l).card + 2)
    (hstrong : ∃ l, used.card + Fintype.card L ≤ (raw l).card + 1 ∨
      ∃ v ∈ used, v ≠ pivot l ∧ v ∉ raw l) :
    ∃ f : L → V, Function.Injective f ∧ ∀ l, f l ∈ raw l ∧ f l ∉ used := by
  classical
  let choices (l : L) := raw l \ used
  have hdecomp (l : L) : (choices l).card + (raw l ∩ used).card = (raw l).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hsub (l : L) : raw l ∩ used ⊆ used.erase (pivot l) :=
    fun v hv => Finset.mem_erase.mpr ⟨fun h => (hp l).2
      (h ▸ (Finset.mem_inter.mp hv).1), (Finset.mem_inter.mp hv).2⟩
  have hinter (l : L) : (raw l ∩ used).card + 1 ≤ used.card := by
    have h := Finset.card_le_card (hsub l)
    rw [Finset.card_erase_of_mem (hp l).1] at h
    have := Finset.card_pos.mpr ⟨_, (hp l).1⟩
    omega
  have hroom (l : L) : Fintype.card L - 1 ≤ (choices l).card := by
    have h := hdecomp l
    have := hinter l
    have := hdeg l
    omega
  obtain ⟨l, h⟩ := hstrong
  have hfull : Fintype.card L ≤ (choices l).card := by
    have h1 := hdecomp l
    have h2 := hinter l
    have h3 := hdeg l
    rcases h with h | ⟨v, hv, hne, hnot⟩
    · omega
    · have hv' : v ∈ used.erase (pivot l) := Finset.mem_erase.mpr ⟨hne, hv⟩
      have hsub' : raw l ∩ used ⊆ (used.erase (pivot l)).erase v :=
        fun x hx => Finset.mem_erase.mpr ⟨fun he => hnot
          (he ▸ (Finset.mem_inter.mp hx).1), hsub l hx⟩
      have h' := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem (hp l).1] at h'
      have hpos := Finset.card_pos.mpr ⟨_, hv'⟩
      rw [Finset.card_erase_of_mem (hp l).1] at hpos
      omega
  have sub_union {s : Finset L} {a : L} (ha : a ∈ s) : choices a ⊆ s.biUnion choices :=
    fun v hv => Finset.mem_biUnion.mpr ⟨a, ha, hv⟩
  have hh : ∀ s : Finset L, s.card ≤ (s.biUnion choices).card := by
    intro s
    by_cases hs : s.Nonempty
    · have hcard := Finset.card_le_univ s
      by_cases hlt : s.card < Fintype.card L
      · obtain ⟨a, ha⟩ := hs
        exact (show s.card ≤ Fintype.card L - 1 by omega).trans
          ((hroom a).trans (Finset.card_le_card (sub_union ha)))
      · have eq : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using not_lt.mp hlt)
        exact hcard.trans (hfull.trans (Finset.card_le_card
          (sub_union (eq.symm ▸ Finset.mem_univ l))))
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [he]
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hh
  exact ⟨f, hf, fun a => Finset.mem_sdiff.mp (hm a)⟩


theorem restricted_degree {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (Q : V → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card - B.card ≤
      (Finset.univ.filter (fun u : (Finset.univ \ B : Finset V) => Q u.val)).card := by
  let i : (Finset.univ \ B : Finset V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have h : (Finset.univ.filter (fun u : (Finset.univ \ B : Finset V) => Q u.val)).map i =
      (Finset.univ.filter Q) \ B := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2⟩, (Finset.mem_sdiff.mp u.property).2⟩
    · intro hv
      obtain ⟨hQ, hvB⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_map.mpr ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩, rfl⟩
  rw [← Finset.card_map i, h]
  exact Finset.le_card_sdiff _ _

set_option linter.style.existsImplication false in
/-- An oriented tree with at least two non-leaves embeds whenever the
tournament has fewer exceptional vertices than the tree has leaves. -/
theorem embeds_of_few_exceptions {n : ℕ} {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (D : Digraph W) [DecidableRel D.Adj]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = n) (hm : 1 < Fintype.card (({w : W | T.degree w ≠ 1} : Set W)))
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (hV : Fintype.card V = 2 * n - 2) (hB : ((Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1))).card < Fintype.card (({w : W | T.degree w = 1} : Set W))) :
    Embeds D G := by
  classical
  let B := (Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1))
  let host := (Finset.univ \ B : Finset V)
  let m := Fintype.card (({w : W | T.degree w ≠ 1} : Set W))
  let k := Fintype.card (({w : W | T.degree w = 1} : Set W))
  have htotal : m + k = n := by
    have h := Fintype.card_subtype_compl (fun w : W => T.degree w = 1)
    change m = Fintype.card W - k at h
    have hk := Fintype.card_le_of_injective (fun l : ({w : W | T.degree w = 1} : Set W) => l.val) Subtype.val_injective
    change k ≤ Fintype.card W at hk
    omega
  have hm' : 1 < m := hm
  have hb' : B.card < k := hB
  have hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W)) := Fintype.card_pos_iff.mp (by omega)
  have hTc := core_isTree T hT hc
  choose parent hparent using leaf_parent_exists T hT hc
  let outD (v : V) := (Finset.univ.filter (G.Adj v)).card
  let inD (v : V) := (Finset.univ.filter (fun u => G.Adj u v)).card
  have scores (v : V) : outD v + inD v = 2 * n - 3 := by
    have h := degree_sum hG v
    change outD v + inD v = Fintype.card V - 1 at h
    omega
  have normal (v : host) : outD v.val = n - 2 ∨ outD v.val = n - 1 := by
    have h := (Finset.mem_sdiff.mp v.property).2
    by_contra! h'
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have hmin (v : host) : n - 2 ≤ outD v.val ∧ n - 2 ≤ inD v.val := by
    have h := scores v.val
    rcases normal v with he | he <;> omega
  have hsize : host.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (Finset.univ \ B : Finset V).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hV]
    omega
  obtain ⟨v₀, hv₀⟩ := hsize
  let v0 : host := ⟨v₀, hv₀⟩
  let isOut (l : ({w : W | T.degree w = 1} : Set W)) := D.Adj (parent l).val l.val
  let rawAt (l : ({w : W | T.degree w = 1} : Set W)) (v : V) : Finset V :=
    if isOut l then Finset.univ.filter (G.Adj v)
    else Finset.univ.filter (fun u => G.Adj u v)
  have minRaw (l : ({w : W | T.degree w = 1} : Set W)) (v : host) : n - 2 ≤ (rawAt l v.val).card := by
    by_cases h : isOut l
    · simpa [rawAt, h, outD] using (hmin v).1
    · simpa [rawAt, h, inD] using (hmin v).2
  obtain ⟨r, hroot⟩ : ∃ r : ({w : W | T.degree w ≠ 1} : Set W),
      (∃ l, n - 1 ≤ (rawAt l v0.val).card) →
        ∃ l, parent l = r ∧ n - 1 ≤ (rawAt l v0.val).card := by
    by_cases h : ∃ l, n - 1 ≤ (rawAt l v0.val).card
    · obtain ⟨l, hl⟩ := h
      exact ⟨parent l, fun _ => ⟨l, rfl, hl⟩⟩
    · exact ⟨Classical.choice hc, fun hl => (h hl).elim⟩
  let Dc : Digraph (({w : W | T.degree w ≠ 1} : Set W)) := ⟨fun u v => D.Adj u.val v.val⟩
  let Gc : Digraph host := ⟨fun u v => G.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc := ⟨T.induce (({w : W | T.degree w ≠ 1} : Set W)), hTc,
    fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hsmall (v : host) :
      n - 2 - B.card ≤ (Finset.univ.filter (Gc.Adj v)).card ∧
      n - 2 - B.card ≤ (Finset.univ.filter (fun u => Gc.Adj u v)).card := by
    have ho := restricted_degree B (G.Adj v.val)
    have hi := restricted_degree B (fun u => G.Adj u v.val)
    have hmin' := hmin v
    exact ⟨Nat.le_trans (Nat.sub_le_sub_right hmin'.1 _) ho,
      Nat.le_trans (Nat.sub_le_sub_right hmin'.2 _) hi⟩
  obtain ⟨f, hf, hr⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc rfl hDc r
    Gc (fun v => hG.1 v.val) (n - 2 - B.card) (by omega) hsmall v0
  let fc (w : ({w : W | T.degree w ≠ 1} : Set W)) : V := (f w).val
  have hfc : Function.Injective fc := fun _ _ e => hf (Subtype.ext e)
  let used : Finset V := Finset.univ.image fc
  let pivot (l : ({w : W | T.degree w = 1} : Set W)) := fc (parent l)
  let raw (l : ({w : W | T.degree w = 1} : Set W)) := rawAt l (pivot l)
  have hused : used.card = m := by
    dsimp only [used]
    rw [Finset.card_image_of_injective _ hfc, Finset.card_univ]
  have usedMem (w : ({w : W | T.degree w ≠ 1} : Set W)) : fc w ∈ used :=
    Finset.mem_image_of_mem fc (Finset.mem_univ w)
  have hpivot (l : ({w : W | T.degree w = 1} : Set W)) : pivot l ∈ used ∧ pivot l ∉ raw l := by
    refine ⟨usedMem (parent l), ?_⟩
    by_cases h : isOut l <;> simp [raw, rawAt, h, hG.1]
  have hdeg (l : ({w : W | T.degree w = 1} : Set W)) : used.card + Fintype.card (({w : W | T.degree w = 1} : Set W)) ≤ (raw l).card + 2 := by
    have h := minRaw l (f (parent l))
    change n - 2 ≤ (raw l).card at h
    rw [hused]; change m + k ≤ (raw l).card + 2; omega
  have hstrong : ∃ l, used.card + Fintype.card (({w : W | T.degree w = 1} : Set W)) ≤ (raw l).card + 1 ∨
      ∃ v ∈ used, v ≠ pivot l ∧ v ∉ raw l := by
    by_cases hm : ∃ l, n - 1 ≤ (rawAt l v0.val).card
    · obtain ⟨l, hl, hd⟩ := hroot hm
      have he : pivot l = v0.val := by
        change (f (parent l)).val = v0.val
        rw [hl, hr]
      refine ⟨l, Or.inl ?_⟩
      rw [hused]
      change m + k ≤ (rawAt l (pivot l)).card + 1
      rw [he]
      omega
    · obtain ⟨l, j, hlj⟩ := distinct_leaf_parents T hTc hm' parent hparent
      have hv : pivot l ≠ pivot j := fun he => hlj (hfc he)
      have he : isOut l ↔ isOut j := by
        have hNo (u : ({w : W | T.degree w = 1} : Set W)) := not_exists.mp hm u
        by_cases hh : outD v0.val = n - 1
        · have hdir (u : ({w : W | T.degree w = 1} : Set W)) : ¬isOut u := by
            intro hu
            have e : (rawAt u v0.val).card = n - 1 := by simpa [rawAt, hu, outD] using hh
            exact (hNo u) e.ge
          exact iff_of_false (hdir l) (hdir j)
        · have hin : inD v0.val = n - 1 := by
            have hs := scores v0.val
            rcases normal v0 with h | h <;> omega
          have hdir (u : ({w : W | T.degree w = 1} : Set W)) : isOut u := by
            by_contra hu
            have e : (rawAt u v0.val).card = n - 1 := by simpa [rawAt, hu, inD] using hin
            exact (hNo u) e.ge
          exact iff_of_true (hdir l) (hdir j)
      rcases adj_or_rev_tourn hG hv with hjl | hlj'
      · by_cases ho : isOut l
        · have hoj := he.mp ho
          exact ⟨j, Or.inr ⟨pivot l, (hpivot l).1, hv, by
            simpa [raw, rawAt, hoj] using not_adj_rev_tourn hG hjl⟩⟩
        · exact ⟨l, Or.inr ⟨pivot j, (hpivot j).1, hv.symm, by
            simpa [raw, rawAt, ho] using not_adj_rev_tourn hG hjl⟩⟩
      · by_cases ho : isOut j
        · have hol := he.mpr ho
          exact ⟨l, Or.inr ⟨pivot j, (hpivot j).1, hv.symm, by
            simpa [raw, rawAt, hol] using not_adj_rev_tourn hG hlj'⟩⟩
        · exact ⟨j, Or.inr ⟨pivot l, (hpivot l).1, hv, by
            simpa [raw, rawAt, ho] using not_adj_rev_tourn hG hlj'⟩⟩
  obtain ⟨gL, hgL, hplaces⟩ := match_leaves used raw pivot hpivot hdeg hstrong
  have gOut (l : ({w : W | T.degree w = 1} : Set W)) (h : isOut l) : G.Adj (pivot l) (gL l) := by
    have hv := (hplaces l).1
    simpa [raw, rawAt, h] using hv
  have gIn (l : ({w : W | T.degree w = 1} : Set W)) (h : D.Adj l.val (parent l).val) : G.Adj (gL l) (pivot l) := by
    have hn : ¬isOut l := (hO.2 _ _ (hparent l)).mp h
    have hv := (hplaces l).1
    simpa [raw, rawAt, hn] using hv
  let g (w : W) : V := if h : T.degree w = 1 then gL ⟨w, h⟩ else fc ⟨w, h⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y h
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ h)).elim
    · let l : ({w : W | T.degree w = 1} : Set W) := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ h) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ h
      simp only [g, hx, hy, dif_pos, e']
      exact gIn l h'
    · let l : ({w : W | T.degree w = 1} : Set W) := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ h).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by
        change D.Adj (parent l).val y
        rwa [← e]
      simp only [g, hx, hy, dif_pos, e']
      exact gOut l h'
    · simp only [g, hx, hy]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) h
  · intro x y h
    change g x = g y at h
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, dif_pos] at h
      exact congrArg Subtype.val (hgL h)
    · simp only [g, hx, hy, dif_pos] at h
      exact ((hplaces ⟨x, hx⟩).2 (h.symm ▸ usedMem ⟨y, hy⟩)).elim
    · simp only [g, hx, hy, dif_pos] at h
      exact ((hplaces ⟨y, hy⟩).2 (h ▸ usedMem ⟨x, hx⟩)).elim
    · simp only [g, hx, hy] at h
      exact congrArg Subtype.val (hfc h)

def H1 : Prop :=
  ∀ (n : ℕ) {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    Fintype.card W = n → IsOrientedTree D →
    let L := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    2 ≤ n - L.card →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n - 2 → G.IsTournament →
      let B := Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1)
      B.card < L.card → Embeds D G

theorem few_branch : H1 := by
  intro n W _ _ D _ hW hT L hi V _ _ G _ hV hG B hb
  classical
  obtain ⟨T, hT, hO⟩ := hT
  have hdeg (w : W) : T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  have hleaves : Fintype.card {w : W // T.degree w = 1} =
      (Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card := by
    rw [Fintype.card_subtype]
    simp only [hdeg]
  have hcore : 1 < Fintype.card {w : W // T.degree w ≠ 1} := by
    rw [Fintype.card_subtype_compl, hW, hleaves]
    change 1 < n - L.card
    exact (show 1 < 2 by decide).trans_le hi
  have hbad : ((Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1))).card < Fintype.card {w : W // T.degree w = 1} := by
    rw [hleaves]
    exact hb
  exact embeds_of_few_exceptions D T hT hO hW hcore G hG hV hbad

end SumnerFewExc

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
