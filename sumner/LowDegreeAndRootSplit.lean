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
