import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib

/-!
# Unified split criteria for Sumner's universal tournament conjecture

Self-contained: only the statement file of the conjecture and Mathlib are imported. The first two
parts restate, with their proofs, the lemmas of `ArcSplit.lean` and
`LandauAndNumericArcSplit.lean` that are needed; the third part is new.

Setting: `D` is an oriented tree on `n` vertices, `G` a tournament on `2n - 2` vertices, and `ih`
is the strong induction hypothesis (every oriented tree on `2 ≤ m < n` vertices embeds in every
tournament on `2m - 2` vertices).

* `embeds_of_numeric_arc_split_sharp`, `embeds_of_numeric_arc_split` (Theorem A6): a tree arc
  `u → w` is sent to a tournament arc `x → y`. Four sizes `φ1` (out of `x`), `φ4` (into `x`),
  `φ2` (out of `y`), `φ3` (into `y`) that satisfy the numeric Hall conditions give four disjoint
  regions, and the chunks around `u` and `w` are packed inside them. No reservoir is chosen by
  hand: only numbers are checked.
* `four_class_identities_of_arc`: the sizes in these conditions, through `d⁺(x)`, `d⁺(y)` and the
  number of 3-cycles through the arc.
* `embeds_of_few_three_cycles_arc_split` (Corollary C1): it is enough to find such a numeric
  split on every arc lying in at most `(n - 1) / 2` directed 3-cycles; such an arc always exists.
* `embeds_of_split`, `embeds_of_score_in_window`, `embeds_of_strong_score_window_split`: the vertex
  split, and its form for strong tournaments where the chunks are only checked against the two
  ends of a score window `[lo, hi]`, which always contains an out-degree (Landau).
-/

namespace SumnerUnifiedSplit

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

/- ## The arc-split lemma -/

/-- **Arc-split lemma.** Let `D` be an oriented tree on `n` vertices, `G` a tournament, and assume
the induction hypothesis `ih`. Let `u → w` be an arc of `D` whose removal splits the tree into
`S_u ∋ u` and its complement `∋ w` (the only arc between the two sides is `u → w`). Let `x → y`
be an arc of `G` and `U_x`, `U_y` ANY two disjoint vertex sets avoiding `x` and `y`.

* `ρ_u` labels `S_u \ {u}` by chunks: `> 0` for branches hanging from an out-arc of `u`, `< 0` for
  branches hanging from an in-arc of `u`, `0` exactly outside `S_u \ {u}`.
  The positive chunks pack into `U_x ∩ N⁺(x)`, the negative ones into `U_x ∩ N⁻(x)`.
* `ρ_w` does the same for `S_uᶜ \ {w}` around `w`, with `U_y ∩ N⁺(y)` and `U_y ∩ N⁻(y)`.

Then `D` embeds in `G`, with `u ↦ x`, `w ↦ y`, `S_u \ {u}` inside `U_x` and `S_uᶜ \ {w}` inside
`U_y`. (The number of vertices of `G` plays no role: the capacities carry all the counting.) -/
theorem embeds_of_arc_split {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament)
    -- the tree arc and the two sides of the tree
    (u w : W) (_huw : D.Adj u w) (S_u : Finset W) (huS : u ∈ S_u) (hwS : w ∉ S_u)
    (hcut : ∀ a ∈ S_u, ∀ b ∉ S_u, (D.Adj a b → a = u ∧ b = w) ∧ ¬ D.Adj b a)
    -- the tournament arc and the two reservoirs
    (x y : V) (hxy : G.Adj x y) (U_x U_y : Finset V)
    (hxUx : x ∉ U_x) (hyUy : y ∉ U_y) (hxUy : x ∉ U_y) (hyUx : y ∉ U_x)
    (hdisj : Disjoint U_x U_y)
    -- chunks around `u`, packed around `x` inside `U_x`
    (ρ_u : W → ℤ) (hu0 : ∀ z, ρ_u z ≠ 0 ↔ z ∈ S_u ∧ z ≠ u)
    (hu_adj : ∀ a b, D.Adj a b → a ∈ S_u → b ∈ S_u →
      (a = u → 0 < ρ_u b) ∧ (b = u → ρ_u a < 0) ∧ (a ≠ u → b ≠ u → ρ_u a = ρ_u b))
    (hu_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_u z ∧ ρ_u z < i} + 2 * #{z | ρ_u z = i} ≤ #{z ∈ U_x | G.Adj x z} + 2 ∧
        #{z | 0 < ρ_u z ∧ ρ_u z ≤ i} ≤ #{z ∈ U_x | G.Adj x z}) ∧
      (i < 0 → #{z | i < ρ_u z ∧ ρ_u z < 0} + 2 * #{z | ρ_u z = i} ≤ #{z ∈ U_x | G.Adj z x} + 2 ∧
        #{z | i ≤ ρ_u z ∧ ρ_u z < 0} ≤ #{z ∈ U_x | G.Adj z x}))
    -- chunks around `w`, packed around `y` inside `U_y`
    (ρ_w : W → ℤ) (hw0 : ∀ z, ρ_w z ≠ 0 ↔ z ∉ S_u ∧ z ≠ w)
    (hw_adj : ∀ a b, D.Adj a b → a ∉ S_u → b ∉ S_u →
      (a = w → 0 < ρ_w b) ∧ (b = w → ρ_w a < 0) ∧ (a ≠ w → b ≠ w → ρ_w a = ρ_w b))
    (hw_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_w z ∧ ρ_w z < i} + 2 * #{z | ρ_w z = i} ≤ #{z ∈ U_y | G.Adj y z} + 2 ∧
        #{z | 0 < ρ_w z ∧ ρ_w z ≤ i} ≤ #{z ∈ U_y | G.Adj y z}) ∧
      (i < 0 → #{z | i < ρ_w z ∧ ρ_w z < 0} + 2 * #{z | ρ_w z = i} ≤ #{z ∈ U_y | G.Adj z y} + 2 ∧
        #{z | i ≤ ρ_w z ∧ ρ_w z < 0} ≤ #{z ∈ U_y | G.Adj z y})) :
    Embeds D G := by
  classical
  have hρuu : ρ_u u = 0 := by
    by_contra h; exact ((hu0 u).mp h).2 rfl
  have hρww : ρ_w w = 0 := by
    by_contra h; exact ((hw0 w).mp h).2 rfl
  have hwu : w ≠ u := fun h => hwS (h ▸ huS)
  have hxy_ne : x ≠ y := fun h => hG.1 x (by rw [← h] at hxy; exact hxy)
  -- the two side maps
  obtain ⟨gx, gxp, gxn, gxinj, gxadj⟩ := exists_side_map ih hW hD hG u x U_x ρ_u hρuu
    (fun a b hab ha hb =>
      (hu_adj a b hab ((hu0 a).mp ha).1 ((hu0 b).mp hb).1).2.2 ((hu0 a).mp ha).2 ((hu0 b).mp hb).2)
    hu_cap
  obtain ⟨gy, gyp, gyn, gyinj, gyadj⟩ := exists_side_map ih hW hD hG w y U_y ρ_w hρww
    (fun a b hab ha hb =>
      (hw_adj a b hab ((hw0 a).mp ha).1 ((hw0 b).mp hb).1).2.2 ((hw0 a).mp ha).2 ((hw0 b).mp hb).2)
    hw_cap
  have gxU : ∀ z, ρ_u z ≠ 0 → gx z ∈ U_x := fun z hz => by
    rcases lt_or_gt_of_ne hz with h | h
    · exact (gxn z h).1
    · exact (gxp z h).1
  have gyU : ∀ z, ρ_w z ≠ 0 → gy z ∈ U_y := fun z hz => by
    rcases lt_or_gt_of_ne hz with h | h
    · exact (gyn z h).1
    · exact (gyp z h).1
  -- the glued map
  obtain ⟨f, hf⟩ : ∃ f : W → V, ∀ z, f z =
      if z = u then x else if z = w then y else if z ∈ S_u then gx z else gy z :=
    ⟨_, fun _ => rfl⟩
  have hfu : f u = x := by rw [hf]; simp
  have hfw : f w = y := by rw [hf]; simp [hwu]
  have hfS : ∀ z, z ∈ S_u → z ≠ u → ρ_u z ≠ 0 ∧ f z = gx z ∧ gx z ∈ U_x := by
    intro z hzS hzu
    have hρ : ρ_u z ≠ 0 := (hu0 z).mpr ⟨hzS, hzu⟩
    have hzw : z ≠ w := fun h => hwS (h ▸ hzS)
    refine ⟨hρ, ?_, gxU z hρ⟩
    rw [hf]; simp [hzu, hzw, hzS]
  have hfC : ∀ z, z ∉ S_u → z ≠ w → ρ_w z ≠ 0 ∧ f z = gy z ∧ gy z ∈ U_y := by
    intro z hzS hzw
    have hρ : ρ_w z ≠ 0 := (hw0 z).mpr ⟨hzS, hzw⟩
    have hzu : z ≠ u := fun h => hzS (h ▸ huS)
    refine ⟨hρ, ?_, gyU z hρ⟩
    rw [hf]; simp [hzu, hzw, hzS]
  have hclass : ∀ z, (z = u ∧ f z = x) ∨ (z = w ∧ f z = y) ∨
      (z ∈ S_u ∧ z ≠ u ∧ ρ_u z ≠ 0 ∧ f z = gx z ∧ gx z ∈ U_x) ∨
      (z ∉ S_u ∧ z ≠ w ∧ ρ_w z ≠ 0 ∧ f z = gy z ∧ gy z ∈ U_y) := by
    intro z
    by_cases hzu : z = u
    · exact Or.inl ⟨hzu, by rw [hzu, hfu]⟩
    · by_cases hzw : z = w
      · exact Or.inr (Or.inl ⟨hzw, by rw [hzw, hfw]⟩)
      · by_cases hzS : z ∈ S_u
        · obtain ⟨h1, h2, h3⟩ := hfS z hzS hzu
          exact Or.inr (Or.inr (Or.inl ⟨hzS, hzu, h1, h2, h3⟩))
        · obtain ⟨h1, h2, h3⟩ := hfC z hzS hzw
          exact Or.inr (Or.inr (Or.inr ⟨hzS, hzw, h1, h2, h3⟩))
  refine ⟨⟨f, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩
  · -- arcs are preserved
    by_cases ha : a ∈ S_u <;> by_cases hb : b ∈ S_u
    · -- both on the `u`-side
      obtain ⟨h1, h2, -⟩ := hu_adj a b hab ha hb
      by_cases hau : a = u
      · have hb0 := h1 hau
        have hbu : b ≠ u := fun h => by rw [h, hρuu] at hb0; omega
        obtain ⟨-, hfb, -⟩ := hfS b hb hbu
        rw [hau, hfu, hfb]; exact (gxp b hb0).2
      · obtain ⟨hρa, hfa, -⟩ := hfS a ha hau
        by_cases hbu : b = u
        · rw [hbu, hfu, hfa]; exact (gxn a (h2 hbu)).2
        · obtain ⟨hρb, hfb, -⟩ := hfS b hb hbu
          rw [hfa, hfb]; exact gxadj a b hρa hρb hab
    · -- the cut arc
      obtain ⟨h1, h2⟩ := (hcut a ha b hb).1 hab
      rw [h1, h2, hfu, hfw]; exact hxy
    · exact absurd hab (hcut b hb a ha).2
    · -- both on the `w`-side
      obtain ⟨h1, h2, -⟩ := hw_adj a b hab ha hb
      by_cases haw : a = w
      · have hb0 := h1 haw
        have hbw : b ≠ w := fun h => by rw [h, hρww] at hb0; omega
        obtain ⟨-, hfb, -⟩ := hfC b hb hbw
        rw [haw, hfw, hfb]; exact (gyp b hb0).2
      · obtain ⟨hρa, hfa, -⟩ := hfC a ha haw
        by_cases hbw : b = w
        · rw [hbw, hfw, hfa]; exact (gyn a (h2 hbw)).2
        · obtain ⟨hρb, hfb, -⟩ := hfC b hb hbw
          rw [hfa, hfb]; exact gyadj a b hρa hρb hab
  · -- injectivity
    change f a = f b at hab
    rcases hclass a with ⟨ha, hfa⟩ | ⟨ha, hfa⟩ | ⟨haS, hau, hρa, hfa, hma⟩ |
        ⟨haS, haw, hρa, hfa, hma⟩ <;>
      rcases hclass b with ⟨hb, hfb⟩ | ⟨hb, hfb⟩ | ⟨hbS, hbu, hρb, hfb, hmb⟩ |
        ⟨hbS, hbw, hρb, hfb, hmb⟩ <;>
      rw [hfa, hfb] at hab
    · exact ha.trans hb.symm
    · exact absurd hab hxy_ne
    · exact absurd (by rw [hab]; exact hmb) hxUx
    · exact absurd (by rw [hab]; exact hmb) hxUy
    · exact absurd hab.symm hxy_ne
    · exact ha.trans hb.symm
    · exact absurd (by rw [hab]; exact hmb) hyUx
    · exact absurd (by rw [hab]; exact hmb) hyUy
    · exact absurd (by rw [← hab]; exact hma) hxUx
    · exact absurd (by rw [← hab]; exact hma) hyUx
    · exact gxinj a b hρa hρb hab
    · exact absurd (by rw [hab]; exact hmb) (Finset.disjoint_left.mp hdisj hma)
    · exact absurd (by rw [← hab]; exact hma) hxUy
    · exact absurd (by rw [← hab]; exact hma) hyUy
    · exact absurd (by rw [← hab]; exact hma) (Finset.disjoint_left.mp hdisj hmb)
    · exact gyinj a b hρa hρb hab

/- # Part 2: Landau window, numeric Hall and 3-cycles (from `LandauAndNumericArcSplit.lean`) -/

/- ## Counting inside a tournament-like relation -/

section Rel

variable {V : Type*} [DecidableEq V] {r : V → V → Prop} [DecidableRel r]

/-- Inside a set `S`, every `u ∈ S` beats or is beaten by each of the other `#S - 1` vertices. -/
lemma card_inside_out_add_in (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) {u : V} (hu : u ∈ S) :
    #{v ∈ S | r u v} + #{v ∈ S | r v u} = #S - 1 := by
  rw [← card_erase_of_mem hu, ← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
      · exact ⟨by rintro rfl; exact hirr _ h, hv⟩
      · exact ⟨by rintro rfl; exact hirr _ h, hv⟩
    · rintro ⟨hne, hv⟩
      by_cases h : r u v
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, not_not.mp fun h' => h ((htot u v (Ne.symm hne)).mpr h')⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_filter] at h1 h2
    have hne : u ≠ v := by rintro rfl; exact hirr _ h1.2
    exact (htot u v hne).mp h1.2 h2.2

omit [DecidableEq V] in
lemma sum_inside_comm (S : Finset V) :
    ∑ u ∈ S, #{v ∈ S | r u v} = ∑ u ∈ S, #{v ∈ S | r v u} := by
  simp only [card_filter]
  exact sum_comm

/-- The number of arcs inside `S` is `#S * (#S - 1) / 2`. -/
lemma two_mul_sum_inside (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) : 2 * ∑ u ∈ S, #{v ∈ S | r u v} = #S * (#S - 1) := by
  have h : ∑ u ∈ S, (#{v ∈ S | r u v} + #{v ∈ S | r v u}) = ∑ _u ∈ S, (#S - 1) :=
    sum_congr rfl fun u hu => card_inside_out_add_in hirr htot S hu
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  have h' := sum_inside_comm (r := r) S
  linarith

variable [Fintype V]

lemma card_mul_pred_le (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) : #S * (#S - 1) ≤ 2 * ∑ u ∈ S, #{v | r u v} := by
  rw [← two_mul_sum_inside hirr htot S]
  exact Nat.mul_le_mul_left 2
    (sum_le_sum fun u _ => card_le_card (filter_subset_filter _ (subset_univ S)))

lemma card_mul_pred_add_two_le (hirr : ∀ u, ¬ r u u)
    (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) (harc : ∃ u ∈ S, ∃ v, v ∉ S ∧ r u v) :
    #S * (#S - 1) + 2 ≤ 2 * ∑ u ∈ S, #{v | r u v} := by
  rw [← two_mul_sum_inside hirr htot S]
  obtain ⟨u, hu, v, hv, huv⟩ := harc
  have hlt : ∑ u ∈ S, #{v ∈ S | r u v} < ∑ u ∈ S, #{v | r u v} := by
    apply sum_lt_sum
      (fun u _ => card_le_card (filter_subset_filter _ (subset_univ S)))
    refine ⟨u, hu, card_lt_card ?_⟩
    rw [Finset.ssubset_iff_of_subset (filter_subset_filter _ (subset_univ S))]
    exact ⟨v, by simp [huv], by simp [hv]⟩
  omega

lemma size_bound_aux (m k X : ℕ) (h1 : (m + 1) * m ≤ 2 * X) (h2 : X + (m + 1) ≤ (m + 1) * k) :
    m + 2 ≤ 2 * k := by
  by_contra hc
  push Not at hc
  have h3 : (m + 1) * (2 * k) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

lemma size_bound_aux' (m k X : ℕ) (h1 : (m + 1) * m + 2 ≤ 2 * X)
    (h2 : X + (m + 1) ≤ (m + 1) * k) : m + 3 ≤ 2 * k := by
  by_contra hc
  push Not at hc
  have h3 : (m + 1) * (2 * k) ≤ (m + 1) * (m + 2) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

omit [DecidableEq V] in
lemma sum_add_card_le (S : Finset V) (k : ℕ) (hk : ∀ u ∈ S, #{v | r u v} + 1 ≤ k) :
    ∑ u ∈ S, #{v | r u v} + #S ≤ #S * k := by
  have h := sum_le_sum hk
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at h
  exact h

/-- A nonempty set all of whose scores are below `k` has at most `2k - 1` vertices. -/
lemma card_add_one_le (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) (hS : S.Nonempty) (k : ℕ) (hk : ∀ u ∈ S, #{v | r u v} + 1 ≤ k) :
    #S + 1 ≤ 2 * k := by
  have h1 := card_mul_pred_le hirr htot S
  have h2 := sum_add_card_le S k hk
  obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by have := hS.card_pos; omega⟩
  rw [hm] at h1 h2 ⊢
  rw [Nat.add_sub_cancel] at h1
  exact size_bound_aux m k _ h1 h2

/-- If moreover some arc leaves the set, it has at most `2k - 2` vertices. -/
lemma card_add_two_le (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) (harc : ∃ u ∈ S, ∃ v, v ∉ S ∧ r u v) (k : ℕ)
    (hk : ∀ u ∈ S, #{v | r u v} + 1 ≤ k) :
    #S + 2 ≤ 2 * k := by
  have h1 := card_mul_pred_add_two_le hirr htot S harc
  have h2 := sum_add_card_le S k hk
  have hS : S.Nonempty := by obtain ⟨u, hu, -⟩ := harc; exact ⟨u, hu⟩
  obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by have := hS.card_pos; omega⟩
  rw [hm] at h1 h2 ⊢
  rw [Nat.add_sub_cancel] at h1
  exact size_bound_aux' m k _ h1 h2

end Rel

/- ## Basic tournament facts -/

lemma adj_asymm {V : Type*} {G : Digraph V} (hG : G.IsTournament) {a b : V} (h : G.Adj a b) :
    ¬ G.Adj b a :=
  (hG.2 a b (by rintro rfl; exact hG.1 _ h)).mp h

lemma adj_or {V : Type*} {G : Digraph V} (hG : G.IsTournament) {a b : V} (hne : a ≠ b) :
    G.Adj a b ∨ G.Adj b a := by
  by_cases h : G.Adj a b
  · exact Or.inl h
  · exact Or.inr (not_not.mp fun h' => h ((hG.2 a b hne).mpr h'))

section Tournament

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

lemma out_add_in (hG : G.IsTournament) (v : V) :
    #{u | G.Adj v u} + #{u | G.Adj u v} = Fintype.card V - 1 := by
  have h := card_inside_out_add_in (r := G.Adj) hG.1 hG.2 univ (mem_univ v)
  rw [card_univ] at h
  exact h

/-- **Lemma 2 (Landau gap).** In a strongly connected tournament on `2n - 2` vertices, a window
`[lo, hi]` with `lo ≤ n - 1`, `n - 2 ≤ hi` and `n - 3 ≤ hi - lo` contains some out-degree. -/
theorem landau_score_window (hG : G.IsTournament) {n : ℕ} (hn : 3 ≤ n)
    (hV : Fintype.card V = 2 * n - 2)
    (hstrong : ∀ V1 : Finset V, V1.Nonempty → V1 ≠ Finset.univ → ∃ u ∈ V1, ∃ v ∉ V1, G.Adj u v)
    (lo hi : ℕ) (_hle : lo ≤ hi) (hlo : lo ≤ n - 1) (hhi : n - 2 ≤ hi)
    (hgap : lo + n ≤ hi + 3) :
    ∃ v : V, lo ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ hi := by
  by_contra hno
  push Not at hno
  have key : ∀ L H : Finset V, (∀ v, v ∈ L ↔ #{u | G.Adj v u} < lo) →
      (∀ v, v ∈ H ↔ hi < #{u | G.Adj v u}) → False := by
    intro L H hLm hHm
    have hflip : ∀ u v : V, u ≠ v → (G.Adj v u ↔ ¬ G.Adj u v) := fun u v h => hG.2 v u h.symm
    have hout : ∀ v ∈ L, #{u | G.Adj v u} + 1 ≤ lo := fun v hv => (hLm v).mp hv
    have hin : ∀ v ∈ H, #{u | G.Adj u v} + 1 ≤ 2 * n - 3 - hi := by
      intro v hv
      have h1 := out_add_in hG v
      have h2 := (hHm v).mp hv
      omega
    have hcov : 2 * n - 2 ≤ #L + #H := by
      rw [← hV, ← card_univ]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro v _
      rw [mem_union, hLm, hHm]
      by_cases h : #{u | G.Adj v u} < lo
      · exact Or.inl h
      · exact Or.inr (hno v (by omega))
    rcases L.eq_empty_or_nonempty with hL | hL
    · have hL0 : #L = 0 := by simp [hL]
      have hHb : #H = 0 ∨ #H + 1 ≤ 2 * (2 * n - 3 - hi) := by
        rcases H.eq_empty_or_nonempty with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (card_add_one_le (r := fun a b => G.Adj b a) hG.1 hflip H h _ hin)
      omega
    · rcases H.eq_empty_or_nonempty with hH | hH
      · have hH0 : #H = 0 := by simp [hH]
        have hLb : #L + 1 ≤ 2 * lo := card_add_one_le (r := G.Adj) hG.1 hG.2 L hL lo hout
        omega
      · obtain ⟨w, hw⟩ := hH
        have hLne : L ≠ Finset.univ := by
          intro e
          have h1 := (hLm w).mp (e ▸ mem_univ w)
          have h2 := (hHm w).mp hw
          omega
        obtain ⟨u, hu, v, hv, huv⟩ := hstrong L hL hLne
        have hvH : v ∈ H := by
          rw [hHm]
          have h1 : ¬ #{u | G.Adj v u} < lo := fun h => hv ((hLm v).mpr h)
          exact hno v (by omega)
        have huH : u ∉ H := by
          intro h
          have h1 := (hLm u).mp hu
          have h2 := (hHm u).mp h
          omega
        have hLb : #L + 2 ≤ 2 * lo :=
          card_add_two_le (r := G.Adj) hG.1 hG.2 L ⟨u, hu, v, hv, huv⟩ lo hout
        have hHb : #H + 2 ≤ 2 * (2 * n - 3 - hi) :=
          card_add_two_le (r := fun a b => G.Adj b a) hG.1 hflip H ⟨v, hvH, u, huH, huv⟩ _ hin
        omega
  exact key {v | #{u | G.Adj v u} < lo} {v | hi < #{u | G.Adj v u}} (fun v => by simp)
    (fun v => by simp)

/- ## 2. Lemma A2: numeric Hall on the four arc classes -/

omit [Fintype V] [DecidableRel G.Adj] in
lemma card_four_le {U A B C D : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    #(A ∩ U) + #(B ∩ U) + #(C ∩ U) + #(D ∩ U) ≤ #U := by
  have h1 : Disjoint (A ∩ U) (B ∩ U) := hAB.mono inter_subset_left inter_subset_left
  have h2 : Disjoint (A ∩ U) (C ∩ U) := hAC.mono inter_subset_left inter_subset_left
  have h3 : Disjoint (A ∩ U) (D ∩ U) := hAD.mono inter_subset_left inter_subset_left
  have h4 : Disjoint (B ∩ U) (C ∩ U) := hBC.mono inter_subset_left inter_subset_left
  have h5 : Disjoint (B ∩ U) (D ∩ U) := hBD.mono inter_subset_left inter_subset_left
  have h6 : Disjoint (C ∩ U) (D ∩ U) := hCD.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint h1, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨h2, h4⟩),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h3, h5⟩, h6⟩)]
  exact card_le_card (union_subset (union_subset (union_subset inter_subset_right
    inter_subset_right) inter_subset_right) inter_subset_right)

omit [Fintype V] [DecidableRel G.Adj] in
lemma card_le_inter_of_union_subset {X Y U : Finset V} (h : X ∪ Y ⊆ U) :
    #X ≤ #(X ∩ U) ∧ #Y ≤ #(Y ∩ U) :=
  ⟨card_le_card (subset_inter Subset.rfl (union_subset_left h)),
    card_le_card (subset_inter Subset.rfl (union_subset_right h))⟩

/-- The out- and in-neighbourhoods of the ends of an arc `x → y`, counted through the four classes
`A` (`x → z`, `y → z`), `M` (`x → z → y`), `B` (`z → x`, `z → y`), `C` (`y → z → x`). -/
lemma arc_cells_card (hG : G.IsTournament) {x y : V} (hxy : G.Adj x y) :
    #{z | G.Adj x z} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj x z ∧ G.Adj z y} + 1 ∧
    #{z | G.Adj y z} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj y z ∧ G.Adj z x} ∧
    #{z | G.Adj z x} = #{z | G.Adj z x ∧ G.Adj z y} + #{z | G.Adj y z ∧ G.Adj z x} := by
  refine ⟨?_, ?_, ?_⟩
  · have hset : ({z | G.Adj x z} : Finset V) =
        insert y (({z | G.Adj x z ∧ G.Adj y z} : Finset V) ∪ ({z | G.Adj x z ∧ G.Adj z y} : Finset V)) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
      constructor
      · intro h
        by_cases hz : z = y
        · exact Or.inl hz
        · rcases adj_or hG hz with h' | h'
          · exact Or.inr (Or.inr ⟨h, h'⟩)
          · exact Or.inr (Or.inl ⟨h, h'⟩)
      · rintro (rfl | ⟨h, -⟩ | ⟨h, -⟩)
        · exact hxy
        · exact h
        · exact h
    have hy : y ∉ (({z | G.Adj x z ∧ G.Adj y z} : Finset V) ∪ ({z | G.Adj x z ∧ G.Adj z y} : Finset V)) := by
      simp [hG.1 y]
    have hd : Disjoint ({z | G.Adj x z ∧ G.Adj y z} : Finset V) ({z | G.Adj x z ∧ G.Adj z y} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.2 h2.2
    rw [hset, card_insert_of_notMem hy, card_union_of_disjoint hd]
  · have hset : ({z | G.Adj y z} : Finset V) =
        ({z | G.Adj x z ∧ G.Adj y z} : Finset V) ∪ ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hne : x ≠ z := by rintro rfl; exact adj_asymm hG hxy h
        rcases adj_or hG hne with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact h
    have hd : Disjoint ({z | G.Adj x z ∧ G.Adj y z} : Finset V) ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.1 h2.2
    rw [hset, card_union_of_disjoint hd]
  · have hset : ({z | G.Adj z x} : Finset V) =
        ({z | G.Adj z x ∧ G.Adj z y} : Finset V) ∪ ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hne : z ≠ y := by rintro rfl; exact adj_asymm hG hxy h
        rcases adj_or hG hne with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h', h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact h
    have hd : Disjoint ({z | G.Adj z x ∧ G.Adj z y} : Finset V) ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.2 h2.1
    rw [hset, card_union_of_disjoint hd]

omit [Fintype V] [DecidableRel G.Adj] in
lemma disjoint_image_of_injective_ne {ι α β : Type*} [Fintype α] [Fintype β] {f : ι → V}
    (hf : Function.Injective f) (g : α → ι) (h : β → ι) (hne : ∀ a b, g a ≠ h b) :
    Disjoint (univ.image fun a => f (g a)) (univ.image fun b => f (h b)) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨a, -, rfl⟩ := mem_image.mp h1
  obtain ⟨b, -, hb⟩ := mem_image.mp h2
  exact hne a b (hf hb).symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma card_image_comp_fin {ι : Type*} {k : ℕ} {f : ι → V}
    (hf : Function.Injective f) (g : Fin k → ι) (hg : Function.Injective g) :
    #(univ.image fun a => f (g a)) = k := by
  have h := card_image_of_injective (univ : Finset (Fin k)) (hf.comp hg)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **Lemma A2 (numeric Hall on the four arc classes).** Let `x → y` be an arc of a tournament on
`2n - 2` vertices, `s = d⁺(x)`, `t = d⁺(y)` and `c` the number of 3-cycles through the arc. If the
sizes `φ1, φ2, φ3, φ4` satisfy (S) and (P), there are pairwise disjoint sets `R1 ⊆ N⁺(x)`,
`R2 ⊆ N⁻(x)`, `R3 ⊆ N⁺(y)`, `R4 ⊆ N⁻(y)` of these sizes, avoiding `x` and `y`. -/
theorem exists_disjoint_arc_regions_of_numeric (hG : G.IsTournament) {n : ℕ}
    (hV : Fintype.card V = 2 * n - 2) {x y : V} (hxy : G.Adj x y) (φ1 φ2 φ3 φ4 : ℕ)
    (hsum : φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4)
    (hS1 : φ1 + 1 ≤ #{z | G.Adj x z}) (hS2 : #{z | G.Adj x z} + φ2 ≤ 2 * n - 3)
    (hS3 : φ3 ≤ #{z | G.Adj y z}) (hS4 : #{z | G.Adj y z} + φ4 ≤ 2 * n - 4)
    (hP1 : φ1 + φ3 + 1 ≤ #{z | G.Adj x z} + #{z | G.Adj y z ∧ G.Adj z x})
    (hP2 : φ2 + φ4 + #{z | G.Adj y z} ≤ 2 * n - 4 + #{z | G.Adj y z ∧ G.Adj z x})
    (hP3 : #{z | G.Adj y z ∧ G.Adj z x} + φ1 + φ4 ≤ 2 * n - 4)
    (hP4 : #{z | G.Adj y z ∧ G.Adj z x} + #{z | G.Adj x z} + φ2 + φ3 ≤
      2 * n - 3 + #{z | G.Adj y z}) :
    ∃ R1 R2 R3 R4 : Finset V,
      (Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R1 R4 ∧
        Disjoint R2 R3 ∧ Disjoint R2 R4 ∧ Disjoint R3 R4) ∧
      (x ∉ R1 ∧ x ∉ R2 ∧ x ∉ R3 ∧ x ∉ R4) ∧ (y ∉ R1 ∧ y ∉ R2 ∧ y ∉ R3 ∧ y ∉ R4) ∧
      (#R1 = φ1 ∧ ∀ z ∈ R1, G.Adj x z) ∧ (#R2 = φ2 ∧ ∀ z ∈ R2, G.Adj z x) ∧
      (#R3 = φ3 ∧ ∀ z ∈ R3, G.Adj y z) ∧ (#R4 = φ4 ∧ ∀ z ∈ R4, G.Adj z y) := by
  classical
  obtain ⟨e1, e2, e3⟩ := arc_cells_card hG hxy
  have e4 := out_add_in hG x
  have key : ∀ cA cM cB cC : Finset V,
      (∀ z, z ∈ cA ↔ G.Adj x z ∧ G.Adj y z) → (∀ z, z ∈ cM ↔ G.Adj x z ∧ G.Adj z y) →
      (∀ z, z ∈ cB ↔ G.Adj z x ∧ G.Adj z y) → (∀ z, z ∈ cC ↔ G.Adj y z ∧ G.Adj z x) →
      #{z | G.Adj x z} = #cA + #cM + 1 → #{z | G.Adj y z} = #cA + #cC →
      #{z | G.Adj z x} = #cB + #cC → φ1 + φ3 + 1 ≤ #{z | G.Adj x z} + #cC →
      φ2 + φ4 + #{z | G.Adj y z} ≤ 2 * n - 4 + #cC → #cC + φ1 + φ4 ≤ 2 * n - 4 →
      #cC + #{z | G.Adj x z} + φ2 + φ3 ≤ 2 * n - 3 + #{z | G.Adj y z} →
      ∃ R1 R2 R3 R4 : Finset V,
        (Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R1 R4 ∧
          Disjoint R2 R3 ∧ Disjoint R2 R4 ∧ Disjoint R3 R4) ∧
        (x ∉ R1 ∧ x ∉ R2 ∧ x ∉ R3 ∧ x ∉ R4) ∧ (y ∉ R1 ∧ y ∉ R2 ∧ y ∉ R3 ∧ y ∉ R4) ∧
        (#R1 = φ1 ∧ ∀ z ∈ R1, G.Adj x z) ∧ (#R2 = φ2 ∧ ∀ z ∈ R2, G.Adj z x) ∧
        (#R3 = φ3 ∧ ∀ z ∈ R3, G.Adj y z) ∧ (#R4 = φ4 ∧ ∀ z ∈ R4, G.Adj z y) := by
    intro cA cM cB cC mA mM mB mC e1 e2 e3 hP1 hP2 hP3 hP4
    have dAM : Disjoint cA cM := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mA z).mp h1).2 ((mM z).mp h2).2
    have dAB : Disjoint cA cB := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mA z).mp h1).1 ((mB z).mp h2).1
    have dAC : Disjoint cA cC := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mA z).mp h1).1 ((mC z).mp h2).2
    have dMB : Disjoint cM cB := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mM z).mp h1).1 ((mB z).mp h2).1
    have dMC : Disjoint cM cC := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mM z).mp h1).1 ((mC z).mp h2).2
    have dBC : Disjoint cB cC := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mB z).mp h1).2 ((mC z).mp h2).1
    let t : Fin φ1 ⊕ Fin φ2 ⊕ Fin φ3 ⊕ Fin φ4 → Finset V :=
      Sum.elim (fun _ => cA ∪ cM) (Sum.elim (fun _ => cB ∪ cC)
        (Sum.elim (fun _ => cA ∪ cC) (fun _ => cB ∪ cM)))
    have hall : ∀ s : Finset (Fin φ1 ⊕ Fin φ2 ⊕ Fin φ3 ⊕ Fin φ4), #s ≤ #(s.biUnion t) := by
      intro s
      have hU := card_four_le (U := s.biUnion t) dAM dAB dAC dMB dMC dBC
      have c1 := Finset.card_toLeft_add_card_toRight (u := s)
      have c2 := Finset.card_toLeft_add_card_toRight (u := s.toRight)
      have c3 := Finset.card_toLeft_add_card_toRight (u := s.toRight.toRight)
      have b1 : #s.toLeft ≤ φ1 := by simpa using card_le_univ s.toLeft
      have b2 : #s.toRight.toLeft ≤ φ2 := by simpa using card_le_univ s.toRight.toLeft
      have b3 : #s.toRight.toRight.toLeft ≤ φ3 := by
        simpa using card_le_univ s.toRight.toRight.toLeft
      have b4 : #s.toRight.toRight.toRight ≤ φ4 := by
        simpa using card_le_univ s.toRight.toRight.toRight
      have q1 : #s.toLeft = 0 ∨
          (#cA ≤ #(cA ∩ s.biUnion t) ∧ #cM ≤ #(cM ∩ s.biUnion t)) := by
        rcases s.toLeft.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toLeft.mp hi)
      have q2 : #s.toRight.toLeft = 0 ∨
          (#cB ≤ #(cB ∩ s.biUnion t) ∧ #cC ≤ #(cC ∩ s.biUnion t)) := by
        rcases s.toRight.toLeft.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toRight.mp (mem_toLeft.mp hi))
      have q3 : #s.toRight.toRight.toLeft = 0 ∨
          (#cA ≤ #(cA ∩ s.biUnion t) ∧ #cC ≤ #(cC ∩ s.biUnion t)) := by
        rcases s.toRight.toRight.toLeft.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toRight.mp (mem_toRight.mp (mem_toLeft.mp hi)))
      have q4 : #s.toRight.toRight.toRight = 0 ∨
          (#cB ≤ #(cB ∩ s.biUnion t) ∧ #cM ≤ #(cM ∩ s.biUnion t)) := by
        rcases s.toRight.toRight.toRight.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toRight.mp (mem_toRight.mp (mem_toRight.mp hi)))
      omega
    obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
    have step : ∃ R1 R2 R3 R4 : Finset V,
        (Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R1 R4 ∧
          Disjoint R2 R3 ∧ Disjoint R2 R4 ∧ Disjoint R3 R4) ∧
        (R1 ⊆ cA ∪ cM ∧ R2 ⊆ cB ∪ cC ∧ R3 ⊆ cA ∪ cC ∧ R4 ⊆ cB ∪ cM) ∧
        (#R1 = φ1 ∧ #R2 = φ2 ∧ #R3 = φ3 ∧ #R4 = φ4) := by
      refine ⟨univ.image fun i : Fin φ1 => f (Sum.inl i),
        univ.image fun i : Fin φ2 => f (Sum.inr (Sum.inl i)),
        univ.image fun i : Fin φ3 => f (Sum.inr (Sum.inr (Sum.inl i))),
        univ.image fun i : Fin φ4 => f (Sum.inr (Sum.inr (Sum.inr i))),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ1 => Sum.inl i)
          (fun i : Fin φ2 => Sum.inr (Sum.inl i)) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ1 => Sum.inl i)
          (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ1 => Sum.inl i)
          (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ2 => Sum.inr (Sum.inl i))
          (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ2 => Sum.inr (Sum.inl i))
          (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj
          (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i)))
          (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i))) (fun a b => by simp)
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inl i)
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inr (Sum.inl i))
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inr (Sum.inr (Sum.inl i)))
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inr (Sum.inr (Sum.inr i)))
      · exact card_image_comp_fin hinj (fun i : Fin φ1 => Sum.inl i)
          (fun a b h => by simpa using h)
      · exact card_image_comp_fin hinj (fun i : Fin φ2 => Sum.inr (Sum.inl i))
          (fun a b h => by simpa using h)
      · exact card_image_comp_fin hinj (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i)))
          (fun a b h => by simpa using h)
      · exact card_image_comp_fin hinj (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i)))
          (fun a b h => by simpa using h)
    obtain ⟨R1, R2, R3, R4, hd, ⟨s1, s2, s3, s4⟩, ⟨k1, k2, k3, k4⟩⟩ := step
    have xA : x ∉ cA := fun h => hG.1 x ((mA x).mp h).1
    have xM : x ∉ cM := fun h => hG.1 x ((mM x).mp h).1
    have xB : x ∉ cB := fun h => hG.1 x ((mB x).mp h).1
    have xC : x ∉ cC := fun h => hG.1 x ((mC x).mp h).2
    have yA : y ∉ cA := fun h => hG.1 y ((mA y).mp h).2
    have yM : y ∉ cM := fun h => hG.1 y ((mM y).mp h).2
    have yB : y ∉ cB := fun h => hG.1 y ((mB y).mp h).2
    have yC : y ∉ cC := fun h => hG.1 y ((mC y).mp h).1
    refine ⟨R1, R2, R3, R4, hd, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨k1, ?_⟩, ⟨k2, ?_⟩, ⟨k3, ?_⟩, ⟨k4, ?_⟩⟩
    · intro h; rcases mem_union.mp (s1 h) with h' | h'
      · exact xA h'
      · exact xM h'
    · intro h; rcases mem_union.mp (s2 h) with h' | h'
      · exact xB h'
      · exact xC h'
    · intro h; rcases mem_union.mp (s3 h) with h' | h'
      · exact xA h'
      · exact xC h'
    · intro h; rcases mem_union.mp (s4 h) with h' | h'
      · exact xB h'
      · exact xM h'
    · intro h; rcases mem_union.mp (s1 h) with h' | h'
      · exact yA h'
      · exact yM h'
    · intro h; rcases mem_union.mp (s2 h) with h' | h'
      · exact yB h'
      · exact yC h'
    · intro h; rcases mem_union.mp (s3 h) with h' | h'
      · exact yA h'
      · exact yC h'
    · intro h; rcases mem_union.mp (s4 h) with h' | h'
      · exact yB h'
      · exact yM h'
    · intro z hz; rcases mem_union.mp (s1 hz) with h | h
      · exact ((mA z).mp h).1
      · exact ((mM z).mp h).1
    · intro z hz; rcases mem_union.mp (s2 hz) with h | h
      · exact ((mB z).mp h).1
      · exact ((mC z).mp h).2
    · intro z hz; rcases mem_union.mp (s3 hz) with h | h
      · exact ((mA z).mp h).2
      · exact ((mC z).mp h).1
    · intro z hz; rcases mem_union.mp (s4 hz) with h | h
      · exact ((mB z).mp h).2
      · exact ((mM z).mp h).2
  exact key {z | G.Adj x z ∧ G.Adj y z} {z | G.Adj x z ∧ G.Adj z y}
    {z | G.Adj z x ∧ G.Adj z y} {z | G.Adj y z ∧ G.Adj z x}
    (fun z => by simp) (fun z => by simp) (fun z => by simp) (fun z => by simp)
    e1 e2 e3 hP1 hP2 hP3 hP4

/- ## 3. Lemma A4: 3-cycles through arcs -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mul_pred_add_self (s : ℕ) : s * (s - 1) + s = s * s := by
  cases s with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel]; ring

/-- **Lemma A5 (local version).** For a vertex `x` with out-degree `s`, the out-degrees of its
out-neighbours sum to the number of 3-cycles through the arcs leaving `x` plus `s (s - 1) / 2`. -/
lemma sum_out_scores_local (hG : G.IsTournament) (x : V) :
    2 * ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z} + #{y | G.Adj x y} =
      2 * ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} +
        #{y | G.Adj x y} * #{y | G.Adj x y} := by
  have hsplit : ∀ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z} =
      #{z | G.Adj y z ∧ G.Adj z x} + #{z ∈ ({y | G.Adj x y} : Finset V) | G.Adj y z} := by
    intro y hy
    have hxy : G.Adj x y := (mem_filter.mp hy).2
    rw [← card_union_of_disjoint]
    · congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hne : x ≠ z := by rintro rfl; exact adj_asymm hG hxy h
        rcases adj_or hG hne with h' | h'
        · exact Or.inr ⟨h', h⟩
        · exact Or.inl ⟨h, h'⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact h
    · rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.2 h2.1
  have h2 := two_mul_sum_inside (r := G.Adj) hG.1 hG.2 ({y | G.Adj x y} : Finset V)
  have h3 := mul_pred_add_self #{y | G.Adj x y}
  rw [sum_congr rfl hsplit, sum_add_distrib]
  linarith

/-- **Lemma A4, as an exact identity without subtraction.** With `c(x, y)` the number of 3-cycles
through the arc `x → y`: `2 Σ_{x → y} c(x, y) + Σ_v d⁺(v)² = 2 Σ_v d⁺(v) d⁻(v) + Σ_v d⁺(v)`. -/
theorem sum_three_cycles_arc_identity_add (hG : G.IsTournament) :
    2 * ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} +
        ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj v u} =
      2 * ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v} + ∑ v : V, #{u | G.Adj v u} := by
  have hT : ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z} =
      ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v} := by
    have h := Finset.sum_comm' (s := (univ : Finset V))
      (t := fun x => ({y | G.Adj x y} : Finset V)) (t' := (univ : Finset V))
      (s' := fun y => ({x | G.Adj x y} : Finset V)) (f := fun _ y => #{z | G.Adj y z})
      (by simp)
    rw [h]
    exact sum_congr rfl fun y _ => by rw [sum_const, smul_eq_mul, mul_comm]
  have hloc := sum_congr rfl
    (fun x (_ : x ∈ (univ : Finset V)) => sum_out_scores_local hG x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hloc
  linarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma key_ineq (q d e : ℤ) (h : d + e = 2 * q + 1) :
    2 * (d * e) + 2 * q * d + d ≤ d * d + (3 * q * q + 3 * q) := by
  have he : e = 2 * q + 1 - d := by linarith
  subst he
  have h0 : 0 ≤ (d - q) * (d - q - 1) := by
    rcases le_or_gt d q with h1 | h1
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by omega)
  nlinarith [h0]

/-- **Lemma A4, consequence.** Every tournament on `2n - 2` vertices has an arc lying in at most
`(n - 1) / 2` directed 3-cycles. -/
theorem exists_arc_few_three_cycles (hG : G.IsTournament) {n : ℕ} (hn : 2 ≤ n)
    (hV : Fintype.card V = 2 * n - 2) :
    ∃ x y : V, G.Adj x y ∧ #{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2 := by
  by_contra hno
  push Not at hno
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  have hN : Fintype.card V = 2 * q + 2 := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = (q + 2 - 1) / 2 := ⟨_, rfl⟩
  rw [← hk] at hno
  have hqk : 3 * q + 2 ≤ 2 * k + 2 + 2 * q := by omega
  have hid := sum_three_cycles_arc_identity_add hG
  have hSd : 2 * ∑ v : V, #{u | G.Adj v u} = (2 * q + 2) * (2 * q + 1) := by
    have h := two_mul_sum_inside (r := G.Adj) hG.1 hG.2 (univ : Finset V)
    rw [card_univ, hN, show 2 * q + 2 - 1 = 2 * q + 1 by omega] at h
    exact h
  have hpv : ∀ v : V, 2 * (#{u | G.Adj v u} * #{u | G.Adj u v}) + 2 * q * #{u | G.Adj v u} +
      #{u | G.Adj v u} ≤ #{u | G.Adj v u} * #{u | G.Adj v u} + (3 * q * q + 3 * q) := by
    intro v
    have h := out_add_in hG v
    rw [hN, show 2 * q + 2 - 1 = 2 * q + 1 by omega] at h
    have h' := key_ineq (q : ℤ) (#{u | G.Adj v u} : ℤ) (#{u | G.Adj u v} : ℤ)
      (by exact_mod_cast h)
    exact_mod_cast h'
  have hsum := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hpv v)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, hN] at hsum
  have hC : (k + 1) * ∑ v : V, #{u | G.Adj v u} ≤
      ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    calc (k + 1) * #{u | G.Adj x u}
        = ∑ _y ∈ ({y | G.Adj x y} : Finset V), (k + 1) := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun y hy => hno x y (mem_filter.mp hy).2
  have hm := Nat.mul_le_mul_right (∑ v : V, #{u | G.Adj v u}) hqk
  have hSd' : (3 * q + 2) * (2 * ∑ v : V, #{u | G.Adj v u}) =
      (3 * q + 2) * ((2 * q + 2) * (2 * q + 1)) := by rw [hSd]
  generalize (∑ v : V, #{u | G.Adj v u}) = Sd at *
  generalize (∑ v : V, #{u | G.Adj v u} * #{u | G.Adj v u}) = Sdd at *
  generalize (∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v}) = Sde at *
  generalize (∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V),
    #{z | G.Adj y z ∧ G.Adj z x}) = C at *
  nlinarith [Nat.zero_le (q * q), Nat.zero_le q]

end Tournament

/- # Part 3: unified criteria -/

/- ## Counting around an arc -/

lemma card_eq_add_of_mem_iff {V : Type*} [DecidableEq V] {S P Q : Finset V}
    (h : ∀ z, z ∈ S ↔ z ∈ P ∨ z ∈ Q) (hd : ∀ z, z ∈ P → z ∉ Q) : #S = #P + #Q := by
  rw [← card_union_of_disjoint (Finset.disjoint_left.mpr hd)]
  congr 1
  ext z
  rw [h, mem_union]

/-- Inside `P ∪ Q`, a predicate true on `P` and false on `Q` selects exactly `P`. -/
lemma card_filter_union_left {V : Type*} [DecidableEq V] {P Q : Finset V} {p : V → Prop}
    [DecidablePred p] (hP : ∀ z ∈ P, p z) (hQ : ∀ z ∈ Q, ¬ p z) : #{z ∈ P ∪ Q | p z} = #P := by
  congr 1
  ext z
  simp only [mem_filter, mem_union]
  exact ⟨fun h => h.1.elim id (fun hq => absurd h.2 (hQ z hq)), fun h => ⟨Or.inl h, hP z h⟩⟩

lemma card_filter_union_right {V : Type*} [DecidableEq V] {P Q : Finset V} {p : V → Prop}
    [DecidablePred p] (hP : ∀ z ∈ P, p z) (hQ : ∀ z ∈ Q, ¬ p z) : #{z ∈ Q ∪ P | p z} = #P := by
  rw [union_comm]
  exact card_filter_union_left hP hQ

/-- Everything a third vertex `z` can do around an arc `x → y` of a tournament. -/
lemma arc_local_facts {V : Type*} {G : Digraph V} (hG : G.IsTournament) {x y : V}
    (hxy : G.Adj x y) (z : V) :
    (G.Adj x z → z ≠ x) ∧ (G.Adj z x → z ≠ x) ∧ (G.Adj y z → z ≠ y) ∧ (G.Adj z y → z ≠ y) ∧
    (z ≠ x → G.Adj x z ∨ G.Adj z x) ∧ (z ≠ y → G.Adj y z ∨ G.Adj z y) ∧
    (G.Adj x z → ¬ G.Adj z x) ∧ (G.Adj y z → ¬ G.Adj z y) ∧
    (G.Adj y z → z ≠ x) ∧ (G.Adj z x → z ≠ y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro h rfl; exact hG.1 _ h
  · rintro h rfl; exact hG.1 _ h
  · rintro h rfl; exact hG.1 _ h
  · rintro h rfl; exact hG.1 _ h
  · intro h; exact adj_or hG (Ne.symm h)
  · intro h; exact adj_or hG (Ne.symm h)
  · exact adj_asymm hG
  · exact adj_asymm hG
  · rintro h rfl; exact adj_asymm hG hxy h
  · rintro h rfl; exact adj_asymm hG hxy h

/-- The sets of the numeric conditions, cut into the four classes of an arc `x → y`:
`A_out` (`x → z`, `y → z`), `M` (`x → z → y`), `A_in` (`z → x`, `z → y`), `B` (`y → z → x`). -/
lemma arc_class_cards {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) {x y : V} (hxy : G.Adj x y) :
    #{z | G.Adj x z ∧ z ≠ y} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj x z ∧ G.Adj z y} ∧
    #{z | G.Adj z y ∧ z ≠ x} = #{z | G.Adj z x ∧ G.Adj z y} + #{z | G.Adj x z ∧ G.Adj z y} ∧
    #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)} =
      #{z | G.Adj x z ∧ z ≠ y} + #{z | G.Adj y z ∧ G.Adj z x} ∧
    #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)} =
      #{z | G.Adj z y ∧ z ≠ x} + #{z | G.Adj y z ∧ G.Adj z x} ∧
    #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj z y)} =
      #{z | G.Adj x z ∧ z ≠ y} + #{z | G.Adj z x ∧ G.Adj z y} ∧
    #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj y z ∨ G.Adj z x)} =
      #{z | G.Adj y z} + #{z | G.Adj z x ∧ G.Adj z y} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine card_eq_add_of_mem_iff (fun z => ?_) (fun z => ?_) <;>
    · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := arc_local_facts hG hxy z
      simp only [mem_filter, mem_univ, true_and]
      grind

/-- **The four-class identities of an arc.** For an arc `x → y` of a tournament on `2n - 2`
vertices, with `b` the number of directed 3-cycles through the arc (`y → z → x`):
`d⁺(y) = a_out + b`, `d⁺(x) - 1 = a_out + m`, the vertices beaten by `x` or `y` number
`d⁺(x) - 1 + b`, and the vertices beating `x` or `y` number `2n - 4 - d⁺(y) + b`. -/
theorem four_class_identities_of_arc {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) {n : ℕ} (hV : Fintype.card V = 2 * n - 2)
    {x y : V} (hxy : G.Adj x y) :
    #{z | G.Adj y z} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj y z ∧ G.Adj z x} ∧
    #{z | G.Adj x z ∧ z ≠ y} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj x z ∧ G.Adj z y} ∧
    #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)} =
      #{z | G.Adj x z} - 1 + #{z | G.Adj y z ∧ G.Adj z x} ∧
    #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)} =
      2 * n - 4 - #{z | G.Adj y z} + #{z | G.Adj y z ∧ G.Adj z x} := by
  obtain ⟨c1, c2, c3, c4, -, -⟩ := arc_class_cards hG hxy
  obtain ⟨e1, e2, e3⟩ := arc_cells_card hG hxy
  have e4 := out_add_in hG x
  rw [hV] at e4
  exact ⟨e2, c1, by omega, by omega⟩

/- ## Theorem A6: the numeric arc-split criterion -/

/-- **Theorem A6 (numeric arc split, sharp Hall form).** Let `u → w` be a cut arc of the tree
(`S_u` on the side of `u`), `x → y` an arc of the tournament, and `φ1`, `φ4`, `φ2`, `φ3` four
sizes: out of `x` (avoiding `y`), into `x`, out of `y`, into `y` (avoiding `x`). If every pair of
sizes fits in the union of its two neighbourhoods and the total is at most `2n - 4`, and the
chunks around `u` fit in `φ1` and `φ4`, those around `w` in `φ2` and `φ3`, then `D` embeds in
`G`. -/
theorem embeds_of_numeric_arc_split_sharp {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2)
    -- the tree arc and the two sides of the tree
    (u w : W) (huw : D.Adj u w) (S_u : Finset W) (huS : u ∈ S_u) (hwS : w ∉ S_u)
    (hcut : ∀ a ∈ S_u, ∀ b ∉ S_u, (D.Adj a b → a = u ∧ b = w) ∧ ¬ D.Adj b a)
    -- the tournament arc and the four sizes
    (x y : V) (hxy : G.Adj x y) (φ1 φ2 φ3 φ4 : ℕ)
    (h1 : φ1 ≤ #{z | G.Adj x z ∧ z ≠ y}) (h4 : φ4 ≤ #{z | G.Adj z x})
    (h2 : φ2 ≤ #{z | G.Adj y z}) (h3 : φ3 ≤ #{z | G.Adj z y ∧ z ≠ x})
    (h12 : φ1 + φ2 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)})
    (h34 : φ3 + φ4 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)})
    (h13 : φ1 + φ3 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj z y)})
    (h24 : φ2 + φ4 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj y z ∨ G.Adj z x)})
    (hsum : φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4)
    -- chunks around `u`: out-chunks within `φ1`, in-chunks within `φ4`
    (ρ_u : W → ℤ) (hu0 : ∀ z, ρ_u z ≠ 0 ↔ z ∈ S_u ∧ z ≠ u)
    (hu_adj : ∀ a b, D.Adj a b → a ∈ S_u → b ∈ S_u →
      (a = u → 0 < ρ_u b) ∧ (b = u → ρ_u a < 0) ∧ (a ≠ u → b ≠ u → ρ_u a = ρ_u b))
    (hu_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_u z ∧ ρ_u z < i} + 2 * #{z | ρ_u z = i} ≤ φ1 + 2 ∧
        #{z | 0 < ρ_u z ∧ ρ_u z ≤ i} ≤ φ1) ∧
      (i < 0 → #{z | i < ρ_u z ∧ ρ_u z < 0} + 2 * #{z | ρ_u z = i} ≤ φ4 + 2 ∧
        #{z | i ≤ ρ_u z ∧ ρ_u z < 0} ≤ φ4))
    -- chunks around `w`: out-chunks within `φ2`, in-chunks within `φ3`
    (ρ_w : W → ℤ) (hw0 : ∀ z, ρ_w z ≠ 0 ↔ z ∉ S_u ∧ z ≠ w)
    (hw_adj : ∀ a b, D.Adj a b → a ∉ S_u → b ∉ S_u →
      (a = w → 0 < ρ_w b) ∧ (b = w → ρ_w a < 0) ∧ (a ≠ w → b ≠ w → ρ_w a = ρ_w b))
    (hw_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_w z ∧ ρ_w z < i} + 2 * #{z | ρ_w z = i} ≤ φ2 + 2 ∧
        #{z | 0 < ρ_w z ∧ ρ_w z ≤ i} ≤ φ2) ∧
      (i < 0 → #{z | i < ρ_w z ∧ ρ_w z < 0} + 2 * #{z | ρ_w z = i} ≤ φ3 + 2 ∧
        #{z | i ≤ ρ_w z ∧ ρ_w z < 0} ≤ φ3)) :
    Embeds D G := by
  classical
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := arc_class_cards hG hxy
  obtain ⟨e1, e2, e3⟩ := arc_cells_card hG hxy
  have e4 := out_add_in hG x
  rw [hV] at e4
  -- the four regions: out of `x`, into `x`, out of `y`, into `y`
  obtain ⟨Rxo, Rxi, Ryo, Ryi, ⟨dxoxi, dxoyo, dxoyi, dxiyo, dxiyi, dyoyi⟩, ⟨x1, x2, x3, x4⟩,
      ⟨y1, y2, y3, y4⟩, ⟨k1, m1⟩, ⟨k2, m2⟩, ⟨k3, m3⟩, ⟨k4, m4⟩⟩ :=
    exists_disjoint_arc_regions_of_numeric hG hV hxy φ1 φ4 φ2 φ3 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have fxo : #{z ∈ Rxo ∪ Rxi | G.Adj x z} = φ1 := by
    rw [← k1]
    exact card_filter_union_left m1 (fun z hz => adj_asymm hG (m2 z hz))
  have fxi : #{z ∈ Rxo ∪ Rxi | G.Adj z x} = φ4 := by
    rw [← k2]
    exact card_filter_union_right m2 (fun z hz => adj_asymm hG (m1 z hz))
  have fyo : #{z ∈ Ryo ∪ Ryi | G.Adj y z} = φ2 := by
    rw [← k3]
    exact card_filter_union_left m3 (fun z hz => adj_asymm hG (m4 z hz))
  have fyi : #{z ∈ Ryo ∪ Ryi | G.Adj z y} = φ3 := by
    rw [← k4]
    exact card_filter_union_right m4 (fun z hz => adj_asymm hG (m3 z hz))
  refine embeds_of_arc_split ih hW hD hG u w huw S_u huS hwS hcut x y hxy (Rxo ∪ Rxi)
    (Ryo ∪ Ryi) (fun h => (mem_union.mp h).elim x1 x2) (fun h => (mem_union.mp h).elim y3 y4)
    (fun h => (mem_union.mp h).elim x3 x4) (fun h => (mem_union.mp h).elim y1 y2)
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dxoyo, dxoyi⟩,
      disjoint_union_right.mpr ⟨dxiyo, dxiyi⟩⟩)
    ρ_u hu0 hu_adj ?_ ρ_w hw0 hw_adj ?_
  · intro i; rw [fxo, fxi]; exact hu_cap i
  · intro i; rw [fyo, fyi]; exact hw_cap i

/-- **Theorem A6 (numeric arc-split criterion).** The same with the two cross conditions in their
simple form: `φ1 + φ3` within the out-neighbours of `x` other than `y`, and `φ2 + φ4` within the
out-neighbours of `y`. -/
theorem embeds_of_numeric_arc_split {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2)
    (u w : W) (huw : D.Adj u w) (S_u : Finset W) (huS : u ∈ S_u) (hwS : w ∉ S_u)
    (hcut : ∀ a ∈ S_u, ∀ b ∉ S_u, (D.Adj a b → a = u ∧ b = w) ∧ ¬ D.Adj b a)
    (x y : V) (hxy : G.Adj x y) (φ1 φ2 φ3 φ4 : ℕ)
    (h1 : φ1 ≤ #{z | G.Adj x z ∧ z ≠ y}) (h4 : φ4 ≤ #{z | G.Adj z x})
    (h2 : φ2 ≤ #{z | G.Adj y z}) (h3 : φ3 ≤ #{z | G.Adj z y ∧ z ≠ x})
    (h12 : φ1 + φ2 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)})
    (h34 : φ3 + φ4 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)})
    (h13 : φ1 + φ3 ≤ #{z | G.Adj x z ∧ z ≠ y})
    (h24 : φ2 + φ4 ≤ #{z | G.Adj y z})
    (hsum : φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4)
    (ρ_u : W → ℤ) (hu0 : ∀ z, ρ_u z ≠ 0 ↔ z ∈ S_u ∧ z ≠ u)
    (hu_adj : ∀ a b, D.Adj a b → a ∈ S_u → b ∈ S_u →
      (a = u → 0 < ρ_u b) ∧ (b = u → ρ_u a < 0) ∧ (a ≠ u → b ≠ u → ρ_u a = ρ_u b))
    (hu_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_u z ∧ ρ_u z < i} + 2 * #{z | ρ_u z = i} ≤ φ1 + 2 ∧
        #{z | 0 < ρ_u z ∧ ρ_u z ≤ i} ≤ φ1) ∧
      (i < 0 → #{z | i < ρ_u z ∧ ρ_u z < 0} + 2 * #{z | ρ_u z = i} ≤ φ4 + 2 ∧
        #{z | i ≤ ρ_u z ∧ ρ_u z < 0} ≤ φ4))
    (ρ_w : W → ℤ) (hw0 : ∀ z, ρ_w z ≠ 0 ↔ z ∉ S_u ∧ z ≠ w)
    (hw_adj : ∀ a b, D.Adj a b → a ∉ S_u → b ∉ S_u →
      (a = w → 0 < ρ_w b) ∧ (b = w → ρ_w a < 0) ∧ (a ≠ w → b ≠ w → ρ_w a = ρ_w b))
    (hw_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_w z ∧ ρ_w z < i} + 2 * #{z | ρ_w z = i} ≤ φ2 + 2 ∧
        #{z | 0 < ρ_w z ∧ ρ_w z ≤ i} ≤ φ2) ∧
      (i < 0 → #{z | i < ρ_w z ∧ ρ_w z < 0} + 2 * #{z | ρ_w z = i} ≤ φ3 + 2 ∧
        #{z | i ≤ ρ_w z ∧ ρ_w z < 0} ≤ φ3)) :
    Embeds D G := by
  obtain ⟨-, -, -, -, c5, c6⟩ := arc_class_cards hG hxy
  exact embeds_of_numeric_arc_split_sharp ih hW hD hG hV u w huw S_u huS hwS hcut x y hxy
    φ1 φ2 φ3 φ4 h1 h4 h2 h3 h12 h34 (by omega) (by omega) hsum
    ρ_u hu0 hu_adj hu_cap ρ_w hw0 hw_adj hw_cap

/- ## Corollary C1: an arc in few 3-cycles -/

/-- The tree `D` has a numeric arc split at the tournament arc `x → y`: a cut arc `u → w` with
side `S_u`, sizes `φ1`, `φ2`, `φ3`, `φ4` and chunkings `ρ_u`, `ρ_w` satisfying every hypothesis
of `embeds_of_numeric_arc_split_sharp`. -/
def NumericArcSplitAt {W : Type} [Fintype W] (D : Digraph W)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (n : ℕ) (x y : V) : Prop :=
  ∃ (u w : W) (S_u : Finset W) (φ1 φ2 φ3 φ4 : ℕ) (ρ_u ρ_w : W → ℤ),
    D.Adj u w ∧ u ∈ S_u ∧ w ∉ S_u ∧
    (∀ a ∈ S_u, ∀ b ∉ S_u, (D.Adj a b → a = u ∧ b = w) ∧ ¬ D.Adj b a) ∧
    (φ1 ≤ #{z | G.Adj x z ∧ z ≠ y} ∧ φ4 ≤ #{z | G.Adj z x} ∧
      φ2 ≤ #{z | G.Adj y z} ∧ φ3 ≤ #{z | G.Adj z y ∧ z ≠ x}) ∧
    (φ1 + φ2 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)} ∧
      φ3 + φ4 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj z x ∨ G.Adj z y)} ∧
      φ1 + φ3 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj z y)} ∧
      φ2 + φ4 ≤ #{z | z ≠ x ∧ z ≠ y ∧ (G.Adj y z ∨ G.Adj z x)} ∧
      φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4) ∧
    ((∀ z, ρ_u z ≠ 0 ↔ z ∈ S_u ∧ z ≠ u) ∧
      (∀ a b, D.Adj a b → a ∈ S_u → b ∈ S_u →
        (a = u → 0 < ρ_u b) ∧ (b = u → ρ_u a < 0) ∧ (a ≠ u → b ≠ u → ρ_u a = ρ_u b)) ∧
      ∀ i : ℤ,
        (0 < i → #{z | 0 < ρ_u z ∧ ρ_u z < i} + 2 * #{z | ρ_u z = i} ≤ φ1 + 2 ∧
          #{z | 0 < ρ_u z ∧ ρ_u z ≤ i} ≤ φ1) ∧
        (i < 0 → #{z | i < ρ_u z ∧ ρ_u z < 0} + 2 * #{z | ρ_u z = i} ≤ φ4 + 2 ∧
          #{z | i ≤ ρ_u z ∧ ρ_u z < 0} ≤ φ4)) ∧
    ((∀ z, ρ_w z ≠ 0 ↔ z ∉ S_u ∧ z ≠ w) ∧
      (∀ a b, D.Adj a b → a ∉ S_u → b ∉ S_u →
        (a = w → 0 < ρ_w b) ∧ (b = w → ρ_w a < 0) ∧ (a ≠ w → b ≠ w → ρ_w a = ρ_w b)) ∧
      ∀ i : ℤ,
        (0 < i → #{z | 0 < ρ_w z ∧ ρ_w z < i} + 2 * #{z | ρ_w z = i} ≤ φ2 + 2 ∧
          #{z | 0 < ρ_w z ∧ ρ_w z ≤ i} ≤ φ2) ∧
        (i < 0 → #{z | i < ρ_w z ∧ ρ_w z < 0} + 2 * #{z | ρ_w z = i} ≤ φ3 + 2 ∧
          #{z | i ≤ ρ_w z ∧ ρ_w z < 0} ≤ φ3))

/-- A numeric arc split at one arc of the tournament embeds the tree. -/
theorem embeds_of_numericArcSplitAt {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2)
    {x y : V} (hxy : G.Adj x y) (hsplit : NumericArcSplitAt D G n x y) :
    Embeds D G := by
  obtain ⟨u, w, S_u, φ1, φ2, φ3, φ4, ρ_u, ρ_w, huw, huS, hwS, hcut, ⟨h1, h4, h2, h3⟩,
    ⟨h12, h34, h13, h24, hsum⟩, ⟨hu0, hu_adj, hu_cap⟩, ⟨hw0, hw_adj, hw_cap⟩⟩ := hsplit
  exact embeds_of_numeric_arc_split_sharp ih hW hD hG hV u w huw S_u huS hwS hcut x y hxy
    φ1 φ2 φ3 φ4 h1 h4 h2 h3 h12 h34 h13 h24 hsum ρ_u hu0 hu_adj hu_cap ρ_w hw0 hw_adj hw_cap

/-- **Corollary C1 (universal few-3-cycles arc split).** Every tournament on `2n - 2` vertices
has an arc `x → y` lying in at most `(n - 1) / 2` directed 3-cycles. So it is enough to produce a
numeric arc split on the arcs with this property: if every such arc admits one, `D` embeds. -/
theorem embeds_of_few_three_cycles_arc_split {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2)
    (hsplit : ∀ x y : V, G.Adj x y → #{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2 →
      NumericArcSplitAt D G n x y) :
    Embeds D G := by
  obtain ⟨x, y, hxy, hc⟩ := exists_arc_few_three_cycles hG hn hV
  exact embeds_of_numericArcSplitAt ih hW hD hG hV hxy (hsplit x y hxy hc)

/- ## Vertex split and the strong Landau score window -/

/-- **Split lemma.** Send a tree vertex `t` to a tournament vertex `v`: the out-chunks of the
branches at `t` (`ρ > 0`) are packed into the out-neighbours of `v`, the in-chunks (`ρ < 0`) into
its in-neighbours. -/
theorem embeds_of_split {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (t : W) (v : V) (ρ : W → ℤ) (h0 : ∀ w, ρ w = 0 ↔ w = t)
    (hadj : ∀ a b, D.Adj a b →
      (a = t → 0 < ρ b) ∧ (b = t → ρ a < 0) ∧ (a ≠ t → b ≠ t → ρ a = ρ b))
    (hcap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ #{z | G.Adj v z} + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ #{z | G.Adj v z}) ∧
      (i < 0 → #{z | i < ρ z ∧ ρ z < 0} + 2 * #{z | ρ z = i} ≤ #{z | G.Adj z v} + 2 ∧
        #{z | i ≤ ρ z ∧ ρ z < 0} ≤ #{z | G.Adj z v})) :
    Embeds D G := by
  classical
  have hρt : ρ t = 0 := (h0 t).mpr rfl
  have hne : ∀ z, z ≠ t → ρ z ≠ 0 := fun z hz h => hz ((h0 z).mp h)
  obtain ⟨g, gp, gn, ginj, gadj⟩ := exists_side_map ih hW hD hG t v univ ρ hρt
    (fun a b hab ha hb =>
      (hadj a b hab).2.2 (fun h => ha ((h0 a).mpr h)) (fun h => hb ((h0 b).mpr h)))
    hcap
  have gv : ∀ z, z ≠ t → g z ≠ v := by
    intro z hz h
    rcases lt_or_gt_of_ne (hne z hz) with h' | h'
    · have h1 := (gn z h').2
      rw [h] at h1
      exact hG.1 v h1
    · have h1 := (gp z h').2
      rw [h] at h1
      exact hG.1 v h1
  obtain ⟨f, hf⟩ : ∃ f : W → V, ∀ z, f z = if z = t then v else g z := ⟨_, fun _ => rfl⟩
  have hft : f t = v := by rw [hf, if_pos rfl]
  have hfn : ∀ z, z ≠ t → f z = g z := fun z hz => by rw [hf, if_neg hz]
  refine ⟨⟨f, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hadj a b hab
    by_cases ha : a = t
    · have hb0 := h1 ha
      have hb : b ≠ t := fun h => by rw [h, hρt] at hb0; omega
      rw [ha, hft, hfn b hb]
      exact (gp b hb0).2
    · by_cases hb : b = t
      · rw [hb, hft, hfn a ha]
        exact (gn a (h2 hb)).2
      · rw [hfn a ha, hfn b hb]
        exact gadj a b (hne a ha) (hne b hb) hab
  · change f a = f b at hab
    by_cases ha : a = t <;> by_cases hb : b = t
    · exact ha.trans hb.symm
    · rw [ha, hft, hfn b hb] at hab
      exact absurd hab.symm (gv b hb)
    · rw [hb, hft, hfn a ha] at hab
      exact absurd hab (gv a ha)
    · rw [hfn a ha, hfn b hb] at hab
      exact ginj a b (hne a ha) (hne b hb) hab

/-- The split lemma at a vertex `v` whose out-degree lies in `[lo, hi]`: the out-chunks are
checked against `lo` only, the in-chunks against `2n - 3 - hi` only. -/
theorem embeds_of_score_in_window {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2)
    (t : W) (v : V) (lo hi : ℕ) (hvlo : lo ≤ #{z | G.Adj v z}) (hvhi : #{z | G.Adj v z} ≤ hi)
    (ρ : W → ℤ) (h0 : ∀ w, ρ w = 0 ↔ w = t)
    (hadj : ∀ a b, D.Adj a b →
      (a = t → 0 < ρ b) ∧ (b = t → ρ a < 0) ∧ (a ≠ t → b ≠ t → ρ a = ρ b))
    (hcap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ lo + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ lo) ∧
      (i < 0 → #{z | i < ρ z ∧ ρ z < 0} + 2 * #{z | ρ z = i} ≤ (2 * n - 3 - hi) + 2 ∧
        #{z | i ≤ ρ z ∧ ρ z < 0} ≤ 2 * n - 3 - hi)) :
    Embeds D G := by
  have e := out_add_in hG v
  rw [hV] at e
  refine embeds_of_split ih hW hD hG t v ρ h0 hadj (fun i => ⟨fun hi' => ?_, fun hi' => ?_⟩)
  · obtain ⟨a, b⟩ := (hcap i).1 hi'
    exact ⟨by omega, by omega⟩
  · obtain ⟨a, b⟩ := (hcap i).2 hi'
    exact ⟨by omega, by omega⟩

/-- **Vertex split with the strong Landau score window.** Let `G` be a strongly connected
tournament on `2n - 2` vertices and `[lo, hi]` a window with `lo ≤ n - 1`, `n - 2 ≤ hi` and
`n - 3 ≤ hi - lo`. Some out-degree lies in the window, so if the chunks at a tree vertex `t` fit
in out-degree `lo` and in-degree `2n - 3 - hi`, then `D` embeds in `G`. -/
theorem embeds_of_strong_score_window_split {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2)
    (hstrong : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ u ∈ S, ∃ v ∉ S, G.Adj u v)
    (t : W) (lo hi : ℕ) (hlo : lo ≤ n - 1) (hhi : n - 2 ≤ hi) (hgap : lo + n ≤ hi + 3)
    (ρ : W → ℤ) (h0 : ∀ w, ρ w = 0 ↔ w = t)
    (hadj : ∀ a b, D.Adj a b →
      (a = t → 0 < ρ b) ∧ (b = t → ρ a < 0) ∧ (a ≠ t → b ≠ t → ρ a = ρ b))
    (hcap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ z ∧ ρ z < i} + 2 * #{z | ρ z = i} ≤ lo + 2 ∧
        #{z | 0 < ρ z ∧ ρ z ≤ i} ≤ lo) ∧
      (i < 0 → #{z | i < ρ z ∧ ρ z < 0} + 2 * #{z | ρ z = i} ≤ (2 * n - 3 - hi) + 2 ∧
        #{z | i ≤ ρ z ∧ ρ z < 0} ≤ 2 * n - 3 - hi)) :
    Embeds D G := by
  classical
  -- no tournament on two vertices is strongly connected
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hV2 : Fintype.card V = 2 := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have huniv : ({a, b} : Finset V) = univ :=
      Finset.eq_univ_of_card _ (by rw [card_pair hab, hV2])
    have hmem : ∀ c : V, c = a ∨ c = b := fun c => by
      have h : c ∈ ({a, b} : Finset V) := by rw [huniv]; exact mem_univ c
      simpa using h
    have hsing : ∀ c : V, ({c} : Finset V) ≠ univ := fun c h => by
      have h' := congrArg Finset.card h
      rw [card_singleton, card_univ, hV2] at h'
      omega
    obtain ⟨u1, hu1, v1, hv1, h1⟩ := hstrong {a} (singleton_nonempty a) (hsing a)
    obtain ⟨u2, hu2, v2, hv2, h2⟩ := hstrong {b} (singleton_nonempty b) (hsing b)
    rw [mem_singleton] at hu1 hu2 hv1 hv2
    rw [hu1, (hmem v1).resolve_left hv1] at h1
    rw [hu2, (hmem v2).resolve_right hv2] at h2
    exact adj_asymm hG h1 h2
  obtain ⟨v, hv1, hv2⟩ := landau_score_window hG hn3 hV hstrong lo hi (by omega) hlo hhi hgap
  exact embeds_of_score_in_window ih hW hD hG hV t v lo hi hv1 hv2 ρ h0 hadj hcap

end SumnerUnifiedSplit
