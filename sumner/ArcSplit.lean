import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib

/-!
# The arc-split lemma for Sumner's universal tournament conjecture

Self-contained: only the statement file of the conjecture and Mathlib are imported.

Setting: `D` is an oriented tree on `n` vertices, `G` a tournament, and `ih` is the strong
induction hypothesis (every oriented tree on `2 ≤ m < n` vertices embeds in every tournament on
`2m - 2` vertices).

* `embeds_chunks`: chunks of whole branches are packed one after another into a vertex set `S`.
* `exists_side_map`: one endpoint of the split. The branches at a tree vertex `t` (labelled by
  `ρ : W → ℤ`, positive for out-chunks, negative for in-chunks, zero for everything not placed)
  are packed inside a reservoir `U`, into the out- and in-neighbours of a tournament vertex `v`.
* `embeds_of_arc_split`: a tree arc `u → w` is sent to a tournament arc `x → y`; the `u`-side of
  the tree is packed around `x` inside `U_x`, the `w`-side around `y` inside `U_y`, for ANY two
  disjoint reservoirs `U_x`, `U_y` avoiding `x` and `y`.
* `embeds_of_canonical_arc_split`: the same, with the four capacities written through the four
  classes of vertices `z ∉ {x, y}`:
  `A_in` (`z → x`, `z → y`), `A_out` (`x → z`, `y → z`), `M` (`x → z → y`), `B` (`y → z → x`).
-/

namespace SumnerArcSplit

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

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

/- ## The four classes of vertices around a tournament arc -/

/-- Every vertex `z ∉ {x, y}` of a tournament lies in one of the four classes
`A_in` (`z → x`, `z → y`), `A_out` (`x → z`, `y → z`), `M` (`x → z → y`), `B` (`y → z → x`). -/
lemma arc_classes_cover {V : Type*} {G : Digraph V} (hG : G.IsTournament) (x y z : V)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    (G.Adj z x ∧ G.Adj z y) ∨ (G.Adj x z ∧ G.Adj y z) ∨
      (G.Adj x z ∧ G.Adj z y) ∨ (G.Adj y z ∧ G.Adj z x) := by
  have hx := hG.2 z x hzx
  have hy := hG.2 z y hzy
  by_cases h1 : G.Adj z x <;> by_cases h2 : G.Adj z y
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr ⟨not_not.mp (fun h => h2 (hy.mpr h)), h1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨not_not.mp (fun h => h1 (hx.mpr h)), h2⟩))
  · exact Or.inr (Or.inl ⟨not_not.mp (fun h => h1 (hx.mpr h)),
      not_not.mp (fun h => h2 (hy.mpr h))⟩)

/-- The four classes are pairwise disjoint: a vertex lies in at most one of them. -/
lemma arc_classes_disjoint {V : Type*} {G : Digraph V} (hG : G.IsTournament) (x y z : V) :
    ¬ ((G.Adj z x ∧ G.Adj z y) ∧ (G.Adj x z ∧ G.Adj y z)) ∧
    ¬ ((G.Adj z x ∧ G.Adj z y) ∧ (G.Adj x z ∧ G.Adj z y)) ∧
    ¬ ((G.Adj z x ∧ G.Adj z y) ∧ (G.Adj y z ∧ G.Adj z x)) ∧
    ¬ ((G.Adj x z ∧ G.Adj y z) ∧ (G.Adj x z ∧ G.Adj z y)) ∧
    ¬ ((G.Adj x z ∧ G.Adj y z) ∧ (G.Adj y z ∧ G.Adj z x)) ∧
    ¬ ((G.Adj x z ∧ G.Adj z y) ∧ (G.Adj y z ∧ G.Adj z x)) := by
  have hanti : ∀ a b, G.Adj a b → ¬ G.Adj b a := fun a b h h' =>
    ((hG.2 a b (fun e => hG.1 a (e ▸ h))).mp h) h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; exact hanti _ _ h1 h2
  · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; exact hanti _ _ h1 h2
  · rintro ⟨⟨-, h1⟩, ⟨h2, -⟩⟩; exact hanti _ _ h1 h2
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩; exact hanti _ _ h1 h2
  · rintro ⟨⟨h1, -⟩, ⟨-, h2⟩⟩; exact hanti _ _ h1 h2
  · rintro ⟨⟨h1, -⟩, ⟨-, h2⟩⟩; exact hanti _ _ h1 h2

/-- A set `Q` avoiding `y` splits, under any predicate, by the direction of the arc to `y`. -/
lemma card_filter_split {V : Type*} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (Q : Finset V) {y : V} (hy : y ∉ Q) (R : V → Prop) [DecidablePred R] :
    #{z ∈ Q | R z} = #{z ∈ Q | R z ∧ G.Adj y z} + #{z ∈ Q | R z ∧ G.Adj z y} := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext z
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hz, hR⟩
      have hne : y ≠ z := fun h => hy (h ▸ hz)
      by_cases h : G.Adj y z
      · exact Or.inl ⟨hz, hR, h⟩
      · exact Or.inr ⟨hz, hR, not_not.mp (fun h' => h ((hG.2 y z hne).mpr h'))⟩
    · rintro (⟨hz, hR, -⟩ | ⟨hz, hR, -⟩) <;> exact ⟨hz, hR⟩
  · rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [mem_filter] at h1 h2
    have hne : y ≠ z := fun h => hy (h ▸ h1.1)
    exact ((hG.2 y z hne).mp h1.2.2) h2.2.2

/-- **Arc-split lemma, canonical four-class form.** Same as `embeds_of_arc_split`, for ANY two
disjoint reservoirs `U_x`, `U_y` avoiding `x` and `y`, with the capacities written through the
four classes `A_in`, `A_out`, `M`, `B` of the arc `x → y`:

* out-capacity at `x`: `|U_x ∩ A_out| + |U_x ∩ M|`, in-capacity at `x`: `|U_x ∩ B| + |U_x ∩ A_in|`;
* out-capacity at `y`: `|U_y ∩ A_out| + |U_y ∩ B|`, in-capacity at `y`: `|U_y ∩ M| + |U_y ∩ A_in|`.

So every class is useful on both sides: a vertex of `M` given to `x` is an out-neighbour of `x`,
given to `y` it is an in-neighbour of `y`; a vertex of `B` given to `x` is an in-neighbour of `x`,
given to `y` it is an out-neighbour of `y`. -/
theorem embeds_of_canonical_arc_split {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament)
    (u w : W) (huw : D.Adj u w) (S_u : Finset W) (huS : u ∈ S_u) (hwS : w ∉ S_u)
    (hcut : ∀ a ∈ S_u, ∀ b ∉ S_u, (D.Adj a b → a = u ∧ b = w) ∧ ¬ D.Adj b a)
    (x y : V) (hxy : G.Adj x y) (U_x U_y : Finset V)
    (hxUx : x ∉ U_x) (hyUy : y ∉ U_y) (hxUy : x ∉ U_y) (hyUx : y ∉ U_x)
    (hdisj : Disjoint U_x U_y)
    (ρ_u : W → ℤ) (hu0 : ∀ z, ρ_u z ≠ 0 ↔ z ∈ S_u ∧ z ≠ u)
    (hu_adj : ∀ a b, D.Adj a b → a ∈ S_u → b ∈ S_u →
      (a = u → 0 < ρ_u b) ∧ (b = u → ρ_u a < 0) ∧ (a ≠ u → b ≠ u → ρ_u a = ρ_u b))
    (hu_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_u z ∧ ρ_u z < i} + 2 * #{z | ρ_u z = i} ≤
          #{z ∈ U_x | G.Adj x z ∧ G.Adj y z} + #{z ∈ U_x | G.Adj x z ∧ G.Adj z y} + 2 ∧
        #{z | 0 < ρ_u z ∧ ρ_u z ≤ i} ≤
          #{z ∈ U_x | G.Adj x z ∧ G.Adj y z} + #{z ∈ U_x | G.Adj x z ∧ G.Adj z y}) ∧
      (i < 0 → #{z | i < ρ_u z ∧ ρ_u z < 0} + 2 * #{z | ρ_u z = i} ≤
          #{z ∈ U_x | G.Adj z x ∧ G.Adj y z} + #{z ∈ U_x | G.Adj z x ∧ G.Adj z y} + 2 ∧
        #{z | i ≤ ρ_u z ∧ ρ_u z < 0} ≤
          #{z ∈ U_x | G.Adj z x ∧ G.Adj y z} + #{z ∈ U_x | G.Adj z x ∧ G.Adj z y}))
    (ρ_w : W → ℤ) (hw0 : ∀ z, ρ_w z ≠ 0 ↔ z ∉ S_u ∧ z ≠ w)
    (hw_adj : ∀ a b, D.Adj a b → a ∉ S_u → b ∉ S_u →
      (a = w → 0 < ρ_w b) ∧ (b = w → ρ_w a < 0) ∧ (a ≠ w → b ≠ w → ρ_w a = ρ_w b))
    (hw_cap : ∀ i : ℤ,
      (0 < i → #{z | 0 < ρ_w z ∧ ρ_w z < i} + 2 * #{z | ρ_w z = i} ≤
          #{z ∈ U_y | G.Adj y z ∧ G.Adj x z} + #{z ∈ U_y | G.Adj y z ∧ G.Adj z x} + 2 ∧
        #{z | 0 < ρ_w z ∧ ρ_w z ≤ i} ≤
          #{z ∈ U_y | G.Adj y z ∧ G.Adj x z} + #{z ∈ U_y | G.Adj y z ∧ G.Adj z x}) ∧
      (i < 0 → #{z | i < ρ_w z ∧ ρ_w z < 0} + 2 * #{z | ρ_w z = i} ≤
          #{z ∈ U_y | G.Adj z y ∧ G.Adj x z} + #{z ∈ U_y | G.Adj z y ∧ G.Adj z x} + 2 ∧
        #{z | i ≤ ρ_w z ∧ ρ_w z < 0} ≤
          #{z ∈ U_y | G.Adj z y ∧ G.Adj x z} + #{z ∈ U_y | G.Adj z y ∧ G.Adj z x})) :
    Embeds D G := by
  classical
  have e1 : #{z ∈ U_x | G.Adj x z} =
      #{z ∈ U_x | G.Adj x z ∧ G.Adj y z} + #{z ∈ U_x | G.Adj x z ∧ G.Adj z y} :=
    card_filter_split hG U_x hyUx (fun z => G.Adj x z)
  have e2 : #{z ∈ U_x | G.Adj z x} =
      #{z ∈ U_x | G.Adj z x ∧ G.Adj y z} + #{z ∈ U_x | G.Adj z x ∧ G.Adj z y} :=
    card_filter_split hG U_x hyUx (fun z => G.Adj z x)
  have e3 : #{z ∈ U_y | G.Adj y z} =
      #{z ∈ U_y | G.Adj y z ∧ G.Adj x z} + #{z ∈ U_y | G.Adj y z ∧ G.Adj z x} :=
    card_filter_split hG U_y hxUy (fun z => G.Adj y z)
  have e4 : #{z ∈ U_y | G.Adj z y} =
      #{z ∈ U_y | G.Adj z y ∧ G.Adj x z} + #{z ∈ U_y | G.Adj z y ∧ G.Adj z x} :=
    card_filter_split hG U_y hxUy (fun z => G.Adj z y)
  refine embeds_of_arc_split ih hW hD hG u w huw S_u huS hwS hcut x y hxy U_x U_y
    hxUx hyUy hxUy hyUx hdisj ρ_u hu0 hu_adj ?_ ρ_w hw0 hw_adj ?_
  · intro i; rw [e1, e2]; exact hu_cap i
  · intro i; rw [e3, e4]; exact hw_cap i

end SumnerArcSplit
