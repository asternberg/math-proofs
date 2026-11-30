import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
import Mathlib

/-! Counts for the two induced forests at a cut of an oriented tree. -/

namespace MatchingCutCounts

open SimpleGraph Digraph Finset
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
  (sum_indeg_eq_card_sub_one adj_or_rev_of_isOrientation)

def digraphOn {U : Type} (D : Digraph U) (S : Set U) : Digraph S :=
  ⟨fun a b => D.Adj a.1 b.1⟩

instance {U : Type} (D : Digraph U) [DecidableRel D.Adj] (S : Set U) :
    DecidableRel (digraphOn D S).Adj :=
  fun a b => inferInstanceAs (Decidable (D.Adj a.1 b.1))

def arcPairs {U : Type} [Fintype U] (D : Digraph U) [DecidableRel D.Adj] : Finset (U × U) :=
  univ.filter (fun q => D.Adj q.1 q.2)

@[simp] lemma mem_arcPairs {U : Type} [Fintype U] {D : Digraph U} [DecidableRel D.Adj]
    {q : U × U} : q ∈ arcPairs D ↔ D.Adj q.1 q.2 := by simp [arcPairs]

lemma arc_card_tree {U : Type} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsTree)
    {D : Digraph U} [DecidableRel D.Adj] (hO : D.IsOrientation T) :
    #(arcPairs D) = Fintype.card U - 1 := by
  classical
  have hf := sum_card_fiberwise_eq_card_filter (arcPairs D) (univ : Finset U) Prod.snd
  have he (b : U) : (arcPairs D).filter (fun q => q.2 = b) =
      (univ.filter (fun a => D.Adj a b)).image (fun a => (a, b)) := by
    ext ⟨u,v⟩
    simp only [mem_filter, mem_arcPairs, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨u, h, rfl, rfl⟩
    · rintro ⟨x, h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  simp only [mem_univ, filter_true] at hf
  rw [← hf]
  convert sum_indeg_eq_card_sub_one hT hO using 1
  apply sum_congr rfl
  intro b _
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

/-- Partition vertices into the supports of their connected components. -/
def componentEquiv {U : Type} (T : SimpleGraph U) : U ≃ Σ i : T.ConnectedComponent, i where
  toFun v := ⟨T.connectedComponentMk v, ⟨v, rfl⟩⟩
  invFun q := q.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, v, hv⟩
    change T.connectedComponentMk v = i at hv
    subst i
    rfl

theorem sum_component_sizes {U : Type} [Fintype U] (T : SimpleGraph U)
    [Fintype T.ConnectedComponent] [∀ i : T.ConnectedComponent, Fintype i] :
    ∑ i : T.ConnectedComponent, Fintype.card i = Fintype.card U := by
  simpa only [Fintype.card_sigma] using (Fintype.card_congr (componentEquiv T)).symm

/-- A forest plus one vertex per component has as many vertices as internal arcs plus
components. Equivalently, its number of arcs is its order minus its component count. -/
theorem arc_card_add_components {U : Type} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    [Fintype T.ConnectedComponent] [∀ i : T.ConnectedComponent, Fintype i]
    {D : Digraph U} [DecidableRel D.Adj] (hO : D.IsOrientation T) :
    #(arcPairs D) + Fintype.card T.ConnectedComponent = Fintype.card U := by
  classical
  let DD (i : T.ConnectedComponent) := digraphOn D i.supp
  let e : ↥(arcPairs D) ≃ Σ i : T.ConnectedComponent, ↥(arcPairs (DD i)) :=
    { toFun := fun q => by
        have h := mem_arcPairs.mp q.2
        let i := T.connectedComponentMk q.1.1
        have hj : q.1.2 ∈ i.supp :=
          ConnectedComponent.sound (hO.1 _ _ h).symm.reachable
        exact ⟨i, ⟨(⟨q.1.1, rfl⟩, ⟨q.1.2, hj⟩), mem_arcPairs.mpr h⟩⟩
      invFun := fun q => by
        have h : (DD q.1).Adj q.2.1.1 q.2.1.2 := mem_arcPairs.mp q.2.2
        exact ⟨(q.2.1.1.1, q.2.1.2.1), mem_arcPairs.mpr h⟩
      left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
      right_inv := by
        rintro ⟨i, ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, h⟩⟩
        change T.connectedComponentMk u = i at hu
        subst hu
        rfl }
  have he := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_sigma] at he
  have hc (i : T.ConnectedComponent) : #(arcPairs (DD i)) + 1 = Fintype.card i := by
    have hOrient : (DD i).IsOrientation i.toSimpleGraph :=
      ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
    have hC := arc_card_tree (hT.isTree_connectedComponent i) hOrient
    have hpos : 0 < Fintype.card i := Fintype.card_pos_iff.mpr i.nonempty_supp.to_subtype
    omega
  rw [he]
  calc
    _ = ∑ i : T.ConnectedComponent, (#(arcPairs (DD i)) + 1) := by
      rw [sum_add_distrib]
      simp
    _ = _ := by simpa only [hc] using sum_component_sizes T

def crossings {U : Type} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (S R : Finset U) : Finset (S × R) :=
  univ.filter (fun q => T.Adj q.1.1 q.2.1)

@[simp] lemma mem_crossings {U : Type} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj] {S R : Finset U} {q : S × R} :
    q ∈ crossings T S R ↔ T.Adj q.1.1 q.2.1 := by simp [crossings]

theorem card_crossings_swap {U : Type} [Fintype U] [DecidableEq U] {T : SimpleGraph U}
    [DecidableRel T.Adj] (S R : Finset U) :
    #(crossings T S R) = #(crossings T R S) := by
  apply card_bij (fun q _ => q.swap)
  · exact fun q h => mem_crossings.mpr (mem_crossings.mp h).symm
  · intro q _ r _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q h
    exact ⟨q.swap, mem_crossings.mpr (mem_crossings.mp h).symm, by simp⟩

/-- The crossing arcs are the total arcs minus the arcs internal to the two sides. -/
theorem arc_card_split {U : Type} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} [DecidableRel T.Adj]
    {D : Digraph U} [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (S : Finset U) (hdir : ∀ u ∈ S, ∀ v ∉ S, ¬ D.Adj v u) :
    #(arcPairs D) = #(arcPairs (digraphOn D (S : Set U))) +
      #(arcPairs (digraphOn D (↑(Sᶜ) : Set U))) + #(crossings T S Sᶜ) := by
  classical
  let DL := digraphOn D (S : Set U)
  let DR := digraphOn D (↑(Sᶜ) : Set U)
  let l (q : S × S) : U × U := (q.1.1, q.2.1)
  let r (q : ↥Sᶜ × ↥Sᶜ) : U × U := (q.1.1, q.2.1)
  let c (q : S × ↥Sᶜ) : U × U := (q.1.1, q.2.1)
  have il : Function.Injective l := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))
  have ir : Function.Injective r := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))
  have ic : Function.Injective c := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Subtype.ext (congrArg Prod.snd h))
  let L := (arcPairs DL).image l
  let R := (arcPairs DR).image r
  let C := (crossings T S Sᶜ).image c
  have LL {q : U × U} (h : q ∈ L) : q.1 ∈ S ∧ q.2 ∈ S ∧ D.Adj q.1 q.2 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have h' : DL.Adj a.1 a.2 := mem_arcPairs.mp ha
    exact ⟨a.1.2, a.2.2, h'⟩
  have RR {q : U × U} (h : q ∈ R) : q.1 ∉ S ∧ q.2 ∉ S ∧ D.Adj q.1 q.2 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have h' : DR.Adj a.1 a.2 := mem_arcPairs.mp ha
    exact ⟨mem_compl.mp a.1.2, mem_compl.mp a.2.2, h'⟩
  have CC {q : U × U} (h : q ∈ C) : q.1 ∈ S ∧ q.2 ∉ S ∧ D.Adj q.1 q.2 := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have ha1 := a.1.2
    have ha2 := mem_compl.mp a.2.2
    exact ⟨ha1, ha2, (hO.2 _ _ (mem_crossings.mp ha)).mpr (hdir _ ha1 _ ha2)⟩
  have hcover : arcPairs D = L ∪ R ∪ C := by
    ext ⟨u,v⟩
    simp only [mem_arcPairs, mem_union]
    refine ⟨fun huv => ?_, fun h => ?_⟩
    · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact Or.inl (Or.inl (mem_image.mpr ⟨(⟨u,hu⟩,⟨v,hv⟩), mem_arcPairs.mpr huv, rfl⟩))
      · exact Or.inr (mem_image.mpr
          ⟨(⟨u,hu⟩,⟨v,mem_compl.mpr hv⟩), mem_crossings.mpr (hO.1 _ _ huv), rfl⟩)
      · exact (hdir v hv u hu huv).elim
      · exact Or.inl (Or.inr (mem_image.mpr
          ⟨(⟨u,mem_compl.mpr hu⟩,⟨v,mem_compl.mpr hv⟩), mem_arcPairs.mpr huv, rfl⟩))
    · rcases h with (h | h) | h
      · exact (LL h).2.2
      · exact (RR h).2.2
      · exact (CC h).2.2
  have hLR : Disjoint L R := disjoint_left.mpr fun _ hl hr => (RR hr).1 (LL hl).1
  have hLC : Disjoint L C := disjoint_left.mpr fun _ hl hc => (CC hc).2.1 (LL hl).2.1
  have hRC : Disjoint R C := disjoint_left.mpr fun _ hr hc => (RR hr).1 (CC hc).1
  rw [hcover, card_union_of_disjoint (disjoint_union_left.mpr ⟨hLC,hRC⟩),
    card_union_of_disjoint hLR]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (card_image_of_injective _ il) (card_image_of_injective _ ir))
    (card_image_of_injective _ ic)

end MatchingCutCounts
