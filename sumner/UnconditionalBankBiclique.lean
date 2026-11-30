import TreeBankBiclique
import SumnerFewLeaves

/-! A complete directed pair with a half-host side in every counterexample of order at least 320. -/

namespace SumnerUnconditionalBank

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open SumnerHallMaster SumnerTreeBank SumnerBankHall SumnerDeterministicBank

private theorem core_leaves_le {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (D : Digraph W) [DecidableRel D.Adj]
    (hO : D.IsOrientation T) :
    let C := {v : W // T.degree v ≠ 1}
    let DC : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
    (univ.filter (fun x : C => (univ.filter (fun y : C => DC.Adj x y ∨ DC.Adj y x)).card = 1)).card
      ≤ (univ.filter (fun v => T.degree v = 1)).card := by
  classical
  let C := {v : W // T.degree v ≠ 1}
  let DC : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
  let S := univ.filter (fun x : C => (univ.filter (fun y : C => DC.Adj x y ∨ DC.Adj y x)).card = 1)
  let L := univ.filter (fun v : W => T.degree v = 1)
  change S.card ≤ L.card
  have witness (x : S) : ∃ v ∈ L, T.Adj v x.val.val := by
    let N := univ.filter (fun y : C => DC.Adj x.val y ∨ DC.Adj y x.val)
    have hn : N.card = 1 := (mem_filter.mp x.property).2
    by_contra! h
    have eq : T.neighborFinset x.val.val = N.image Subtype.val := by
      ext w
      constructor
      · intro hw
        have adj := (T.mem_neighborFinset _ _).mp hw
        have hc : T.degree w ≠ 1 := fun e => h w (mem_filter.mpr ⟨mem_univ _,e⟩) adj.symm
        refine mem_image.mpr ⟨⟨w,hc⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        by_cases ha : D.Adj x.val.val w
        · exact Or.inl ha
        · exact Or.inr ((hO.2 _ _ adj.symm).mpr ha)
      · intro hw
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
        apply (T.mem_neighborFinset _ _).mpr
        obtain h | h := (mem_filter.mp hv).2
        · exact hO.1 _ _ h
        · exact (hO.1 _ _ h).symm
    have card := congrArg Finset.card eq
    rw [T.card_neighborFinset_eq_degree, card_image_of_injective _ Subtype.val_injective, hn] at card
    exact x.val.property card
  choose w hw ha using witness
  let f (x : S) : L := ⟨w x,hw x⟩
  have inj : Function.Injective f := by
    intro x y e
    have ee : w x = w y := congrArg Subtype.val e
    have h := unique_neighbor T ((mem_filter.mp (hw x)).2) (ha x) (ee ▸ ha y)
    exact Subtype.ext (Subtype.ext h)
  simpa using Fintype.card_le_of_injective f inj

theorem core_fits_outside_half_order_reserve {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (R : Finset V) (slots : 2*R.card ≤ n) : CoreFits T D G R := by
  classical
  let C := {w : W // T.degree w ≠ 1}
  let DC : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
  let H := univ \ R
  let DH : Digraph H := ⟨fun x y => G.Adj x.val y.val⟩
  have hCc : Fintype.card C = n-k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun w => T.degree w = 1)
    rw [hk, card_univ, hW] at this
    have e : Fintype.card C = (univ.filter (fun w => T.degree w ≠ 1)).card :=
      Fintype.card_of_subtype _ (by simp)
    rw [e]
    change k + (univ.filter (fun w => T.degree w ≠ 1)).card = n at this
    omega
  have hCne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hDC : IsOrientedTree DC :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), core_isTree T hT hCne,
      fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hDH : DH.IsTournament := ⟨fun u => hG.1 u.val,
    fun x y h => hG.2 x.val y.val (fun he => h (Subtype.ext he))⟩
  apply ProofWork.DrossHavet.embeds_dross_havet_three_halves hm DC hCc hDC DH hDH
  have hl := core_leaves_le T D hO
  change (univ.filter (fun x : C => (univ.filter (fun y : C => DC.Adj x y ∨ DC.Adj y x)).card = 1)).card ≤ _ at hl
  rw [hk] at hl
  rw [Fintype.card_coe, show H = univ \ R from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hV]
  omega

theorem embeds_or_biclique_avoiding {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k J r t : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (X : Finset V) (hslots : 2*(X.card+2*t) ≤ n)
    (hbank : 2^r*(3^t*Fintype.card V) < 4^t)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A X ∧ Disjoint A B ∧ r < 2*(J*A.card) ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  classical
  obtain ⟨U, hcU, hits⟩ := exists_signed_bank G hG t r (by omega) hbank
  let R := X ∪ U
  have hUR : U ⊆ R := subset_union_right
  have hXR : X ⊆ R := subset_union_left
  have hcap := card_union_le X U
  have hfit := core_fits_outside_half_order_reserve T hT D hO G hG hW hV hk hm R
    (by dsimp only [R]; omega)
  have bank (w : V) (hw : w ∉ R) :
      r ≤ (R.filter (G.Adj w)).card ∧ r ≤ (R.filter (fun y => G.Adj y w)).card := by
    have h := hits w (fun hu => hw (hUR hu))
    exact ⟨h.1.trans (card_le_card (filter_subset_filter _ hUR)),
      h.2.trans (card_le_card (filter_subset_filter _ hUR))⟩
  obtain h | ⟨A,B,s,ha,hd,hr,hb,har⟩ :=
    embeds_or_biclique_from_core_embedding T hT D hO G hG hW hV hk hm R bank hJ hfit
  · exact Or.inl h
  · exact Or.inr ⟨A,B,s,ha.mono_right hXR,hd,hr,hb,har⟩

theorem embeds_or_biclique {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k J : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (hn : 320 ≤ n)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A B ∧ n/32 < J*A.card ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  classical
  let v := n/32
  have hv : 10 ≤ v := by dsimp [v]; omega
  have powbound (z : ℕ) (hz : 10 ≤ z) : 64*z+62 ≤ 2^z := by
    induction z, hz using Nat.le_induction with
    | base => decide
    | succ z hz ih => rw [pow_succ]; omega
  have hnum : Fintype.card V ≤ 2^v := by
    have := powbound v hv
    dsimp only [v] at *
    omega
  have hbank := eight_block_threshold (by omega : 0 < v) (le_refl (8*v)) hnum
  have budget : 2*(8*v) ≤ Fintype.card V := by dsimp only [v]; omega
  obtain ⟨R,hRc,hR⟩ := exists_signed_bank G hG (8*v) (2*v) budget hbank
  have hfit := core_fits_outside_half_order_reserve T hT D hO G hG hW hV hk hm R
    (by dsimp only [v] at hRc; omega)
  obtain h | ⟨A,B,s,_,hd,hr,hb,har⟩ :=
    embeds_or_biclique_from_core_embedding T hT D hO G hG hW hV hk hm R hR hJ hfit
  · exact Or.inl h
  · exact Or.inr ⟨A,B,s,hd,by dsimp only [v] at hr; omega,hb,har⟩

end SumnerUnconditionalBank
