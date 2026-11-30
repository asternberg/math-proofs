import DeterministicLeafBank
import BankHallBiclique
import HallDeficitBandComplete

/-! A smallest counterexample with enough leaves has a homogeneous pair in its host. -/

namespace SumnerTreeBank

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open SumnerHallMaster SumnerBankHall SumnerDeterministicBank

/-- Sumner's smaller-order hypothesis, restricted to the one core order that is used. -/
def UniversalAt (m : ℕ) := ∀ {X : Type} [Fintype X] [DecidableEq X]
    (D : Digraph X) [DecidableRel D.Adj], Fintype.card X = m → IsOrientedTree D →
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (G : Digraph Y) [DecidableRel G.Adj],
      Fintype.card Y = 2*m-2 → G.IsTournament → Embeds D G

def CoreFits {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (D : Digraph W) (G : Digraph V) (R : Finset V) :=
  Embeds (⟨fun x y : {v : W // T.degree v ≠ 1} => D.Adj x.val y.val⟩ : Digraph _)
    (⟨fun x y : ↥(univ \ R) => G.Adj x.val y.val⟩ : Digraph _)

theorem embeds_or_biclique_from_core_embedding {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k r J : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (R : Finset V)
    (hR : ∀ v ∉ R, r ≤ (R.filter (G.Adj v)).card ∧ r ≤ (R.filter (fun u => G.Adj u v)).card)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (hfit : CoreFits T D G R) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A R ∧ Disjoint A B ∧ r < 2*(J*A.card) ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  classical
  let L := {v : W // T.degree v = 1}
  let C := {v : W // T.degree v ≠ 1}
  have hLc : Fintype.card L = k := (Fintype.card_of_subtype (univ.filter (fun w => T.degree w = 1)) (by simp)).trans hk
  have hCc : Fintype.card C = n-k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun v => T.degree v = 1)
    rw [hk, card_univ, hW] at this
    have e : Fintype.card C = (univ.filter (fun v => T.degree v ≠ 1)).card :=
      Fintype.card_of_subtype _ (by simp)
    rw [e]
    change k + (univ.filter (fun v => T.degree v ≠ 1)).card = n at this
    omega
  have hCne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let H := univ \ R
  let DH : Digraph H := ⟨fun x y => G.Adj x.val y.val⟩
  let DC : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
  obtain ⟨f, hfi⟩ : Embeds DC DH := hfit
  let fc (u : C) : V := (f u).val
  have hfc : Function.Injective fc := fun _ _ h => hfi (Subtype.ext h)
  let used := univ.image fc
  let F := univ \ used
  have hFu : used.card = n-k := by simp [used, card_image_of_injective _ hfc, hCc]
  have hFc : F.card = n+k-2 := by
    rw [show F = univ \ used from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hV, hFu]
    omega
  have avoids (u : C) : fc u ∉ R := (mem_sdiff.mp (f u).property).2
  have hRF : R ⊆ F := by
    intro x hx
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    rintro h
    obtain ⟨u, _, rfl⟩ := mem_image.mp h
    exact avoids _ hx
  choose p hp using leaf_parent_exists T hT hCne
  let sign (l : L) : Bool := decide (D.Adj (p l).val l.val)
  have signTree (l : L) : directed D (sign l) (p l).val l.val := by
    by_cases h : D.Adj (p l).val l.val
    · simp [directed, sign, h]
    · have hl := (hO.2 _ _ (hp l)).mpr h
      simp [directed, sign, h, hl]
  have hload (s : Bool) (v : V) :
      (univ.filter (fun l : L => sign l = s ∧ fc (p l) = v)).card ≤ J := by
    by_cases hv : v ∈ used
    · obtain ⟨w, _, rfl⟩ := mem_image.mp hv
      apply le_trans _ (hJ s w.val)
      apply card_le_card
      intro l h
      obtain ⟨hs, he⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _, hs ▸ hfc he ▸ signTree l⟩
    · have hem : (univ.filter (fun l : L => sign l = s ∧ fc (p l) = v)) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro l _ h
        exact hv (h.2 ▸ mem_image_of_mem fc (mem_univ _))
      simp [hem]
  have hit (l : L) : r ≤ (F.filter (directed G (sign l) (fc (p l)))).card := by
    apply le_trans _ (card_le_card (filter_subset_filter _ hRF))
    have h := hR _ (avoids (p l))
    cases sign l
    · exact h.2
    · exact h.1
  have hpf (l : L) : fc (p l) ∉ F := fun h =>
    (mem_sdiff.mp h).2 (mem_image_of_mem fc (mem_univ _))
  rcases matching_or_supported_biclique (L := L) G hG F (fun l => fc (p l)) sign r J hpf hit hload with hmch | hcut
  · left
    obtain ⟨gL, hgL_inj, hgL⟩ := hmch
    have hgL_F (l : L) : gL l ∉ used := (mem_sdiff.mp (hgL l).1).2
    have hgL_in (l : L) (h : D.Adj l.val (p l).val) : G.Adj (gL l) (fc (p l)) := by
      have hn := (hO.2 _ _ (hp l)).mp h
      simpa [directed, sign, hn] using (hgL l).2
    have hgL_out (l : L) (h : D.Adj (p l).val l.val) : G.Adj (fc (p l)) (gL l) := by
      simpa [directed, sign, h] using (hgL l).2
    let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro x y hxy
      by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
      · exact (no_adjacent_leaves T hT hCne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
      · let l : L := ⟨x, hx⟩
        have e : y = (p l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hp l)
        have e' : (⟨y, hy⟩ : C) = p l := Subtype.ext e
        simpa [g, hx, hy, e', l] using hgL_in l (e ▸ hxy)
      · let l : L := ⟨y, hy⟩
        have e : x = (p l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hp l)
        have e' : (⟨x, hx⟩ : C) = p l := Subtype.ext e
        simpa [g, hx, hy, e', l] using hgL_out l (e ▸ hxy)
      · simpa [g, hx, hy, fc, DH, DC] using f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
    · intro x y hEq
      change g x = g y at hEq
      by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
      · simp only [g, hx, hy, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (hgL_inj hEq)
      · simp only [g, hx, hy, ↓reduceDIte] at hEq
        exact (hgL_F ⟨x, hx⟩ (hEq ▸ mem_image_of_mem fc (mem_univ _))).elim
      · simp only [g, hx, hy, ↓reduceDIte] at hEq
        exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ mem_image_of_mem fc (mem_univ _))).elim
      · simp only [g, hx, hy, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (hfc hEq)
  · right
    obtain ⟨A,B,s,hsupp,hd,hra,hb,har⟩ := hcut
    have havoid : Disjoint A R := by
      apply Finset.disjoint_left.mpr
      intro x hx hxR
      obtain ⟨l, _, rfl⟩ := mem_image.mp (hsupp hx)
      exact avoids _ hxR
    change F.card + 1 ≤ B.card + Fintype.card L at hb
    rw [hLc, hFc] at hb
    exact ⟨A,B,s,havoid,hd,hra,by omega,har⟩

theorem embeds_or_biclique_outside_bank {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k r J : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (R : Finset V) (hRc : R.card = 2*k)
    (hR : ∀ v ∉ R, r ≤ (R.filter (G.Adj v)).card ∧ r ≤ (R.filter (fun u => G.Adj u v)).card)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (ih : UniversalAt (n-k)) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A R ∧ Disjoint A B ∧ r < 2*(J*A.card) ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  classical
  apply embeds_or_biclique_from_core_embedding T hT D hO G hG hW hV hk hm R hR hJ
  let C := {v : W // T.degree v ≠ 1}
  have hCc : Fintype.card C = n-k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun v => T.degree v = 1)
    rw [hk, card_univ, hW] at this
    have e : Fintype.card C = (univ.filter (fun v => T.degree v ≠ 1)).card :=
      Fintype.card_of_subtype _ (by simp)
    rw [e]
    change k + (univ.filter (fun v => T.degree v ≠ 1)).card = n at this
    omega
  have hCne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let H := univ \ R
  let DH : Digraph H := ⟨fun x y => G.Adj x.val y.val⟩
  let DC : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
  have hTC := core_isTree T hT hCne
  have hDC : IsOrientedTree DC :=
    ⟨T.induce ({v : W | T.degree v ≠ 1} : Set W), hTC, fun _ _ h => hO.1 _ _ h,
      fun _ _ h => hO.2 _ _ h⟩
  have hDH : DH.IsTournament := ⟨fun u => hG.1 u.val,
    fun x y h => hG.2 x.val y.val (fun he => h (Subtype.ext he))⟩
  have hHc : Fintype.card H = 2*(n-k)-2 := by
    rw [Fintype.card_coe, show H = univ \ R from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, hV, hRc]
    omega
  exact ih DC hCc hDC DH hHc hDH

theorem embeds_or_biclique_avoiding {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k r J : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (X : Finset V) (t : ℕ) (hbudget : X.card + 2*t ≤ 2*k)
    (hbank : 2^r*(3^t*Fintype.card V) < 4^t)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (ih : UniversalAt (n-k)) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A X ∧ Disjoint A B ∧ r < 2*(J*A.card) ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  classical
  obtain ⟨U, hcU, hits⟩ := exists_signed_bank G hG t r (by omega) hbank
  have htotal := card_union_le X U
  obtain ⟨R, hXR, _, hcR⟩ := exists_subsuperset_card_eq (subset_univ (X ∪ U))
    (by omega : (X ∪ U).card ≤ 2*k) (by rw [card_univ, hV]; omega)
  have hUR : U ⊆ R := subset_union_right.trans hXR
  have inc : X ⊆ R := subset_union_left.trans hXR
  have bank (v : V) (hv : v ∉ R) :
      r ≤ (R.filter (G.Adj v)).card ∧ r ≤ (R.filter (fun u => G.Adj u v)).card := by
    have hp := hits v (fun h => hv (hUR h))
    exact ⟨hp.1.trans (card_le_card (filter_subset_filter _ hUR)),
      hp.2.trans (card_le_card (filter_subset_filter _ hUR))⟩
  obtain h | ⟨A,B,s,havoid,hd,hr,hb,har⟩ :=
    embeds_or_biclique_outside_bank T hT D hO G hG hW hV hk hm R hcR bank hJ ih
  · exact Or.inl h
  · exact Or.inr ⟨A,B,s,havoid.mono_right inc,hd,hr,hb,har⟩

theorem embeds_or_biclique {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k r J : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (hbank : 2^r*(3^k*Fintype.card V) < 4^k)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (ih : UniversalAt (n-k)) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A B ∧ r < 2*(J*A.card) ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  obtain h | ⟨A,B,s,_,hd,hr,hb,har⟩ :=
    embeds_or_biclique_avoiding T hT D hO G hG hW hV hk hm ∅ k (by simp) hbank hJ ih
  · exact Or.inl h
  · exact Or.inr ⟨A,B,s,hd,hr,hb,har⟩

/-- In the leaf-rich range, the smaller side times the largest signed leaf multiplicity
exceeds one eighth of the leaf count, rounded down. -/
theorem embeds_or_biclique_leaf_rich {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k J : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hk : (univ.filter (fun v => T.degree v = 1)).card = k) (hm : 2 ≤ n-k)
    (hn : 210 ≤ n) (hrich : n+3 < 3*k)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (ih : UniversalAt (n-k)) :
    Embeds D G ∨ ∃ (A B : Finset V) (s : Bool), Disjoint A B ∧ k/8 < J*A.card ∧
      n-1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y := by
  have hbank := hard_regime_threshold hn hrich
  rw [← hV] at hbank
  obtain h | ⟨A,B,s,hd,hra,hb,har⟩ :=
    embeds_or_biclique T hT D hO G hG hW hV hk hm hbank hJ ih
  · exact Or.inl h
  · exact Or.inr ⟨A,B,s,hd,by omega,hb,har⟩

end SumnerTreeBank
