import HallDeficitBandComplete
import BankHallBiclique

/-! Coloring signed host neighborhoods gives an all-orders sufficient condition for Sumner's bound. -/

namespace SumnerSignedRow

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open SumnerBankHall SumnerHallMaster

def row {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) (s : Bool) : Finset V := univ.filter (directed G s v)

private lemma self_not_mem_row {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (v : V) (s : Bool) : v ∉ row G v s := by
  cases s <;> simp [row, directed, hG.1]

private theorem match_leaves {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (used : Finset V) (p : L → V) (sign : L → Bool) (hp : ∀ l, p l ∈ used)
    {n m k r J c : ℕ} (hm : used.card = m) (hk : Fintype.card L = k) (hn : m+k = n)
    (hlarge : n ≤ Fintype.card V)
    (hsemi : ∀ v s, m-1+r ≤ (row G v s).card)
    (hload : ∀ v s, (row G v s).card < n-1 → (univ.filter (fun l => p l = v ∧ sign l = s)).card ≤ J)
    (color : V → Bool → Fin c)
    (hcolor : ∀ x y s t, x ≠ y → color x s = color y t →
        n ≤ (row G x s ∪ row G y t).card)
    (hbudget : J*c ≤ r) :
    ∃ f : L → V, Function.Injective f ∧
      ∀ l, f l ∈ row G (p l) (sign l) ∧ f l ∉ used := by
  classical
  let C (l : L) := row G (p l) (sign l) \ used
  have hfree (l : L) : r ≤ (C l).card := by
    let R := row G (p l) (sign l)
    have absent : p l ∉ R := self_not_mem_row G hG _ _
    have sub : R ∩ used ⊆ used.erase (p l) := by
      intro x hx
      have hz := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun e => absent (e ▸ hz.1),hz.2⟩
    have bound := card_le_card sub
    rw [card_erase_of_mem (hp l), hm] at bound
    have part := card_sdiff_add_card_inter R used
    have deg : m-1+r ≤ R.card := hsemi _ _
    change r ≤ (R \ used).card
    omega
  have hh : ∀ S : Finset L, S.card ≤ (S.biUnion C).card := by
    intro S
    by_contra! bad
    obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < S.card)
    have hlo := (hfree l).trans_lt ((card_le_card (subset_biUnion_of_mem C hl)).trans_lt bad)
    let U := used ∪ S.biUnion C
    have hU : U.card < n := by
      have hb := card_union_le used (S.biUnion C)
      have hs := card_le_univ S
      change (used ∪ S.biUnion C).card < n
      omega
    have covered (a : L) (ha : a ∈ S) : row G (p a) (sign a) ⊆ U := by
      intro x hx
      by_cases hu : x ∈ used
      · exact mem_union_left _ hu
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hx,hu⟩⟩)
    let col (a : L) := color (p a) (sign a)
    have same (a b : L) (ha : a ∈ S) (hb : b ∈ S) (he : col a = col b) :
        p a = p b ∧ sign a = sign b := by
      have eqp : p a = p b := by
        by_contra ne
        have z := (hcolor _ _ _ _ ne he).trans (card_le_card (union_subset (covered a ha) (covered b hb)))
        omega
      refine ⟨eqp, ?_⟩
      by_contra neq
      have rows : row G (p a) true ⊆ U ∧ row G (p a) false ⊆ U := by
        have ra := covered a ha
        have rb := covered b hb
        rw [← eqp] at rb
        have options : sign a = true ∧ sign b = false ∨ sign a = false ∧ sign b = true := by
          revert neq
          cases sign a <;> cases sign b <;> decide
        rcases options with ⟨sa,sb⟩ | ⟨sa,sb⟩
        · rw [sa] at ra
          rw [sb] at rb
          exact ⟨ra,rb⟩
        · rw [sa] at ra
          rw [sb] at rb
          exact ⟨rb,ra⟩
      have all : univ ⊆ U := by
        intro v _
        by_cases e : v = p a
        · exact mem_union_left _ (e ▸ hp a)
        by_cases h : G.Adj (p a) v
        · exact rows.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
        · exact rows.2 (mem_filter.mpr ⟨mem_univ _, (hG.2 _ _ e).mpr h⟩)
      have card := card_le_card all
      rw [card_univ] at card
      omega
    have counts : S.card ≤ J*(S.image col).card := by
      apply card_le_mul_card_image
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      have sub : insert (p a) (row G (p a) (sign a)) ⊆ U :=
        insert_subset (mem_union_left _ (hp a)) (covered a ha)
      have hweak := card_le_card sub
      rw [card_insert_of_notMem (self_not_mem_row G hG _ _)] at hweak
      apply le_trans _ (hload (p a) (sign a) (by omega))
      apply card_le_card
      intro b hb
      have hh := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_univ _,same b a hh.1 ha hh.2⟩
    have colors : (S.image col).card ≤ c := by simpa using card_le_univ (S.image col)
    have := counts.trans (Nat.mul_le_mul_left J colors)
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective C).mp hh
  exact ⟨f,hf,fun l => mem_sdiff.mp (hmem l)⟩

/-- Pin one signed group at a vertex of large degree in its direction. Only the other
signed groups contribute to the multiplicity bound. -/
theorem embeds_of_signed_row_coloring_pinned {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n m r J c : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hcore : Fintype.card {w : W // T.degree w ≠ 1} = m) (hm : 2 ≤ m)
    (hsemi : ∀ v s, m-1+r ≤ (row G v s).card)
    (anchor : {w : W // T.degree w ≠ 1}) (heavySign : Bool)
    (hJ : ∀ (s : Bool) (w : W), w ≠ anchor.val ∨ s ≠ heavySign →
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (color : V → Bool → Fin c)
    (hcolor : ∀ x y s t, x ≠ y → color x s = color y t →
        n ≤ (row G x s ∪ row G y t).card)
    (hbudget : J*c ≤ r) : Embeds D G := by
  classical
  let L := {v : W // T.degree v = 1}
  let C := {v : W // T.degree v ≠ 1}
  let k := Fintype.card L
  have hCc : Fintype.card C = m := hcore
  have hkn : m+k = n := by
    have h := Fintype.card_subtype_compl (fun w : W => T.degree w = 1)
    have small := Fintype.card_subtype_le (fun w : W => T.degree w = 1)
    change Fintype.card C = Fintype.card W - k at h
    change k ≤ Fintype.card W at small
    omega
  have hCne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hstrong⟩ : ∃ v₀ : V, n-1 ≤ (row G v₀ heavySign).card := by
    cases heavySign
    · exact exists_inDeg_ge_n_sub_one (by omega) G hV hG
    · exact exists_outDeg_ge_n_sub_one (by omega) G hV hG
  let DC : Digraph C := ⟨fun x y => D.Adj x.val y.val⟩
  have hDC : IsOrientedTree DC :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), core_isTree T hT hCne,
      fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  obtain ⟨f, hf, hpin⟩ := embeds_rooted_of_minDeg_ge m (by omega) DC hCc hDC anchor
    G hG.1 (m-1+r) (by omega) (fun v => ⟨hsemi v true, hsemi v false⟩) v₀
  let fc (u : C) : V := f u
  have hfc : Function.Injective fc := hf
  let used := univ.image fc
  have hused : used.card = m := by simp [used, card_image_of_injective _ hfc, hCc]
  choose p hp using leaf_parent_exists T hT hCne
  let sign (l : L) : Bool := decide (D.Adj (p l).val l.val)
  have signTree (l : L) : directed D (sign l) (p l).val l.val := by
    by_cases h : D.Adj (p l).val l.val
    · simp [directed, sign, h]
    · have hl := (hO.2 _ _ (hp l)).mpr h
      simp [directed, sign, h, hl]
  have hload (v : V) (s : Bool) (hweak : (row G v s).card < n-1) :
      (univ.filter (fun l : L => fc (p l) = v ∧ sign l = s)).card ≤ J := by
    by_cases hv : v ∈ used
    · obtain ⟨w, _, rfl⟩ := mem_image.mp hv
      have other : w.val ≠ anchor.val ∨ s ≠ heavySign := by
        by_contra! he
        have hw : w = anchor := Subtype.ext he.1
        have ep : fc w = v₀ := hw ▸ hpin
        rw [ep, he.2] at hweak
        omega
      apply le_trans _ (hJ s w.val other)
      apply card_le_card
      intro l h
      obtain ⟨he,hs⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _, hs ▸ hfc he ▸ signTree l⟩
    · have hem : (univ.filter (fun l : L => fc (p l) = v ∧ sign l = s)) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro l _ h
        exact hv (h.1 ▸ mem_image_of_mem fc (mem_univ _))
      simp [hem]
  obtain ⟨gL,hgL_inj,hgL⟩ := match_leaves G hG used (fun l => fc (p l)) sign
    (fun _ => mem_image_of_mem fc (mem_univ _)) hused rfl hkn (by omega)
    hsemi hload color hcolor hbudget
  have hgL_F (l : L) : gL l ∉ used := (hgL l).2
  have hgL_in (l : L) (h : D.Adj l.val (p l).val) : G.Adj (gL l) (fc (p l)) := by
    have hn := (hO.2 _ _ (hp l)).mp h
    have z := (mem_filter.mp (hgL l).1).2
    simpa [directed, sign, hn] using z
  have hgL_out (l : L) (h : D.Adj (p l).val l.val) : G.Adj (fc (p l)) (gL l) := by
    have z := (mem_filter.mp (hgL l).1).2
    simpa [directed, sign, h] using z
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
    · simpa [g, hx, hy, fc, DC] using f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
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

/-- If conflicting signed neighborhoods receive different colors, sufficiently many free
neighbors per leaf parent suffice to attach every leaf to an embedded nonleaf core. -/
theorem embeds_of_signed_row_coloring {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (D : Digraph W) [DecidableRel D.Adj] (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n m r J c : ℕ}
    (hW : Fintype.card W = n) (hV : Fintype.card V = 2*n-2)
    (hcore : Fintype.card {w : W // T.degree w ≠ 1} = m) (hm : 2 ≤ m)
    (hsemi : ∀ v s, m-1+r ≤ (row G v s).card)
    (hJ : ∀ (s : Bool) (w : W),
      (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.val)).card ≤ J)
    (color : V → Bool → Fin c)
    (hcolor : ∀ x y s t, x ≠ y → color x s = color y t →
        n ≤ (row G x s ∪ row G y t).card)
    (hbudget : J*c ≤ r) : Embeds D G := by
  classical
  obtain ⟨anchor⟩ : Nonempty {w : W // T.degree w ≠ 1} := Fintype.card_pos_iff.mp (by omega)
  exact embeds_of_signed_row_coloring_pinned T hT D hO G hG hW hV hcore hm hsemi anchor true
    (fun s w _ => hJ s w) color hcolor hbudget

end SumnerSignedRow
