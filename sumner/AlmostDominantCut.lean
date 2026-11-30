import MatchingCutCounts
import MatchingCutPacking

/-! An almost dominant cut whose backward arcs form a matching suffices for Sumner
under the smaller-order induction hypothesis. -/

namespace SumnerAlmostDominant

open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture MatchingCutCounts
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
  (exists_topological_cut embeds_induced_forest_of_ih isTournament_induce)

private abbrev Induction (n : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G

private abbrev on {W : Type} (T : SimpleGraph W) (S : Finset W) : SimpleGraph S :=
  T.induce (S : Set W)

noncomputable local instance {W : Type} [Finite W] (T : SimpleGraph W) :
    Fintype T.ConnectedComponent := Fintype.ofFinite _

noncomputable local instance {W : Type} [Finite W] {T : SimpleGraph W} (i : T.ConnectedComponent) :
    Fintype i := Fintype.ofFinite _

private def induced_to_delete {W : Type} (T : SimpleGraph W) (L : Finset W)
    (x y : W) (h : x ∉ L ∨ y ∉ L) : on T L →g T.deleteEdges {s(x,y)} where
  toFun u := u.1
  map_rel' := by
    intro a b hab
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hab, fun hEq => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
    have hx : x ∈ L := hEq.elim (fun e => e.1 ▸ a.2) (fun e => e.2 ▸ b.2)
    have hy : y ∈ L := hEq.elim (fun e => e.2 ▸ b.2) (fun e => e.1 ▸ a.2)
    exact h.elim (fun hn => hn hx) (fun hn => hn hy)

/-- A tree has at most one crossing edge between any two induced components. -/
private lemma crossing_unique {W : Type} {T : SimpleGraph W} (hT : T.IsAcyclic)
    {L R : Finset W} (hd : Disjoint L R) {q r : L × R}
    (hq : T.Adj q.1.1 q.2.1) (hr : T.Adj r.1.1 r.2.1)
    (hl : (on T L).connectedComponentMk q.1 = (on T L).connectedComponentMk r.1)
    (hh : (on T R).connectedComponentMk q.2 = (on T R).connectedComponentMk r.2) :
    q = r := by
  classical
  by_contra! hne
  let H := T.deleteEdges {s(q.1.1,q.2.1)}
  have hqL : q.2.1 ∉ L := fun h => disjoint_left.mp hd h q.2.2
  have hqR : q.1.1 ∉ R := fun h => disjoint_left.mp hd q.1.2 h
  have hl' : H.Reachable q.1.1 r.1.1 :=
    (ConnectedComponent.exact hl).map (induced_to_delete T L _ _ (Or.inr hqL))
  have hr' : H.Reachable r.2.1 q.2.1 :=
    (ConnectedComponent.exact hh.symm).map (induced_to_delete T R _ _ (Or.inl hqR))
  have hEdge : H.Adj r.1.1 r.2.1 := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hr, fun h => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with h | h
    · exact hne (Prod.ext (Subtype.ext h.1.symm) (Subtype.ext h.2.symm))
    · exact hqL (h.1 ▸ r.1.2)
  have bridge := (isAcyclic_iff_forall_isBridge.mp hT) (T.mem_edgeSet.mpr hq)
  exact isBridge_iff.mp bridge (hl'.trans (hEdge.reachable.trans hr'))

private lemma crossing_exists {W : Type} {T : SimpleGraph W} (hT : T.Connected)
    {L R : Finset W} (hL : L.Nonempty) (hd : Disjoint L R)
    (hcover : ∀ w : W, w ∈ L ∨ w ∈ R) (i : (on T R).ConnectedComponent) :
    ∃ q : L × R, T.Adj q.1.1 q.2.1 ∧ (on T R).connectedComponentMk q.2 = i := by
  classical
  have first {u w : W} (p : T.Walk u w) :
      ∀ hu : u ∈ R, (on T R).connectedComponentMk ⟨u, hu⟩ = i → w ∈ L →
      ∃ q : L × R, T.Adj q.1.1 q.2.1 ∧ (on T R).connectedComponentMk q.2 = i := by
    induction p with
    | nil =>
      intro hu _ hw
      exact (disjoint_left.mp hd hw hu).elim
    | @cons u v w huv _ ih =>
      intro hu hui hw
      by_cases hv : v ∈ R
      · have he : (on T R).Adj ⟨v, hv⟩ ⟨u, hu⟩ := huv.symm
        exact ih hv ((ConnectedComponent.sound he.reachable).trans hui) hw
      · exact ⟨(⟨v,(hcover v).resolve_right hv⟩, ⟨u,hu⟩), huv.symm, hui⟩
  obtain ⟨w, hw⟩ := hL
  obtain ⟨p⟩ := hT i.out.1 w
  exact first p i.out.2 i.out_eq hw

private lemma comp_pos {W : Type} [Fintype W] (T : SimpleGraph W)
    {L : Finset W} (hL : L.Nonempty) : 1 ≤ Fintype.card (on T L).ConnectedComponent := by
  obtain ⟨w, hw⟩ := hL
  exact Fintype.card_pos_iff.mpr ⟨(on T L).connectedComponentMk ⟨w,hw⟩⟩

set_option maxHeartbeats 1000000 in
private theorem pack_side {n : ℕ} (ih : Induction n)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    {D : Digraph W} [DecidableRel D.Adj] (hO : D.IsOrientation T)
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    (L R : Finset W) (hL : L.Nonempty) (hLR : Disjoint L R)
    (hcover : ∀ w : W, w ∈ L ∨ w ∈ R)
    (hLlt : #L < n) (hRlt : #R < n) (hR3 : 3 ≤ #R)
    (A B : Finset V) (hAB : Disjoint A B)
    (hApos : 1 ≤ #A) (hA : 2 * #L - 2 ≤ #A) (g : ℕ) (hB : 2 * #R - 2 + g ≤ #B)
    (horder : Fintype.card (on T L).ConnectedComponent ≤ Fintype.card (on T R).ConnectedComponent)
    (htie : Fintype.card (on T R).ConnectedComponent = Fintype.card (on T L).ConnectedComponent → 1 ≤ g)
    (hcross : #(crossings T L R) = Fintype.card (on T L).ConnectedComponent +
      Fintype.card (on T R).ConnectedComponent - 1)
    (bad : A → B → Prop) [DecidableRel bad]
    (hbad : ∀ a : A, #{b : B | bad a b} ≤ 1)
    (hgood : ∀ (x : L) (y : R) (a : A) (b : B), ¬ bad a b →
      (D.Adj x.1 y.1 → G.Adj a.1 b.1) ∧ (D.Adj y.1 x.1 → G.Adj b.1 a.1)) : Embeds D G := by
  classical
  let TL := on T L
  let TR := on T R
  let I := TR.ConnectedComponent
  let E := crossings T L R
  let E_i (i : I) := E.filter (fun q => TR.connectedComponentMk q.2 = i)
  let s (i : I) := Fintype.card i
  let e (i : I) := #(E_i i)
  have hData : MatchingCutPacking.Data s e (Fintype.card TL.ConnectedComponent) #R g := by
    refine ⟨?_, ?_, ?_, ?_, ?_, comp_pos T hL, horder, hR3, htie⟩
    · intro i
      exact Fintype.card_pos_iff.mpr (ConnectedComponent.nonempty_supp i).to_subtype
    · intro i
      obtain ⟨q, hq, hi⟩ := crossing_exists hT.connected hL hLR hcover i
      exact card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_crossings.mpr hq, hi⟩⟩
    · intro i
      let f : E_i i → TL.ConnectedComponent := fun q => TL.connectedComponentMk q.1.1
      have hf : Function.Injective f := by
        intro q r eq
        apply Subtype.ext
        have hq := mem_filter.mp q.2
        have hr := mem_filter.mp r.2
        exact crossing_unique hT.isAcyclic hLR (mem_crossings.mp hq.1) (mem_crossings.mp hr.1)
          eq (hq.2.trans hr.2.symm)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    · rw [← Fintype.card_coe R]
      exact sum_component_sizes TR
    · have h := sum_card_fiberwise_eq_card_filter E (univ : Finset I)
        (fun q : L × R => TR.connectedComponentMk q.2)
      simp only [mem_univ, filter_true] at h
      exact h.trans hcross
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih ⟨T, hT, hO⟩
    (A := L) (card_pos.mpr hL) hLlt hG hApos hA
  let F (i : I) : Finset B := (E_i i).biUnion (fun q => univ.filter (bad (f q.1)))
  have hF (i : I) : #(F i) ≤ e i := by
    calc
      #(F i) ≤ ∑ q ∈ E_i i, #(univ.filter (bad (f q.1))) := card_biUnion_le
      _ ≤ ∑ _q ∈ E_i i, 1 := sum_le_sum (fun q _ => hbad (f q.1))
      _ = e i := by simp [e]
  let DG (i : I) (x y : i) := D.Adj x.1.1 y.1.1
  let GB := digraphOn G (B : Set V)
  have hGB : GB.IsTournament := isTournament_induce hG B
  have host (i : I) (S : Finset B) (hS : max (s i) (2 * s i - 2) ≤ #S) :
      ∃ f' : i → B, Function.Injective f' ∧ (∀ a, f' a ∈ S) ∧
        ∀ a b, DG i a b → GB.Adj (f' a) (f' b) := by
    by_cases hSingle : s i = 1
    · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < #S)
      have hsub : Subsingleton (↥i) :=
        Fintype.card_le_one_iff_subsingleton.mp hSingle.le
      refine ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _, fun _ => hv, ?_⟩
      intro a b hab
      have he : a = b := Subsingleton.elim _ _
      exact (T.ne_of_adj (hO.1 _ _ hab) (congrArg (fun w : i => w.1.1) he)).elim
    · have hs : 1 ≤ s i := hData.s_pos i
      have hslt : s i < n := by
        have hle : s i ≤ Fintype.card R :=
          Fintype.card_le_of_injective (fun a : i => a.1) Subtype.val_injective
        rw [Fintype.card_coe] at hle
        omega
      obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq (by omega : 2 * s i - 2 ≤ #S)
      let Di : Digraph i := ⟨DG i⟩
      let GU := digraphOn GB (U : Set B)
      have hTi : i.toSimpleGraph.IsTree := (hT.isAcyclic.induce (R : Set W)).isTree_connectedComponent i
      have hOi : Di.IsOrientation i.toSimpleGraph :=
        ⟨fun a b h => hO.1 a.1.1 b.1.1 h, fun a b h => hO.2 a.1.1 b.1.1 h⟩
      obtain ⟨f', hfinj⟩ :=
        ih (s i) (by omega) hslt Di rfl ⟨i.toSimpleGraph, hTi, hOi⟩ GU
          ((Fintype.card_coe U).trans hU) (isTournament_induce hGB U)
      refine ⟨fun a => (f' a).1, fun _ _ h => hfinj (Subtype.ext h), fun a => hUS (f' a).2, ?_⟩
      intro a b hab
      exact f'.map_adj' hab
  obtain ⟨fR, hiR, haR, heR⟩ := MatchingCutPacking.exists_sigma_embedding
    (fun i : I => ↥i) DG GB.Adj hData (fun _ => rfl)
    (by
      change 2 * #R - 2 + g ≤ Fintype.card (↥B)
      rwa [Fintype.card_coe B]) F hF host
  let r (w : R) : B := fR (componentEquiv TR w)
  have hir : Function.Injective r := hiR.comp (componentEquiv TR).injective
  have hr_edge (a b : R) (hab : D.Adj a.1 b.1) : G.Adj (r a).1 (r b).1 := by
    let j := TR.connectedComponentMk a
    have he : TR.Adj b a := (hO.1 _ _ hab).symm
    have hb : b ∈ j.supp := ConnectedComponent.sound he.reachable
    have hTag : componentEquiv TR b = ⟨j,⟨b,hb⟩⟩ := by
      apply (componentEquiv TR).symm.injective
      rw [Equiv.symm_apply_apply]
      rfl
    change GB.Adj (fR ⟨j,⟨a,rfl⟩⟩) (fR (componentEquiv TR b))
    rw [hTag]
    exact heR j ⟨a,rfl⟩ ⟨b,hb⟩ hab
  have hr_cross (a : L) (b : R) (hab : T.Adj a.1 b.1) :
      (D.Adj a.1 b.1 → G.Adj (f a).1 (r b).1) ∧
      (D.Adj b.1 a.1 → G.Adj (r b).1 (f a).1) := by
    apply hgood a b (f a) (r b)
    intro h
    exact haR (componentEquiv TR b) (mem_biUnion.mpr
      ⟨(a,b), mem_filter.mpr ⟨mem_crossings.mpr hab, rfl⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  let m (a : W) : V :=
    if ha : a ∈ L then (f ⟨a,ha⟩).1 else (r ⟨a,(hcover a).resolve_left ha⟩).1
  refine ⟨⟨m, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · simpa [m, ha, hb] using f.map_adj' (u := ⟨a,ha⟩) (v := ⟨b,hb⟩) hab
    · simpa [m, ha, hb] using
        (hr_cross ⟨a,ha⟩ ⟨b,(hcover b).resolve_left hb⟩ (hO.1 _ _ hab)).1 hab
    · simpa [m, ha, hb] using
        (hr_cross ⟨b,hb⟩ ⟨a,(hcover a).resolve_left ha⟩ (hO.1 _ _ hab).symm).2 hab
    · simpa [m, ha, hb] using hr_edge ⟨a,(hcover a).resolve_left ha⟩ ⟨b,(hcover b).resolve_left hb⟩ hab
  · intro a b h
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · exact congrArg Subtype.val (hf (Subtype.ext (by simpa [m,ha,hb] using h)))
    · have he : (f ⟨a,ha⟩).1 = (r ⟨b,(hcover b).resolve_left hb⟩).1 := by simpa [m,ha,hb] using h
      exact (disjoint_left.mp hAB (he ▸ (f ⟨a,ha⟩).2) (r ⟨b,(hcover b).resolve_left hb⟩).2).elim
    · have he : (r ⟨a,(hcover a).resolve_left ha⟩).1 = (f ⟨b,hb⟩).1 := by simpa [m,ha,hb] using h
      exact (disjoint_left.mp hAB (he.symm ▸ (f ⟨b,hb⟩).2) (r ⟨a,(hcover a).resolve_left ha⟩).2).elim
    · exact congrArg Subtype.val (hir (Subtype.ext (by simpa [m,ha,hb] using h)))

set_option maxHeartbeats 800000 in
/-- Under the smaller-order Sumner hypothesis, a host cut with parts of size at least six
is sufficient if each vertex is incident to at most one backward arc. -/
theorem embeds_of_matching_cut {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (A : Finset V) (hA6 : 6 ≤ #A) (hB6 : 6 ≤ #(Aᶜ))
    (hBackA : ∀ a : A, #{b : ↥Aᶜ | G.Adj b.1 a.1} ≤ 1)
    (hBackB : ∀ b : ↥Aᶜ, #{a : A | G.Adj b.1 a.1} ≤ 1) :
    Embeds D G := by
  classical
  let B := Aᶜ
  have hB6' : 6 ≤ #B := hB6
  have hAB : Disjoint A B := disjoint_compl_right
  have hab : #A + #B = 2 * n - 2 := (card_add_card_compl A).trans hV
  let x := (#A + 1) / 2
  let y := n - x
  let ga := #A + 2 - 2 * x
  let gb := #B + 2 - 2 * y
  have hx3 : 3 ≤ x := by omega
  have hy3 : 3 ≤ y := by omega
  have hxlt : x < n := by omega
  have hylt : y < n := by omega
  have hAg : 2 * x - 2 + ga = #A := by omega
  have hBg : 2 * y - 2 + gb = #B := by omega
  have hgab : ga + gb = 2 := by omega
  obtain ⟨X, hX, hdir⟩ := exists_topological_cut D hW hD x (by omega) hxlt
  let Y := Xᶜ
  have hY : #Y = y := by
    have h := (card_add_card_compl X).trans hW
    change #X + #Y = n at h
    omega
  have hXne : X.Nonempty := card_pos.mp (by omega)
  have hYne : Y.Nonempty := card_pos.mp (by omega)
  have hXY : Disjoint X Y := disjoint_compl_right
  have hcover (w : W) : w ∈ X ∨ w ∈ Y := by
    by_cases hw : w ∈ X
    · exact Or.inl hw
    · exact Or.inr (mem_compl.mpr hw)
  obtain ⟨T, hT, hO⟩ := hD
  let p := Fintype.card (on T X).ConnectedComponent
  let q := Fintype.card (on T Y).ConnectedComponent
  have hpp : 1 ≤ p := comp_pos T hXne
  have hqq : 1 ≤ q := comp_pos T hYne
  have hOX : (digraphOn D (X : Set W)).IsOrientation (on T X) :=
    ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
  have hOY : (digraphOn D (Y : Set W)).IsOrientation (on T Y) :=
    ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
  have crosses : #(crossings T X Y) = p + q - 1 := by
    have h := arc_card_split hO X hdir
    have htotal := arc_card_tree hT hO
    rw [hW] at htotal
    have ha := arc_card_add_components (hT.isAcyclic.induce (X : Set W)) hOX
    have hb := arc_card_add_components (hT.isAcyclic.induce (Y : Set W)) hOY
    change #(arcPairs (digraphOn D (X : Set W))) + p = Fintype.card (↥X) at ha
    change #(arcPairs (digraphOn D (Y : Set W))) + q = Fintype.card (↥Y) at hb
    rw [Fintype.card_coe X] at ha
    rw [Fintype.card_coe Y] at hb
    change #(arcPairs (digraphOn D (X : Set W))) + p = #X at ha
    change #(arcPairs (digraphOn D (Y : Set W))) + q = #Y at hb
    change #(arcPairs D) = #(arcPairs (digraphOn D (X : Set W))) +
      #(arcPairs (digraphOn D (Y : Set W))) + #(crossings T X Y) at h
    omega
  by_cases horder : p ≤ q ∧ (q = p → 1 ≤ gb)
  · refine pack_side ih hT hO hG X Y hXne hXY hcover
      (by omega) (by omega) (by omega) A B hAB (by omega) (by omega)
      gb (by omega) horder.1 horder.2 crosses (fun a b => G.Adj b.1 a.1) hBackA ?_
    intro u v a b hbad
    have hne : a.1 ≠ b.1 := fun he => disjoint_left.mp hAB (he ▸ a.2) b.2
    exact ⟨fun _ => (hG.2 _ _ hne).mpr hbad,
      fun h => (hdir _ u.2 _ (mem_compl.mp v.2) h).elim⟩
  · have hqp : q ≤ p := by
      by_contra! h
      exact horder ⟨h.le, fun he => (h.ne he.symm).elim⟩
    have heq : p = q → 1 ≤ ga := by
      intro he
      by_contra! h
      exact horder ⟨he.le, fun _ => by omega⟩
    have crosses' : #(crossings T Y X) = q + p - 1 := by
      rw [← card_crossings_swap X Y, crosses, add_comm p q]
    refine pack_side ih hT hO hG Y X hYne hXY.symm (fun w => (hcover w).symm)
      (by omega) (by omega) (by omega) B A hAB.symm (by omega) (by omega)
      ga (by omega) hqp heq crosses' (fun b a => G.Adj b.1 a.1) hBackB ?_
    intro u v b a hbad
    have hne : a.1 ≠ b.1 := fun he => disjoint_left.mp hAB (he ▸ a.2) b.2
    exact ⟨fun h => (hdir _ v.2 _ (mem_compl.mp u.2) h).elim,
      fun _ => (hG.2 _ _ hne).mpr hbad⟩

end SumnerAlmostDominant
