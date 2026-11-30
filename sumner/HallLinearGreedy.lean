import HallDeficitBandComplete
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Greedy extension of an embedded connected set in a tree

The given images are preserved. Every new image lies in the allowed set.
-/

namespace SumnerHallConnector

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

private lemma exists_boundary_of_walk {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (S : Finset W) {x y : W} (p : T.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, T.Adj u v := by
  induction p with
  | nil => exact (hy hx).elim
  | cons h p ih =>
    rename_i u v _
    by_cases hv : v ∈ S
    · exact ih hv hy
    · exact ⟨u, hx, v, hv, h⟩

private lemma eq_of_adj_to_connected_set {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsAcyclic) {S : Finset W} (hS : (T.induce (S : Set W)).Connected)
    {x y v : W} (hx : x ∈ S) (hy : y ∈ S) (hv : v ∉ S)
    (hxv : T.Adj x v) (hyv : T.Adj y v) : x = y := by
  by_contra! hxy
  obtain ⟨p, hp⟩ := hS.exists_isPath (⟨x, hx⟩ : (S : Set W)) ⟨y, hy⟩
  let inc : T.induce (S : Set W) →g T := ⟨Subtype.val, fun h => h⟩
  let p' : T.Walk x y := p.map inc
  have hp' : p'.IsPath := hp.map Subtype.val_injective
  let q : T.Walk x y := .cons hxv (.cons hyv.symm .nil)
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [q, hxy, T.ne_of_adj hxv, T.ne_of_adj hyv.symm]
  have heq : p' = q := congrArg Subtype.val
    ((hT.subsingleton_path x y).elim ⟨p', hp'⟩ ⟨q, hq⟩)
  have hvq : v ∈ q.support := by simp [q]
  have hvp : v ∈ p'.support := heq ▸ hvq
  rw [SimpleGraph.Walk.support_map] at hvp
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hvp
  exact hv (hu ▸ u.property)

private lemma connected_insert_of_adj {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    {S : Finset W} (hS : (T.induce (S : Set W)).Connected) {x v : W}
    (hx : x ∈ S) (h : T.Adj x v) : (T.induce (insert v (S : Set W))).Connected := by
  let XS : (insert v S : Set W) := ⟨x, Set.mem_insert_of_mem v hx⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨XS, ?_⟩
  intro y
  rcases Set.mem_insert_iff.mp y.property with hy | hy
  · apply SimpleGraph.Adj.reachable
    change T.Adj x y.val
    rw [hy]
    exact h
  · let inc : T.induce (S : Set W) →g T.induce (insert v S : Set W) :=
      ⟨fun z => ⟨z.val, Set.mem_insert_of_mem v z.property⟩, fun h => h⟩
    exact (hS ⟨x, hx⟩ ⟨y.val, hy⟩).map inc

private lemma exists_in_list_avoiding {V : Type*} [DecidableEq V] (A U : Finset V) (p : V)
    (hpU : p ∈ U) (hpA : p ∉ A) (hsize : U.card ≤ A.card) : ∃ z ∈ A, z ∉ U := by
  by_contra! h
  have hsub : A ⊆ U.erase p := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, h z hz⟩
    rintro rfl
    exact hpA hz
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hpU] at hcard
  have hpos : 0 < U.card := Finset.card_pos.mpr ⟨p, hpU⟩
  omega

/-- An embedding of a connected set extends greedily when the allowed directional
neighborhoods all contain at least the order of the tree minus one vertices. -/
theorem extend_connected_embedding {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (D : Digraph W) {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) (allowed : Finset V)
    (hDegree : ∀ v, Fintype.card W - 1 ≤ (allowed.filter (G.Adj v)).card ∧
                    Fintype.card W - 1 ≤ (allowed.filter (fun u => G.Adj u v)).card)
    (S : Finset W) (hS : (T.induce (S : Set W)).Connected) (f : W → V)
    (hInj : Set.InjOn f (S : Set W))
    (hArc : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (f x) (f y)) :
    ∃ g : W → V, Function.Injective g ∧ (∀ x y, D.Adj x y → G.Adj (g x) (g y)) ∧
      (∀ x ∈ S, g x = f x) ∧ ∀ x ∉ S, g x ∈ allowed := by
  classical
  let feasible (U : Finset W) : Prop := S ⊆ U ∧ (T.induce (U : Set W)).Connected ∧
    ∃ g : W → V, Set.InjOn g (U : Set W) ∧
      (∀ x ∈ U, ∀ y ∈ U, D.Adj x y → G.Adj (g x) (g y)) ∧
      (∀ x ∈ S, g x = f x) ∧ ∀ x ∈ U, x ∉ S → g x ∈ allowed
  let choices : Finset (Finset W) := Finset.univ.filter feasible
  have hSn : S ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.Subset.refl _, hS, f, hInj, hArc, (fun _ _ => rfl), (fun _ hx hn => (hn hx).elim)⟩
  obtain ⟨U, hU, hmax⟩ := choices.exists_max_image Finset.card ⟨S, hSn⟩
  obtain ⟨hSsub, hUconn, g, hgInj, hgArc, hgS, hgOutside⟩ := (Finset.mem_filter.mp hU).2
  by_cases hUall : U = Finset.univ
  · subst U
    exact ⟨g, (fun _ _ he => hgInj (by simp) (by simp) he),
      (fun x y => hgArc x (by simp) y (by simp)), hgS, (fun x => hgOutside x (by simp))⟩
  obtain ⟨u⟩ := hUconn.nonempty
  obtain ⟨v, hv⟩ : ∃ v : W, v ∉ U := by
    by_contra! h
    apply hUall
    ext x
    simp [h x]
  obtain ⟨p⟩ := hT.connected u.val v
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_boundary_of_walk U p u.property hv
  have huniq : ∀ z ∈ U, T.Adj z y → z = x := fun z hz hzy =>
    eq_of_adj_to_connected_set hT.isAcyclic hUconn hz hx hy hzy hxy
  let used := U.image g
  have hused : used.card ≤ Fintype.card W - 1 := by
    have hlt : U.card < Fintype.card W := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hUall⟩)
    have := Finset.card_image_le (s := U) (f := g)
    change used.card ≤ U.card at this
    omega
  have hgused : g x ∈ used := Finset.mem_image_of_mem g hx
  have hnew : ∃ z ∈ allowed, z ∉ used ∧
      (D.Adj x y → G.Adj (g x) z) ∧ (D.Adj y x → G.Adj z (g x)) := by
    by_cases hout : D.Adj x y
    · obtain ⟨z, hz, hzu⟩ := exists_in_list_avoiding
        (allowed.filter (G.Adj (g x))) used (g x) hgused
        (fun h => hG.1 _ (Finset.mem_filter.mp h).2) (hused.trans (hDegree _).1)
      exact ⟨z, (Finset.mem_filter.mp hz).1, hzu, fun _ => (Finset.mem_filter.mp hz).2,
        fun hi => ((hO.2 x y hxy).mp hout hi).elim⟩
    · obtain ⟨z, hz, hzu⟩ := exists_in_list_avoiding
        (allowed.filter (fun w => G.Adj w (g x))) used (g x) hgused
        (fun h => hG.1 _ (Finset.mem_filter.mp h).2) (hused.trans (hDegree _).2)
      exact ⟨z, (Finset.mem_filter.mp hz).1, hzu, fun ho => (hout ho).elim,
        fun _ => (Finset.mem_filter.mp hz).2⟩
  obtain ⟨z, hz, hzu, hzOut, hzIn⟩ := hnew
  let g' (w : W) := if w = y then z else g w
  have hOld (w : W) (hw : w ∈ U) : g' w = g w := by
    have hne : w ≠ y := fun e => by subst w; exact hy hw
    simp [g', hne]
  have hNew : g' y = z := by simp [g']
  have hMap : Set.InjOn g' (insert y U : Set W) := by
    intro b hb c hc hbc
    rcases Set.mem_insert_iff.mp hb with hby | hb <;> rcases Set.mem_insert_iff.mp hc with hcy | hc
    · exact hby.trans hcy.symm
    · rw [hby, hNew, hOld c hc] at hbc
      exact (hzu (hbc ▸ Finset.mem_image_of_mem g hc)).elim
    · rw [hOld b hb, hcy, hNew] at hbc
      exact (hzu (hbc.symm ▸ Finset.mem_image_of_mem g hb)).elim
    · rw [hOld b hb, hOld c hc] at hbc
      exact hgInj hb hc hbc
  have hArcs : ∀ b ∈ insert y U, ∀ c ∈ insert y U, D.Adj b c → G.Adj (g' b) (g' c) := by
    intro b hb c hc hbc
    rcases Finset.mem_insert.mp hb with hby | hb <;> rcases Finset.mem_insert.mp hc with hcy | hc
    · exact (T.ne_of_adj (hO.1 _ _ hbc) (hby.trans hcy.symm)).elim
    · rw [hby] at hbc
      have he := huniq c hc (hO.1 _ _ hbc).symm
      rw [hby, he, hNew, hOld x hx]
      exact hzIn (he ▸ hbc)
    · rw [hcy] at hbc
      have he := huniq b hb (hO.1 _ _ hbc)
      rw [he, hcy, hOld x hx, hNew]
      exact hzOut (he ▸ hbc)
    · rw [hOld b hb, hOld c hc]
      exact hgArc b hb c hc hbc
  have hOutside : ∀ w ∈ insert y U, w ∉ S → g' w ∈ allowed := by
    intro w hw hws
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa only [hNew] using hz
    · rw [hOld w hw]
      exact hgOutside w hw hws
  have hConn : (T.induce ((insert y U : Finset W) : Set W)).Connected := by
    rw [Finset.coe_insert]
    exact connected_insert_of_adj hUconn hx hxy
  have hMap' : Set.InjOn g' ((insert y U : Finset W) : Set W) := by
    rw [Finset.coe_insert]
    exact hMap
  have hChoice : insert y U ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hSsub.trans (Finset.subset_insert _ _), hConn, g', hMap', hArcs,
    (fun w hw => (hOld w (hSsub hw)).trans (hgS w hw)), hOutside⟩
  have := hmax _ hChoice
  rw [Finset.card_insert_of_notMem hy] at this
  omega

end SumnerHallConnector
