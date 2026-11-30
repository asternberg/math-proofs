import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Ring.Fin

/-! Cyclic three-colourings of oriented trees and the leaves in each colour. -/

namespace SumnerCyclicTreeColor

open Finset SimpleGraph Digraph
open scoped BigOperators

private def weight {W : Type*} {T : SimpleGraph W} (D : Digraph W)
    [DecidableRel D.Adj] : {a b : W} → T.Walk a b → Fin 3
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => (if D.Adj a b then 1 else -1) + weight D p

private lemma weight_concat {W : Type*} {T : SimpleGraph W} (D : Digraph W)
    [DecidableRel D.Adj] {a b z : W} (p : T.Walk a b) (h : T.Adj b z) :
    weight D (p.concat h) = weight D p + (if D.Adj b z then 1 else -1) := by
  induction p with
  | nil => simp [Walk.concat, weight]
  | cons h' p ih =>
    simp only [Walk.concat, Walk.cons_append, weight, add_assoc, add_right_inj]
    exact ih h

theorem exists_color {W : Type*} {T : SimpleGraph W} {D : Digraph W}
    (hT : T.IsTree) (hO : D.IsOrientation T) :
    ∃ c : W → Fin 3, ∀ ⦃u v⦄, D.Adj u v → c v = c u + 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  choose p hp _ using hT.existsUnique_path r
  refine ⟨fun v => weight D (p v), ?_⟩
  intro u v huv
  change weight D (p v) = weight D (p u) + 1
  have h := hO.1 _ _ huv
  by_cases hu : u ∈ (p v).support
  · rw [hT.isAcyclic.path_concat (hp u) (hp v) h hu, weight_concat, if_pos huv]
  · have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (hp u) (hp v) h hu
    have hn : ¬ D.Adj v u := (hO.2 _ _ h).mp huv
    rw [hT.isAcyclic.path_concat (hp v) (hp u) h.symm hv, weight_concat, if_neg hn]
    simp

theorem color_leaves_bound {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {D : Digraph W}
    (hT : T.IsTree) (hO : D.IsOrientation T) (c : W → Fin 3)
    (hc : ∀ ⦃u v⦄, D.Adj u v → c v = c u + 1) (i : Fin 3)
    (hn : 2 ≤ Fintype.card W) :
    2 * (univ.filter (fun v => c v = i)).card + 1 ≤ Fintype.card W +
      (univ.filter (fun v => c v = i ∧ T.degree v = 1)).card := by
  classical
  let H := univ.filter (fun v => c v = i)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos (v : W) : 0 < T.degree v :=
    (T.degree_pos_iff_exists_adj v).mpr (hT.connected.preconnected.exists_adj_of_nontrivial v)
  have proper {a b : W} (hab : T.Adj a b) : c a ≠ c b := by
    by_cases h : D.Adj a b
    · have e := hc h
      intro eq
      rw [← eq] at e
      omega
    · have e := hc (Classical.byContradiction (fun hh => h ((hO.2 _ _ hab).mpr hh)))
      intro eq
      rw [eq] at e
      omega
  have hdis : (H : Set W).PairwiseDisjoint (fun v => T.incidenceFinset v) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    have adj := T.adj_of_mem_incidenceSet hab ((T.mem_incidenceFinset a e).mp hea)
      ((T.mem_incidenceFinset b e).mp heb)
    exact proper adj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have subset : H.biUnion (fun v => T.incidenceFinset v) ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
    exact T.incidenceFinset_subset v hv
  have hsum : ∑ v ∈ H, T.degree v ≤ T.edgeFinset.card := by
    simpa [Finset.card_biUnion hdis] using Finset.card_le_card subset
  have point (v : W) : 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    have := hpos v
    split <;> omega
  have lb := Finset.sum_le_sum (s := H) (fun v _ => point v)
  have hf : H.filter (fun v => T.degree v = 1) =
      univ.filter (fun v => c v = i ∧ T.degree v = 1) := by
    ext v
    simp [H]
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_boole, hf, Nat.cast_id] at lb
  have he := hT.card_edgeFinset
  change 2 * H.card + 1 ≤ _
  omega

end SumnerCyclicTreeColor
