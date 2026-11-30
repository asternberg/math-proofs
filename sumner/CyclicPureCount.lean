import CyclicTreeColor

/-! Edge counts for three classes of an oriented tree. -/
namespace SumnerCyclicTreeColor
open Finset SimpleGraph

/-- Besides every edge incident to class j, count a separate edge for each
vertex of class i adjacent to class k. -/
theorem nonpure_count {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (c : W → Fin 3)
    (proper : ∀ ⦃v w⦄, T.Adj v w → c v ≠ c w) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hn : 2 ≤ Fintype.card W) :
    2 * (univ.filter (fun v => c v = j)).card +
      (univ.filter (fun v => c v = i ∧ ∃ w, T.Adj v w ∧ c w = k)).card + 1 ≤
      Fintype.card W + (univ.filter (fun v => c v = j ∧ T.degree v = 1)).card := by
  classical
  let H := univ.filter (fun v => c v = j)
  let S := univ.filter (fun v => c v = i ∧ ∃ w, T.Adj v w ∧ c w = k)
  have cols (v : S) : c v = i := (mem_filter.mp v.property).2.1
  have nbr (v : S) : ∃ w, T.Adj v w ∧ c w = k := (mem_filter.mp v.property).2.2
  choose f hadj hf using nbr
  let edge (v : S) := s(v.val, f v)
  have inj : Function.Injective edge := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Subtype.ext h.1
    · exact (hik ((cols a).symm.trans ((congrArg c h.1).trans (hf b)))).elim
  let E := univ.image edge
  have ecard : E.card = S.card := by
    rw [show E = univ.image edge from rfl, card_image_of_injective _ inj, card_univ, Fintype.card_coe]
  let F := H.biUnion (fun v => T.incidenceFinset v)
  have dis : (H : Set W).PairwiseDisjoint (fun v => T.incidenceFinset v) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e he1 he2
    have ab := T.adj_of_mem_incidenceSet hab ((T.mem_incidenceFinset a e).mp he1)
      ((T.mem_incidenceFinset b e).mp he2)
    exact proper ab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hd : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨v, _, rfl⟩ := mem_image.mp he
    obtain ⟨u, hu, he'⟩ := mem_biUnion.mp h
    have hcol : c u = j := (mem_filter.mp hu).2
    rcases (T.mk'_mem_incidenceSet_iff.mp ((T.mem_incidenceFinset u _).mp he')).2 with h | h
    · exact hij ((cols v).symm.trans ((congrArg c h).symm.trans hcol))
    · exact hjk (hcol.symm.trans ((congrArg c h).trans (hf v)))
  have sub : E ∪ F ⊆ T.edgeFinset := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨v, _, rfl⟩ := mem_image.mp he
      exact T.mem_edgeFinset.mpr (hadj v)
    · obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
      exact T.incidenceFinset_subset v hv
  have edges := card_le_card sub
  rw [card_union_of_disjoint hd, ecard, show F = H.biUnion (fun v => T.incidenceFinset v) from rfl,
    card_biUnion dis] at edges
  simp only [SimpleGraph.card_incidenceFinset_eq_degree] at edges
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have point (v : W) : 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    have pos := (T.degree_pos_iff_exists_adj v).mpr (hT.connected.preconnected.exists_adj_of_nontrivial v)
    split <;> omega
  have lb := Finset.sum_le_sum (s := H) (fun v _ => point v)
  have filter_eq : H.filter (fun v => T.degree v = 1) =
      univ.filter (fun v => c v = j ∧ T.degree v = 1) := by ext v; simp [H]
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_boole,
    filter_eq, Nat.cast_id] at lb
  have he := hT.card_edgeFinset
  change 2 * H.card + S.card + 1 ≤ _
  omega
end SumnerCyclicTreeColor
