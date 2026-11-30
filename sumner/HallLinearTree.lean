import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic

/-!
# Closed walks and connected subsets of trees

A closed walk of length twice the edge count covers a finite tree. Its short subwalks
provide connected sets in which to concentrate the leaf anchors.
-/

namespace SumnerHallConnector

open Finset SimpleGraph

private theorem exists_spanning_closed_walk_aux :
    ∀ n : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W],
      (T : SimpleGraph W) → T.IsTree → Fintype.card W = n → ∀ r : W,
        ∃ p : T.Walk r r, p.length = 2 * (n - 1) ∧ ∀ v : W, v ∈ p.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ T hT hW r
    classical
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨SimpleGraph.Walk.nil, ?_, fun v => ?_⟩
      · simp only [SimpleGraph.Walk.length_nil]
        omega
      · simp [hsub.elim v r]
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l, _, _, hldeg, _⟩ := hT.exists_ne_and_degree_eq_one
    have hlpos : 0 < T.degree l := by omega
    obtain ⟨v, hlv⟩ := (T.degree_pos_iff_exists_adj l).mp hlpos
    let S : Set W := ({l} : Set W)ᶜ
    have hS : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
    have hcardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase l) (fun w => by simp [S]),
        Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]
    have hv : v ∈ S := by
      simpa [S] using (T.ne_of_adj hlv).symm
    obtain ⟨p, hlen, hspan⟩ := ih (n - 1) (by omega) (T.induce S) hS hcardS ⟨v, hv⟩
    let inc : T.induce S →g T := ⟨Subtype.val, fun h => h⟩
    let detour : T.Walk v v := .cons hlv.symm (.cons hlv .nil)
    let q := detour.append (p.map inc)
    have hq (w : W) : w ∈ q.support := by
      apply (SimpleGraph.Walk.mem_support_append_iff detour (p.map inc)).mpr
      by_cases hw : w = l
      · left
        simp [detour, hw]
      · right
        rw [SimpleGraph.Walk.support_map]
        exact List.mem_map.mpr ⟨⟨w, by simpa [S] using hw⟩, hspan _, rfl⟩
    refine ⟨q.rotate r (hq r), ?_, fun w => ?_⟩
    · rw [SimpleGraph.Walk.length_rotate]
      simp only [q, detour, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_map, hlen]
      omega
    · exact (SimpleGraph.Walk.mem_support_rotate_iff q r (hq r)).mpr (hq w)

/-- A finite tree admits a closed spanning walk of length twice its number of edges. -/
theorem exists_spanning_closed_walk {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hT : T.IsTree) (r : W) :
    ∃ p : T.Walk r r, p.length = 2 * (Fintype.card W - 1) ∧ ∀ w : W, w ∈ p.support :=
  exists_spanning_closed_walk_aux (Fintype.card W) T hT rfl r

set_option maxHeartbeats 800000 in
/-- One short interval of a spanning walk contains a prescribed fraction of the total weight. -/
theorem exists_connected_set_with_weight {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hT : T.IsTree) (r : W) (weight : W → ℕ)
    {q blocks threshold : ℕ} (hq : 0 < q) (hblocks : 0 < blocks)
    (hsize : 2 * Fintype.card W - 1 ≤ blocks * q)
    (hw : blocks * threshold ≤ ∑ v : W, weight v) :
    ∃ S : Finset W, (T.induce (S : Set W)).IsTree ∧ S.card ≤ q ∧
      threshold ≤ ∑ v ∈ S, weight v := by
  classical
  obtain ⟨p, hplen, hcover⟩ := exists_spanning_closed_walk T hT r
  have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
  have hpSupport : p.support.length = 2 * Fintype.card W - 1 := by
    rw [SimpleGraph.Walk.length_support, hplen]
    omega
  have hq_len : p.support.length ≤ blocks * q := hpSupport ▸ hsize
  have hIndex : ∀ v : W, ∃ i : Fin p.support.length, p.support[i.val] = v := by
    intro v
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp (hcover v)
    exact ⟨⟨i, hi⟩, hiv⟩
  choose index hindex using hIndex
  let block (v : W) : Fin blocks := ⟨(index v).val / q, by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have := (index v).isLt
    omega⟩
  let part (i : Fin blocks) : Finset W := Finset.univ.filter (fun v => block v = i)
  let total (i : Fin blocks) := ∑ v ∈ part i, weight v
  have htotal : (∑ i : Fin blocks, total i) = ∑ v : W, weight v := by
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) weight
  obtain ⟨b, _, hb⟩ := (Finset.univ : Finset (Fin blocks)).exists_max_image total
    ⟨⟨0, hblocks⟩, Finset.mem_univ _⟩
  have hmax : threshold ≤ total b := by
    have hsum := Finset.sum_le_sum hb
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, htotal] at hsum
    exact Nat.le_of_mul_le_mul_left (hw.trans hsum) hblocks
  let start := b.val * q
  let sectionWalk := (p.drop start).take (q - 1)
  let S := sectionWalk.support.toFinset
  have hset : (S : Set W) = {v | v ∈ sectionWalk.support} := by
    ext v
    simp [S]
  have htree : (T.induce (S : Set W)).IsTree := by
    rw [hset]
    exact ⟨sectionWalk.connected_induce_support, hT.isAcyclic.induce _⟩
  have hcard : S.card ≤ q := by
    calc
      S.card ≤ sectionWalk.support.length := List.toFinset_card_le _
      _ ≤ q := by
        dsimp only [sectionWalk]
        rw [SimpleGraph.Walk.support_take, List.length_take, Nat.sub_add_cancel hq]
        exact min_le_left _ _
  have hpart : part b ⊆ S := by
    intro v hv
    have hbv : block v = b := (Finset.mem_filter.mp hv).2
    have heq : (index v).val / q = b.val := congrArg Fin.val hbv
    have hmod := Nat.mod_add_div (index v).val q
    rw [heq] at hmod
    have hmod_lt := Nat.mod_lt (index v).val hq
    have hindex_lt := (index v).isLt
    have hWindow : start ≤ (index v).val ∧ (index v).val < start + q := by
      dsimp only [start]
      rw [Nat.mul_comm q b.val] at hmod
      omega
    have hstart : start ≤ p.length := by
      have hls := SimpleGraph.Walk.length_support p
      omega
    have hlist : sectionWalk.support = (p.support.drop start).take q := by
      dsimp only [sectionWalk]
      rw [SimpleGraph.Walk.support_take, SimpleGraph.Walk.drop_support_eq_support_drop_min,
        Nat.sub_add_cancel hq, min_eq_left hstart]
    have hkt : (index v).val - start < ((p.support.drop start).take q).length := by
      rw [List.length_take, List.length_drop]
      omega
    apply List.mem_toFinset.mpr
    rw [hlist]
    apply List.mem_iff_getElem.mpr
    refine ⟨(index v).val - start, hkt, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have hstart_eq : start + ((index v).val - start) = (index v).val := by omega
    simpa only [hstart_eq, Nat.sub_add_cancel hWindow.1] using hindex v
  exact ⟨S, htree, hcard, hmax.trans (Finset.sum_le_sum_of_subset hpart)⟩

end SumnerHallConnector
