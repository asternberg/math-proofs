import HallDeficitBandComplete

/-!
# Score estimates for a linear semidegree band

The total score bounds the number of low-degree exceptions. A score cap also forces a
correctly oriented arc between two sufficiently large sets, enabling three-arc connectors.
-/

namespace SumnerHallConnector

open Finset Digraph

/-- The surplus of the high scores pays for the deficit of the low scores. -/
theorem weighted_low_score_count {V : Type*} (U : Finset V) (score : V → ℕ)
    {base extra a j : ℕ} (hj : j ≤ base)
    (hsum : ∑ v ∈ U, score v = U.card * base + extra)
    (hcap : ∀ v ∈ U, score v ≤ base + a) :
    (U.filter (fun v => score v ≤ base - j)).card * j + extra ≤
      (U.filter (fun v => base < score v)).card * a := by
  have hpoint : ∀ v ∈ U,
      score v + (if score v ≤ base - j then j else 0) ≤
        base + (if base < score v then a else 0) := by
    intro v hv
    have hm := hcap v hv
    split <;> split <;> omega
  have h := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
  rw [← Finset.sum_filter, ← Finset.sum_filter, hsum] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

/-- Under a degree cap, two sufficiently large sets admit an arc in the prescribed direction. -/
theorem exists_arc_between_of_score_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) (A B : Finset V)
    {t M : ℕ} (ht : 2 ≤ t) (hA : t ≤ A.card) (hB : t ≤ B.card) (hgap : 2 * M + 2 < 3 * t)
    (hcap : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ M) :
    ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  by_contra! hNo
  have hInter : (A ∩ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra! hne
    have hxy := hNo x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).2
    exact hNo y (Finset.mem_inter.mp hy).1 x (Finset.mem_inter.mp hx).2
      (not_not.mp ((hG.2 x y hne).mpr.mt hxy))
  let C := B \ A
  have hSize : B.card = C.card + (A ∩ B).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_sdiff_add_card_inter B A).symm
  have hC : 0 < C.card := by omega
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun v hv hvC =>
    (Finset.mem_sdiff.mp hvC).2 hv
  have hdeg : ∀ v ∈ C, A.card + (C.filter (G.Adj v)).card ≤ M := by
    intro v hv
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
    have hvNotA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hdisj' : Disjoint A (C.filter (G.Adj v)) :=
      hdisj.mono_right (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj']
    apply le_trans (Finset.card_le_card ?_) (hcap v)
    intro x hx
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with hxA | hxC
    · have hne : x ≠ v := fun e => hvNotA (e ▸ hxA)
      exact not_not.mp ((hG.2 x v hne).mpr.mt (hNo x hxA v hvB))
    · exact (Finset.mem_filter.mp hxC).2
  have hsum : C.card * A.card + (∑ v ∈ C, (C.filter (G.Adj v)).card) ≤ C.card * M := by
    have h := Finset.sum_le_sum hdeg
    simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] using h
  have htwo := SumnerHallMaster.two_mul_sum_outDeg_finset hG C
  have hmul : C.card * (2 * A.card + (C.card - 1)) ≤ C.card * (2 * M) := by
    rw [Nat.mul_add]
    nlinarith only [hsum, htwo]
  have hdegree := Nat.le_of_mul_le_mul_left hmul hC
  omega

end SumnerHallConnector
