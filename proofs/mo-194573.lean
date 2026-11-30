import OMAStatements.S_mo_194573
import Mathlib

/-!
# MathOverflow 194573

Use SL(2,8). The matrix X with rows (0,1) and (1,1) has order three.
If X normalized a nontrivial 2-subgroup, that subgroup would contain an
involution U and its conjugate by X. Their product would have 2-power
order and therefore trace zero. The trace calculation below forces U = I.

The prime_order lemma is from LTS1052S4D in the Erdős 1052 reduction.
The Cauchy argument for an involution adapts the ConjugacyClassSizes
reduction. Source files in lefttosolve2/open-math-agents at c3b023867e:
* reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R2.H1.R1.lean
* reductions/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R1.H1.R1.lean
Credit: @asternberg, with Codex. Reused contributions are Apache-2.0.
-/

open MatrixGroups

namespace MO194573

variable (K : Type) [Field K] [CharP K 2]

theorem center_sl2 : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
  apply le_antisymm _ bot_le
  intro A hA
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr' : r ^ 2 = 1 := by simpa using hr
  have hneg : (-1 : K) = 1 := neg_one_eq_one_iff.mpr (ringChar.eq K 2)
  have : r = 1 := by rcases sq_eq_one_iff.mp hr' with h | h <;> simpa [hneg] using h
  subst r
  change A = 1
  apply Subtype.ext
  simpa using hA.symm

theorem simple_sl2 (hK : 4 ≤ Nat.card K) : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) K) := by
  haveI : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hK
  let e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K ≃* Matrix.SpecialLinearGroup (Fin 2) K :=
    (QuotientGroup.quotientMulEquivOfEq (center_sl2 K)).trans QuotientGroup.quotientBot
  exact e.symm.isSimpleGroup

theorem almost_simple_sl2 (hK : 4 ≤ Nat.card K) :
    OMA.S_mo_194573.IsAlmostSimple (Matrix.SpecialLinearGroup (Fin 2) K) := by
  let G := Matrix.SpecialLinearGroup (Fin 2) K
  haveI : IsSimpleGroup G := simple_sl2 K hK
  have hnon : ¬ ∀ a b : G, a * b = b * a := by
    intro h
    have hc : Subgroup.center G = ⊤ := Subgroup.center_eq_top_iff.mpr ⟨⟨h⟩⟩
    have hb : Subgroup.center G = ⊥ := center_sl2 K
    have : (⊥ : Subgroup G) = ⊤ := hb.symm.trans hc
    exact bot_ne_top this
  refine ⟨⊤, inferInstance, bot_ne_top.symm, ?_, ?_, ?_⟩
  · intro N hN hn
    rcases hN.eq_bot_or_eq_top with h | h
    · exact (hn h).elim
    · simp [h]
  · exact Subgroup.topEquiv.isSimpleGroup
  · intro h
    apply hnon
    intro a b
    exact congrArg Subtype.val (h ⟨a, by simp⟩ ⟨b, by simp⟩)
end MO194573

namespace MO194573

/-- A nontrivial finite 2-group contains an involution. -/
theorem exists_involution_of_nontrivial_two_group (H : Type*) [Group H] [Finite H]
    (hH : IsPGroup 2 H) (hHnt : Nontrivial H) :
    ∃ u : H, orderOf u = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨k, hk, hcard⟩ := hH.nontrivial_iff_card.mp hHnt
  have hdiv : 2 ∣ Nat.card H := by
    rw [hcard]
    exact dvd_pow_self 2 hk.ne'
  exact exists_prime_orderOf_dvd_card' 2 hdiv

/-- If a nontrivial 2-subgroup is normalized by `x`, its involution and its `x`-conjugate
have a product of 2-power order. -/
theorem normalized_two_group_has_involution_product_power
    {G : Type*} [Group G] [Finite G] (P : Subgroup G)
    (hP : IsPGroup 2 P) (hPne : P ≠ ⊥) (x : G)
    (hx : x ∈ Subgroup.normalizer (P : Set G)) :
    ∃ u : G, u ∈ P ∧ u ≠ 1 ∧ u ^ 2 = 1 ∧
      ∃ k : ℕ, (u * (x * u * x⁻¹)) ^ (2 ^ k) = 1 := by
  haveI : Finite P := Finite.of_injective (fun u : P => (u : G)) Subtype.val_injective
  have hPnt : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).2 hPne
  obtain ⟨u, huord⟩ := exists_involution_of_nontrivial_two_group P hP hPnt
  have hu_mem : (u : G) ∈ P := u.property
  have hu_ne : (u : G) ≠ 1 := by
    intro he
    have : (u : P) = 1 := Subtype.ext he
    rw [this, orderOf_one] at huord
    norm_num at huord
  have hu_sq : (u : G) ^ 2 = 1 := by
    have hu_sq' : (u : P) ^ 2 = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [huord]
    have hc := congrArg (fun v : P => (v : G)) hu_sq'
    simpa using hc
  have hx_conj : x * (u : G) * x⁻¹ ∈ P :=
    ((Subgroup.mem_set_normalizer_iff.mp hx) (u : G)).mp hu_mem
  have hprod : (u : G) * (x * (u : G) * x⁻¹) ∈ P := P.mul_mem hu_mem hx_conj
  obtain ⟨k, hk⟩ := hP ⟨(u : G) * (x * (u : G) * x⁻¹), hprod⟩
  refine ⟨u, hu_mem, hu_ne, hu_sq, k, ?_⟩
  have hc := congrArg (fun v : P => (v : G)) hk
  simpa using hc

end MO194573

namespace MO194573

open Matrix
variable {K : Type} [Field K] [CharP K 2]

private abbrev SL (K : Type) [Field K] := SpecialLinearGroup (Fin 2) K

private def tr (u : SL K) : K := u 0 0 + u 1 1

private theorem tr_square (u : SL K) : tr (u ^ 2) = tr u ^ 2 := by
  rw [pow_two u]
  let U := (u : Matrix (Fin 2) (Fin 2) K)
  change (U * U) 0 0 + (U * U) 1 1 = (U 0 0 + U 1 1) ^ 2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [CharTwo.two_eq_zero]

private theorem tr_zero (u : SL K) (k : ℕ) (h : u ^ (2 ^ k) = 1) : tr u = 0 := by
  have hpow : ∀ j : ℕ, tr (u ^ (2 ^ j)) = tr u ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, tr_square, ih, pow_mul]
  have hz := hpow k
  rw [h] at hz
  have one : tr (1 : SL K) = 0 := by simp [tr, CharTwo.add_self_eq_zero]
  rw [one] at hz
  by_contra hn
  exact pow_ne_zero _ hn hz.symm

def cycleMatrix (K : Type) [Field K] [CharP K 2] : SL K :=
  ⟨!![0, 1; 1, 1], by simp [Matrix.det_fin_two, CharTwo.neg_eq]⟩

private theorem cycle_cube : cycleMatrix K ^ 3 = 1 := by
  apply Subtype.ext
  change (!![(0:K), 1; 1, 1] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1
  rw [pow_succ, pow_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [CharTwo.add_self_eq_zero, Matrix.one_fin_two]

/-- From the reduction of Erdős 1052, `LTS1052S4D.prime_order`. -/
private lemma prime_order {M : Type*} [Monoid M] {x : M} {r : ℕ}
    (hr : r.Prime) (hx : x^r = 1) (hne : x ≠ 1) : orderOf x = r := by
  rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
  · exact False.elim (hne (orderOf_eq_one_iff.mp h))
  · exact h

theorem cycle_order : orderOf (cycleMatrix K) = 3 := by
  apply prime_order (by decide) cycle_cube
  intro h
  have e := congrArg (fun u : SL K => u 0 1) h
  simp [cycleMatrix] at e

private theorem cycle_inv : (cycleMatrix K)⁻¹ = cycleMatrix K ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', cycle_cube]

theorem no_pair (hK : ∀ z : K, z ^ 8 = z) (u : SL K)
    (hu : u ≠ 1) (hu2 : u ^ 2 = 1) (k : ℕ) :
    (u * (cycleMatrix K * u * (cycleMatrix K)⁻¹)) ^ (2 ^ k) ≠ 1 := by
  intro hp
  have htr := tr_zero u 1 (by simpa using hu2)
  have he : u 1 1 = u 0 0 := by
    have e := eq_neg_of_add_eq_zero_left htr
    simpa [tr, CharTwo.neg_eq] using e.symm
  have hprod := tr_zero _ k hp
  rw [cycle_inv] at hprod
  let b := u 0 1
  let c := u 1 0
  have hquad : b ^ 2 + b * c + c ^ 2 = 0 := by
    let a := u 0 0
    have mat : (u : Matrix (Fin 2) (Fin 2) K) = !![a,b;c,a] := by
      ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact he
    let X : Matrix (Fin 2) (Fin 2) K := !![0,1;1,1]
    let U := (u : Matrix (Fin 2) (Fin 2) K)
    rw [pow_two] at hprod
    simp only [tr, SpecialLinearGroup.coe_mul] at hprod
    change (U * (X * U * (X * X))) 0 0 + (U * (X * U * (X * X))) 1 1 = 0 at hprod
    dsimp only [U, X] at hprod
    rw [mat] at hprod
    simp only [Matrix.mul_fin_two] at hprod
    dsimp at hprod
    ring_nf at hprod ⊢
    have four : (4 : K) = 0 := by
      calc (4 : K) = 2 + 2 := by norm_num
           _ = 0 := CharTwo.add_self_eq_zero _
    simpa [four] using hprod
  have cubes : b ^ 3 = c ^ 3 := by
    linear_combination (b - c) * hquad
  have p15 (z : K) : z ^ 15 = z := by
    calc z ^ 15 = z ^ 8 * z ^ 7 := by ring
         _ = z ^ 8 := by calc
           _ = z * z ^ 7 := by rw [hK]
           _ = _ := by ring
         _ = z := hK z
  have eqbc : b = c := by
    have e := congrArg (fun z : K => z ^ 5) cubes
    simpa only [← pow_mul, p15, show 3 * 5 = 15 by decide] using e
  rw [eqbc] at hquad
  have hc : c = 0 := by
    rw [← pow_two, CharTwo.add_self_eq_zero, zero_add] at hquad
    by_contra hn
    exact pow_ne_zero _ hn hquad
  have hb : u 0 1 = 0 := eqbc.trans hc
  have hd := u.property
  rw [Matrix.det_fin_two, he, hb, zero_mul, sub_zero] at hd
  have ha : u 0 0 = 1 := by
    have sq : (u 0 0 - 1) ^ 2 = 0 := by
      rw [sub_sq, ← pow_two] at *
      simp [CharTwo.two_eq_zero, hd, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (by by_contra hn; exact pow_ne_zero _ hn sq)
  apply hu
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he, ha, hb, show u 1 0 = 0 from hc]

end MO194573

open MO194573 in
theorem OMA.solution : type_of% @OMA.S_mo_194573.main := by
  classical
  let K := GaloisField 2 3
  have cardK : Nat.card K = 8 := by
    simpa [K] using GaloisField.card 2 3 (by decide)
  letI : Fintype K := Fintype.ofFinite K
  have power (z : K) : z ^ 8 = z := by
    have c : Fintype.card K = 8 := Nat.card_eq_fintype_card.symm.trans cardK
    simpa only [c] using FiniteField.pow_card z
  let G := Matrix.SpecialLinearGroup (Fin 2) K
  refine ⟨G, inferInstance, inferInstance, almost_simple_sl2 K (by omega), cycleMatrix K, cycle_order, ?_⟩
  intro P hP hn hx
  obtain ⟨u, _, hu, hs, k, hk⟩ :=
    normalized_two_group_has_involution_product_power P hP hn (cycleMatrix K) hx
  exact no_pair power u hu hs k hk
