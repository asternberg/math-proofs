import OMAStatements.S_mo_288164
import Mathlib

/-! Splitting a progression into odd and even indices gives incompatible
leading constants for the three positive linear polynomials X+2, 2X+1 and
2X+2. No information about the distribution of squares is needed. -/
namespace ProgressionCounts
open Finset Filter Polynomial OMA.S_mo_288164
open scoped Topology

private def hit (α : ℝ) (z : ℕ) : Prop := ∃ m : ℕ, ⌊(z : ℝ)*α⌋ = (m : ℤ)^2+1

private noncomputable def hits (α : ℝ) (a b n : ℕ) : ℕ := by
  classical
  exact ((Icc 1 n).filter (fun j => hit α (a*j+b))).card

private lemma step (α : ℝ) (a b n : ℕ) [Decidable (hit α (a*(n+1)+b))] :
    hits α a b (n+1) = hits α a b n + if hit α (a*(n+1)+b) then 1 else 0 := by
  classical
  have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) :=
    (Finset.insert_Icc_right_eq_Icc_succ (by omega : 1 ≤ n+1)).symm
  unfold hits
  rw [hi]
  by_cases h : hit α (a*(n+1)+b) <;> simp [Finset.filter_insert, h, Nat.not_succ_le_self]

private lemma doubled (α : ℝ) (n : ℕ) :
    hits α 1 2 (2*n) = hits α 2 1 n + hits α 2 2 n := by
  classical
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, step, step, ih, step α 2 1, step α 2 2]
    rw [show 1*(2*n+1+1)+2 = 2*(n+1)+2 by omega,
        show 1*(2*n+1)+2 = 2*(n+1)+1 by omega]
    omega

private noncomputable def lin (a b : ℕ) : ℤ[X] := C (a : ℤ)*X+C (b : ℤ)

private lemma spec (α : ℝ) (a b n : ℕ) : count α (lin a b) 2 n = hits α a b n := by
  classical
  have he : {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∃ m : ℕ,
        ⌊(((lin a b).eval (j : ℤ) : ℤ) : ℝ)*α⌋ = (m : ℤ)^2+1} =
      (↑((Icc 1 n).filter (fun j => hit α (a*j+b))) : Set ℕ) := by
    ext j
    simp [hit, lin, and_assoc]
  unfold count
  rw [he, Set.ncard_coe_finset]
  rfl

end ProgressionCounts

open ProgressionCounts Filter OMA.S_mo_288164 in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288164.main) := by
  intro claim
  let α := Real.sqrt 2
  have L (a b : ℕ) : Tendsto (fun n : ℕ => (hits α a b n : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
    simpa only [spec, Nat.cast_ofNat, one_div, Real.sqrt_eq_rpow] using
      claim α irrational_sqrt_two (lin a b) 2 (by decide)
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    omega
  have leftLim := (L 1 2).comp twice
  have rightLim := (L 2 1).add (L 2 2)
  have scaled : Tendsto (fun n : ℕ => (hits α 1 2 (2*n) : ℝ) / Real.sqrt n)
      atTop (𝓝 (Real.sqrt 2 * 1)) := by
    refine (tendsto_const_nhds.mul leftLim).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change Real.sqrt 2 * ((hits α 1 2 (2*n) : ℝ) / Real.sqrt (↑(2*n) : ℝ)) = _
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    field_simp
  have twoLim : Tendsto (fun n : ℕ => (hits α 1 2 (2*n) : ℝ) / Real.sqrt n)
      atTop (𝓝 (1+1)) := by
    convert rightLim using 1
    funext n
    rw [doubled, Nat.cast_add, add_div]
  have neq := tendsto_nhds_unique scaled twoLim
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
