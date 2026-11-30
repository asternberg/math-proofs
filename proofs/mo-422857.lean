import OMAStatements.S_mo_422857
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MO422857Scratch

open Polynomial Finset

noncomputable def polyCoeff (c : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (c (n - j)) * Polynomial.X ^ j

lemma eval_polyCoeff (c : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    (polyCoeff c n).eval z = ∑ j ∈ Finset.range (n + 1), c (n - j) * z ^ j := by
  unfold polyCoeff
  rw [Polynomial.eval_finsetSum]
  simp

lemma coeff_polyCoeff (c : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) :
    (polyCoeff c n).coeff j = c (n - j) := by
  classical
  unfold polyCoeff
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [Ne.symm hij]
  · intro h
    have : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact (h this).elim

lemma coeff_zero_of_eval_zero (c : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n)
    (heval : ∀ z : ℝ, (polyCoeff c n).eval z = 0) : c j = 0 := by
  have hp : polyCoeff c n = 0 := Polynomial.funext (fun z => by simpa using heval z)
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (n - j)) hp
  rw [coeff_polyCoeff c (by omega)] at hc
  simpa [Nat.sub_sub_self hj] using hc

lemma sum_sub_factor {α : Type*} (s : Finset α) (A B C Z : α → ℝ) :
    (∑ i ∈ s, (A i - 2 * (B i - C i)) * Z i) =
      (∑ i ∈ s, A i * Z i) - 2 * ((∑ i ∈ s, B i * Z i) - (∑ i ∈ s, C i * Z i)) := by
  calc
    _ = ∑ i ∈ s, (A i * Z i - 2 * (B i * Z i - C i * Z i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      rw [← Finset.mul_sum]
      rw [Finset.sum_sub_distrib]

lemma sum_scalar {α : Type*} (s : Finset α) (q : ℝ) (a z : α → ℝ) :
    (∑ i ∈ s, q * a i * z i) = q * (∑ i ∈ s, a i * z i) := by
  calc
    _ = ∑ i ∈ s, q * (a i * z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [Finset.mul_sum]

lemma sum_q_sub {α : Type*} (s : Finset α) (q : ℝ) (a b z : α → ℝ) :
    (∑ i ∈ s, (q * a i - b i) * z i) =
      q * (∑ i ∈ s, a i * z i) - ∑ i ∈ s, b i * z i := by
  calc
    _ = ∑ i ∈ s, (q * (a i * z i) - b i * z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma deriv_sum_mul_const (F : ℕ → ℝ → ℝ) (n : ℕ) (z x : ℝ)
    (hF : ∀ j, DifferentiableAt ℝ (F j) x) :
    deriv (fun y => ∑ j ∈ Finset.range (n + 1), F (n - j) y * z ^ j) x =
      ∑ j ∈ Finset.range (n + 1), deriv (F (n - j)) x * z ^ j := by
  rw [deriv_fun_sum (fun j hj => (hF (n - j)).mul_const (z ^ j))]
  simp only [deriv_mul_const_field]


end MO422857Scratch

open MO422857Scratch Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_422857.main := by
  intro n u f g h hu hf hg hh hfzero he1 he2 he3 l hl1 hln x
  let q : ℝ → ℝ := fun x => 4 * u x - deriv (deriv u) x
  have hfD (j : ℕ) (x : ℝ) : DifferentiableAt ℝ (f j) x :=
    ((contDiff_iff_contDiffAt.mp (hf j)) x).differentiableAt (by simp)
  have hgD (j : ℕ) (x : ℝ) : DifferentiableAt ℝ (g j) x :=
    ((contDiff_iff_contDiffAt.mp (hg j)) x).differentiableAt (by simp)
  have hhD (j : ℕ) (x : ℝ) : DifferentiableAt ℝ (h j) x :=
    ((contDiff_iff_contDiffAt.mp (hh j)) x).differentiableAt (by simp)

  have c1 (j : ℕ) (hjn : j ≤ n) (x : ℝ) :
      deriv (f j) x = 2 * (g j x - f j x) := by
    let c : ℕ → ℝ := fun r => deriv (f r) x - 2 * (g r x - f r x)
    have heval : ∀ z : ℝ, (polyCoeff c n).eval z = 0 := by
      intro z
      rw [eval_polyCoeff]
      have heq := he1 z x
      rw [deriv_sum_mul_const f n z x (fun i => hfD i x)] at heq
      dsimp [c]
      change (∑ r ∈ Finset.range (n + 1),
        (deriv (f (n - r)) x - 2 * (g (n - r) x - f (n - r) x)) * z ^ r) = 0
      rw [sum_sub_factor]
      linear_combination heq
    have hc := coeff_zero_of_eval_zero c hjn heval
    dsimp [c] at hc
    linarith

  have c2 (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (x : ℝ) :
      deriv (g j) x = q x * f (j - 1) x - h (j - 1) x := by
    let d : ℕ → ℝ := fun r => deriv (g r) x
    let e : ℕ → ℝ := fun r => q x * f r x - h r x
    let p : Polynomial ℝ := Polynomial.X * polyCoeff d n - polyCoeff e n
    have heval : ∀ z : ℝ, p.eval z = 0 := by
      intro z
      have heq := he2 z x
      rw [deriv_sum_mul_const g n z x (fun i => hgD i x)] at heq
      dsimp [p]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        eval_polyCoeff, eval_polyCoeff]
      change z * (∑ r ∈ Finset.range (n + 1), deriv (g (n - r)) x * z ^ r) -
        (∑ r ∈ Finset.range (n + 1), (q x * f (n - r) x - h (n - r) x) * z ^ r) = 0
      rw [sum_q_sub]
      linear_combination heq
    have hp : p = 0 := Polynomial.funext (fun z => by simpa using heval z)
    have hc := congrArg (fun P : Polynomial ℝ => P.coeff (n - j + 1)) hp
    dsimp [p] at hc
    rw [Polynomial.coeff_sub, show n - j + 1 = (n - j) + 1 by rfl,
      Polynomial.coeff_X_mul,
      coeff_polyCoeff d (by omega : n - j ≤ n),
      coeff_polyCoeff e (by omega : n - j + 1 ≤ n)] at hc
    have hs1 : n - (n - j) = j := Nat.sub_sub_self hjn
    have hs2 : n - (n - j + 1) = j - 1 := by omega
    dsimp [d, e] at hc
    rw [hs1, hs2] at hc
    linarith

  have c3 (j : ℕ) (hjn : j ≤ n) (x : ℝ) :
      deriv (h j) x = 2 * h j x - 2 * q x * g j x := by
    let c : ℕ → ℝ := fun r => deriv (h r) x - 2 * (h r x - q x * g r x)
    have heval : ∀ z : ℝ, (polyCoeff c n).eval z = 0 := by
      intro z
      rw [eval_polyCoeff]
      have heq := he3 z x
      rw [deriv_sum_mul_const h n z x (fun i => hhD i x)] at heq
      dsimp [c]
      change (∑ r ∈ Finset.range (n + 1),
        (deriv (h (n - r)) x - 2 * (h (n - r) x - q x * g (n - r) x)) * z ^ r) = 0
      rw [sum_sub_factor, sum_scalar]
      linear_combination heq
    have hc := coeff_zero_of_eval_zero c hjn heval
    dsimp [c] at hc
    linarith

  have gfun (j : ℕ) (hjn : j ≤ n) :
      g j = fun y => f j y + (1 / 2 : ℝ) * deriv (f j) y := by
    funext y
    have heq := c1 j hjn y
    linarith
  have hfun (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
      h (j - 1) = fun y => q y * f (j - 1) y - deriv (g j) y := by
    funext y
    have heq := c2 j hj1 hjn y
    linarith

  have hfDeriv (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (f j)) := by
    simpa using (contDiff_infty_iff_deriv.mp (hf j)).2
  have hgDeriv (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (g j)) := by
    simpa using (contDiff_infty_iff_deriv.mp (hg j)).2
  have huDeriv : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := by
    simpa using (contDiff_infty_iff_deriv.mp hu).2
  have huDeriv2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv u)) := by
    simpa using (contDiff_infty_iff_deriv.mp huDeriv).2
  have hfDeriv2 (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (f j))) := by
    simpa using (contDiff_infty_iff_deriv.mp (hfDeriv j)).2
  have hqSmooth : ContDiff ℝ (⊤ : ℕ∞) q := by
    have h4u : ContDiff ℝ (⊤ : ℕ∞) (fun y => 4 * u y) := by
      simpa [smul_eq_mul] using ContDiff.const_smul (4 : ℝ) hu
    dsimp [q]
    exact h4u.sub huDeriv2

  have gDerivFun : deriv (g l) =
      fun y => deriv (f l) y + (1 / 2 : ℝ) * deriv (deriv (f l)) y := by
    funext y
    have heq := congrArg (fun F : ℝ → ℝ => deriv F y) (gfun l hln)
    have hfd : DifferentiableAt ℝ (deriv (f l)) y :=
      ((contDiff_iff_contDiffAt.mp (hfDeriv l)) y).differentiableAt (by simp)
    rw [deriv_fun_add (hfD l y) (hfd.const_mul (1 / 2 : ℝ)), deriv_const_mul_field] at heq
    exact heq
  have gDeriv2At : deriv (deriv (g l)) x =
      deriv (deriv (f l)) x + (1 / 2 : ℝ) * deriv (deriv (deriv (f l))) x := by
    have heq := congrArg (fun F : ℝ → ℝ => deriv F x) gDerivFun
    have hfd : DifferentiableAt ℝ (deriv (f l)) x :=
      ((contDiff_iff_contDiffAt.mp (hfDeriv l)) x).differentiableAt (by simp)
    have hfd2 : DifferentiableAt ℝ (deriv (deriv (f l))) x :=
      ((contDiff_iff_contDiffAt.mp (hfDeriv2 l)) x).differentiableAt (by simp)
    rw [deriv_fun_add hfd (hfd2.const_mul (1 / 2 : ℝ)), deriv_const_mul_field] at heq
    exact heq

  have hDerivAt : deriv (h (l - 1)) x =
      deriv q x * f (l - 1) x + q x * deriv (f (l - 1)) x - deriv (deriv (g l)) x := by
    have hqdiff : DifferentiableAt ℝ q x :=
      ((contDiff_iff_contDiffAt.mp hqSmooth) x).differentiableAt (by simp)
    have hfdiff : DifferentiableAt ℝ (f (l - 1)) x := hfD (l - 1) x
    have hgd : DifferentiableAt ℝ (deriv (g l)) x :=
      ((contDiff_iff_contDiffAt.mp (hgDeriv l)) x).differentiableAt (by simp)
    have hprod : deriv (fun y => q y * f (l - 1) y) x =
        deriv q x * f (l - 1) x + q x * deriv (f (l - 1)) x :=
      deriv_fun_mul hqdiff hfdiff
    have hsub : deriv (fun y => q y * f (l - 1) y - deriv (g l) y) x =
        deriv (fun y => q y * f (l - 1) y) x - deriv (deriv (g l)) x :=
      deriv_fun_sub (hqdiff.mul hfdiff) hgd
    calc
      deriv (h (l - 1)) x = deriv (fun y => q y * f (l - 1) y - deriv (g l) y) x :=
        congrArg (fun F : ℝ → ℝ => deriv F x) (hfun l hl1 hln)
      _ = deriv (fun y => q y * f (l - 1) y) x - deriv (deriv (g l)) x := hsub
      _ = _ := by rw [hprod]
  have hthird := c3 (l - 1) (by omega) x
  have hprev := gfun (l - 1) (by omega)
  have hmid := congrFun (hfun l hl1 hln) x
  have hcombo :
      deriv q x * f (l - 1) x + q x * deriv (f (l - 1)) x - deriv (deriv (g l)) x =
        2 * (q x * f (l - 1) x - deriv (g l) x) -
          2 * q x * (f (l - 1) x + (1 / 2 : ℝ) * deriv (f (l - 1)) x) := by
    calc
      _ = 2 * h (l - 1) x - 2 * q x * g (l - 1) x := by linarith [hDerivAt, hthird]
      _ = _ := by rw [hmid, congrFun hprev x]
  have hcombo' :
      deriv q x * f (l - 1) x + q x * deriv (f (l - 1)) x - deriv (deriv (g l)) x =
        -2 * deriv (g l) x - q x * deriv (f (l - 1)) x := by
    calc
      _ = 2 * (q x * f (l - 1) x - deriv (g l) x) -
          2 * q x * (f (l - 1) x + (1 / 2 : ℝ) * deriv (f (l - 1)) x) := hcombo
      _ = _ := by ring
  have hkey : deriv (deriv (g l)) x - 2 * deriv (g l) x =
      deriv q x * f (l - 1) x + 2 * q x * deriv (f (l - 1)) x := by
    dsimp [q] at hcombo' ⊢
    linarith [hcombo']
  have hrec :
      4 * deriv (f l) x - deriv (deriv (deriv (f l))) x =
        -2 * (deriv q x * f (l - 1) x + 2 * q x * deriv (f (l - 1)) x) := by
    have hgp := congrFun gDerivFun x
    rw [gDeriv2At, hgp] at hkey
    linear_combination -2 * hkey
  have hqDeriv : deriv q x = 4 * deriv u x - deriv (deriv (deriv u)) x := by
    have huD : DifferentiableAt ℝ u x :=
      ((contDiff_iff_contDiffAt.mp hu) x).differentiableAt (by simp)
    have hu2D : DifferentiableAt ℝ (deriv (deriv u)) x :=
      ((contDiff_iff_contDiffAt.mp huDeriv2) x).differentiableAt (by simp)
    change deriv (fun y => 4 * u y - deriv (deriv u) y) x = _
    rw [deriv_fun_sub (huD.const_mul 4) hu2D, deriv_const_mul_field]
  rw [hqDeriv] at hrec
  simpa [q, add_comm] using hrec
