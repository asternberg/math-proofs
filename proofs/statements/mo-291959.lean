import Mathlib

/-!
# MathOverflow 291959: Solve Huber's M-Estimation using quadratic programming

Source: https://mathoverflow.net/questions/291959
Credit: @YevhenDiachenko0

The post derives two quadratic programs and claims that the Huber M-estimation problem
`minimize ρ(b - A x) + α |x|` becomes them: first (ignoring `α |x|`) the QP in `(x, p, q)`
`minimize (1/(2γ)) pᵀp + eᵀ(q - (γ/2) e)` subject to `-p - q ≤ b - A x ≤ p + q`, `0 ≤ p ≤ γ e`,
`q ≥ 0`; then (with `α |x|`) the QP in `(x⁺, x⁻, p, q)` with objective
`(1/(2γ)) pᵀp + eᵀ(q - (γ/2) e) + α eᵀ(x⁺ + x⁻)`, constraint
`-p - q ≤ b - [A  -A][x⁺; x⁻] ≤ p + q`, `0 ≤ p ≤ γ e`, `q ≥ 0`, `x⁺ ≥ 0`, `x⁻ ≥ 0`.
We state both claims as equivalence of the optimization problems: `x` minimizes the Huber
objective iff it is the `x`-part (resp. `x⁺ - x⁻`) of a minimizer of the QP.

Conventions. `A` is `m × n`, `γ > 0`, `α ≥ 0` (regularization weight); `ρ(t) = t²/(2γ)` if `|t| < γ`
and `|t| - γ/2` otherwise; `ρ(b - A x)` is the sum of `ρ` over the coordinates and `|x|` is the
`ℓ¹` norm; vector inequalities are coordinatewise.
-/

namespace OMA.S_mo_291959

open Matrix

/-- Huber's function. -/
noncomputable def rho (γ t : ℝ) : ℝ := if |t| < γ then t ^ 2 / (2 * γ) else |t| - γ / 2

/-- The Huber objective `ρ(b - A x) + α |x|`. -/
noncomputable def huberObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (γ α : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, rho γ ((b - A *ᵥ x) i) + α * ∑ j, |x j|

/-- The quadratic objective `(1/(2γ)) pᵀp + eᵀ(q - (γ/2) e)`. -/
noncomputable def qObj {m : ℕ} (γ : ℝ) (p q : Fin m → ℝ) : ℝ :=
  (1 / (2 * γ)) * ∑ i, p i ^ 2 + ∑ i, (q i - γ / 2)

/-- Constraints `-p - q ≤ r ≤ p + q`, `0 ≤ p ≤ γ e`, `q ≥ 0`. -/
def feas {m : ℕ} (γ : ℝ) (r p q : Fin m → ℝ) : Prop :=
  (∀ i, -p i - q i ≤ r i ∧ r i ≤ p i + q i) ∧ (∀ i, 0 ≤ p i ∧ p i ≤ γ) ∧ ∀ i, 0 ≤ q i

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (γ α : ℝ),
    0 < γ → 0 ≤ α →
    (∀ x : Fin n → ℝ, (∀ y, huberObj A b γ 0 x ≤ huberObj A b γ 0 y) ↔
      ∃ p q : Fin m → ℝ, feas γ (b - A *ᵥ x) p q ∧
        ∀ (x' : Fin n → ℝ) (p' q' : Fin m → ℝ), feas γ (b - A *ᵥ x') p' q' →
          qObj γ p q ≤ qObj γ p' q') ∧
    (∀ x : Fin n → ℝ, (∀ y, huberObj A b γ α x ≤ huberObj A b γ α y) ↔
      ∃ (xp xm : Fin n → ℝ) (p q : Fin m → ℝ), x = xp - xm ∧
        feas γ (b - (A *ᵥ xp - A *ᵥ xm)) p q ∧ (∀ j, 0 ≤ xp j) ∧ (∀ j, 0 ≤ xm j) ∧
        ∀ (xp' xm' : Fin n → ℝ) (p' q' : Fin m → ℝ),
          feas γ (b - (A *ᵥ xp' - A *ᵥ xm')) p' q' → (∀ j, 0 ≤ xp' j) → (∀ j, 0 ≤ xm' j) →
          qObj γ p q + α * ∑ j, (xp j + xm j) ≤ qObj γ p' q' + α * ∑ j, (xp' j + xm' j)) := by
  sorry

end OMA.S_mo_291959
