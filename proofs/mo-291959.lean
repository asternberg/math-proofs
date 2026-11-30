import OMAStatements.S_mo_291959

/-!
The coordinatewise quadratic program is minimized at the clipped absolute
residual. The constant offset is independent of the residual. For the
regularized objective the positive and negative parts realize the least
possible sum among nonnegative decompositions of each coordinate.

Statement and variables follow the translation by @YevhenDiachenko0.
-/

namespace HuberComparison
open OMA.S_mo_291959 Matrix Finset

private lemma scalar_bound {γ t p q : ℝ} (hg : 0 < γ) (hl : -p-q ≤ t)
    (hu : t ≤ p+q) (hp : 0 ≤ p) (hpg : p ≤ γ) (hq : 0 ≤ q) :
    rho γ t ≤ p^2 / (2*γ) + q := by
  have ha : |t| ≤ p + q := abs_le.mpr ⟨by linarith, hu⟩
  have ht : |t|^2 = t^2 := sq_abs t
  rw [show p^2 / (2*γ) + q = (p^2 + 2*γ*q)/(2*γ) by field_simp [hg.ne']]
  unfold rho
  split_ifs with hs
  · apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * γ)).mpr
    by_cases h : |t| ≤ p
    · nlinarith [mul_self_le_mul_self (abs_nonneg t) h, mul_nonneg hg.le hq]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ |t|-p) (by linarith : 0 ≤ 2*γ-(|t|+p)),
                 mul_nonneg hg.le (by linarith : 0 ≤ p+q-|t|)]
  · apply (le_div_iff₀ (by positivity : 0 < 2*γ)).mpr
    nlinarith [sq_nonneg (γ-p), mul_nonneg hg.le (by linarith : 0 ≤ p+q-|t|)]

private lemma clipped {γ t : ℝ} (hg : 0 < γ) :
    rho γ t = (min |t| γ)^2 / (2*γ) + (|t| - min |t| γ) := by
  unfold rho
  split_ifs with h
  · simp [min_eq_left h.le, sq_abs]
  · rw [min_eq_right (le_of_not_gt h)]
    field_simp
    ring

private noncomputable def energy {m : ℕ} (γ : ℝ) (r : Fin m → ℝ) := ∑ i, rho γ (r i)
private noncomputable def offset (m : ℕ) (γ : ℝ) := ∑ _i : Fin m, γ / 2
private lemma expand {m : ℕ} (γ : ℝ) (p q : Fin m → ℝ) :
    qObj γ p q + offset m γ = ∑ i, (p i ^ 2 / (2*γ) + q i) := by
  simp only [qObj, offset, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    div_eq_mul_inv, ← Finset.sum_mul, one_mul]
  ring

private lemma lower {m : ℕ} {γ : ℝ} (hg : 0 < γ) {r p q : Fin m → ℝ}
    (hf : feas γ r p q) : energy γ r ≤ qObj γ p q + offset m γ := by
  rw [expand]
  exact Finset.sum_le_sum fun i _ => scalar_bound hg (hf.1 i).1 (hf.1 i).2
    (hf.2.1 i).1 (hf.2.1 i).2 (hf.2.2 i)

private lemma realize {m : ℕ} {γ : ℝ} (hg : 0 < γ) (r : Fin m → ℝ) :
    ∃ p q, feas γ r p q ∧ energy γ r = qObj γ p q + offset m γ := by
  let p := fun i => min |r i| γ
  let q := fun i => |r i| - p i
  refine ⟨p, q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp [q]
    constructor <;> linarith [le_abs_self (r i), neg_le_abs (r i)]
  · intro i
    exact ⟨le_min (abs_nonneg _) hg.le, min_le_right _ _⟩
  · intro i
    exact sub_nonneg.mpr (min_le_left _ _)
  · rw [expand]
    exact Finset.sum_congr rfl fun i _ => clipped hg

private lemma split_abs {n : ℕ} (x : Fin n → ℝ) :
    ∃ a b : Fin n → ℝ, x = a - b ∧ (∀ j, 0 ≤ a j) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, |x j|) = ∑ j, (a j + b j) := by
  refine ⟨fun j => max (x j) 0, fun j => max (-x j) 0, ?_,
    fun j => le_max_right _ _, fun j => le_max_right _ _, ?_⟩
  · funext j
    change x j = max (x j) 0 - max (-x j) 0
    by_cases h : 0 ≤ x j
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have hl := le_of_not_ge h
      simp [max_eq_right hl, max_eq_left (neg_nonneg.mpr hl)]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ x j
    · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have hl := le_of_not_ge h
      simp [abs_of_nonpos hl, max_eq_right hl, max_eq_left (neg_nonneg.mpr hl)]

private lemma penalty {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, |(a-b) j|) ≤ ∑ j, (a j + b j) := by
  apply Finset.sum_le_sum
  intro j _
  exact abs_le.mpr ⟨by dsimp; linarith [ha j], by dsimp; linarith [hb j]⟩

end HuberComparison

open HuberComparison OMA.S_mo_291959 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_291959.main := by
  intro m n A b γ α hg hα
  constructor
  · intro x
    constructor
    · intro hm
      obtain ⟨p,q,hf,he⟩ := realize hg (b - A *ᵥ x)
      refine ⟨p,q,hf,?_⟩
      intro y P Q hy
      have h := hm y
      simp only [huberObj, zero_mul, add_zero] at h
      change energy γ _ ≤ energy γ _ at h
      linarith [lower hg hy]
    · rintro ⟨p,q,hf,hm⟩ y
      obtain ⟨P,Q,hF,hE⟩ := realize hg (b - A *ᵥ y)
      simp only [huberObj, zero_mul, add_zero]
      change energy γ _ ≤ energy γ _
      linarith [lower hg hf, hm y P Q hF]
  · intro x
    constructor
    · intro hm
      obtain ⟨a,d,hx,ha,hd,hs⟩ := split_abs x
      obtain ⟨p,q,hf,he⟩ := realize hg (b - A *ᵥ x)
      refine ⟨a,d,p,q,hx,?_,ha,hd,?_⟩
      · simpa only [hx, Matrix.mulVec_sub] using hf
      intro c e P Q hc hcp hep
      have hc' : feas γ (b - A *ᵥ (c-e)) P Q := by simpa only [Matrix.mulVec_sub] using hc
      have h := hm (c-e)
      change energy γ _ + α * _ ≤ energy γ _ + α * _ at h
      rw [hs] at h
      linarith [lower hg hc', mul_le_mul_of_nonneg_left (penalty c e hcp hep) hα]
    · rintro ⟨a,d,p,q,hx,hf,ha,hd,hm⟩ y
      obtain ⟨c,e,hy,hc,hee,hs⟩ := split_abs y
      obtain ⟨P,Q,hF,hE⟩ := realize hg (b - A *ᵥ y)
      have hFy : feas γ (b - (A *ᵥ c - A *ᵥ e)) P Q := by
        simpa only [hy, Matrix.mulVec_sub] using hF
      have hFx : feas γ (b - A *ᵥ x) p q := by
        simpa only [hx, Matrix.mulVec_sub] using hf
      have hp := penalty a d ha hd
      rw [← hx] at hp
      change energy γ _ + α * _ ≤ energy γ _ + α * _
      rw [hs]
      linarith [lower hg hFx, hm c e P Q hFy hc hee, mul_le_mul_of_nonneg_left hp hα]
