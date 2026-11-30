import OMAStatements.S_mo_50922

/-!
The conic equation factors as (D − b²C)(D + b²C) = 1 − b⁴.
This recovers its nonexceptional parameter and makes the square tests
on the two lifted coordinates exact.
-/

namespace RamsdenClassification
open OMA.S_mo_50922

private lemma roots_iff (x v : ℚ) : x ∈ roots v ↔ x ^ 2 = v := by
  constructor
  · intro h
    unfold roots at h
    split_ifs at h with hv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simpa using hv
    · simpa using h
  · rintro rfl
    have hs : Rat.sqrt (x ^ 2) = |x| := by simpa [pow_two] using Rat.sqrt_eq x
    simp only [roots, hs, sq_abs, if_true, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : 0 ≤ x
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h), neg_neg])

private lemma coords {b x y C D : ℚ} (hb : b ≠ 0) :
    projection b x y = (C,D) ↔
      x^2 = b^2+D-b^2*C ∧ y^2 = b^2-D-b^2*C := by
  change ((2*b^2-x^2-y^2)/(2*b^2), (x^2-y^2)/2) = (C,D) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂⟩
    field_simp [hb] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    constructor <;> field_simp [hb] <;> ring

private lemma surface_conic {b C D x y : ℚ}
    (hx : x^2 = b^2+D-b^2*C) (hy : y^2 = b^2-D-b^2*C) :
    onSurface b x y ↔ onConic b C D := by
  unfold onSurface onConic
  rw [hx,hy]
  constructor <;> intro he <;> linear_combination -he

private lemma lift_iff {b C D : ℚ} (hb : b ≠ 0) (hc : onConic b C D) (x y : ℚ) :
    (x,y) ∈ lifts b C D ↔ onSurface b x y ∧ projection b x y = (C,D) := by
  have hm : (x,y) ∈ lifts b C D ↔
      x ∈ roots (b^2+D-b^2*C) ∧ y ∈ roots (b^2-D-b^2*C) := Finset.mem_product
  rw [hm, roots_iff, roots_iff]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨(surface_conic hx hy).mpr hc, (coords hb).mpr ⟨hx,hy⟩⟩
  · exact fun h => (coords hb).mp h.2

private lemma parametrizes {b C D : ℚ} (hb : b ≠ 0) (hfour : b^4 ≠ 1)
    (hc : onConic b C D) : ∃ t : ℚ, t ≠ 0 ∧ lineParam b t = (C,D) := by
  have hf : (D+b^2*C)*(D-b^2*C) = 1-b^4 := by
    unfold onConic at hc
    linear_combination hc
  have ht : D-b^2*C ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hf
    exact hfour (by linarith)
  have hd := (div_eq_iff ht).mpr hf.symm
  refine ⟨D-b^2*C, ht, ?_⟩
  unfold lineParam
  rw [hd, Prod.mk.injEq]
  constructor <;> field_simp [hb] <;> ring

private lemma param_on {b t : ℚ} (hb : b ≠ 0) (ht : t ≠ 0) :
    onConic b (lineParam b t).1 (lineParam b t).2 := by
  unfold onConic lineParam
  dsimp
  field_simp [hb,ht] <;> ring

end RamsdenClassification

open OMA.S_mo_50922 RamsdenClassification in
theorem OMA.solution : type_of% @OMA.S_mo_50922.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    unfold onSurface at h
    nlinarith [sq_nonneg (x*y)]
  · intro b x y hb
    unfold onSurface
    rw [hb]
    have he : x^2*y^2+1 = (x^2+y^2)*1 ↔ (x^2-1)*(y^2-1)=0 := by
      constructor <;> intro h <;> linear_combination h
    rw [he, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · intro b C D hb hc x y
    exact lift_iff hb hc x y
  · intro b x y hb hfour
    constructor
    · intro hs
      obtain ⟨C,D,h⟩ : ∃ C D, projection b x y = (C,D) := ⟨_,_,rfl⟩
      obtain ⟨hx,hy⟩ := (coords hb).mp h
      have hc := (surface_conic hx hy).mp hs
      obtain ⟨t,ht,he⟩ := parametrizes hb hfour hc
      exact ⟨t,ht,by rw [he]; exact (lift_iff hb hc x y).mpr ⟨hs,h⟩⟩
    · rintro ⟨t,ht,hm⟩
      exact ((lift_iff hb (param_on hb ht) x y).mp hm).1
