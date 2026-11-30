import Mathlib.Tactic

/-!
# Parameters for the connected seed

These bounds support the same coefficient as the path-based proof with a single seed.
-/

namespace SumnerHallConnector

/-- A budget for selecting the seed under the sharper leaf-count assumption. -/
theorem exists_linear_budget {n k m a h : ℕ}
    (hn : m + k = n) (hm : 1 ≤ m) (hmk : m ≤ 2 * k)
    (ha : 1 ≤ a) (hk : 96 * a ≤ k) (hh₁ : n - 1 ≤ a * h) (hh₂ : h ≤ n - 1) :
    ∃ j q blocks : ℕ, 1 ≤ j ∧ j ≤ a ∧ 0 < q ∧ 0 < blocks ∧ 3 * q ≤ h ∧
      2 * m - 1 ≤ blocks * q ∧ 2 * (blocks * j) ≤ k ∧
      (j < a → 65 * a * h ≤ 32 * (j * k)) := by
  have hkPos : 0 < k := by omega
  have hka : k ≤ a * h := le_trans (by omega) hh₁
  have hh : 96 ≤ h := Nat.le_of_mul_le_mul_left
    (show a * 96 ≤ a * h by simpa only [Nat.mul_comm a 96] using hk.trans hka) ha
  let q := h / 3
  have hq : 0 < q := by dsimp [q]; omega
  have hqSmall : 3 * q ≤ h := by dsimp [q]; omega
  have hqLarge : 5 * h ≤ 16 * q := by dsimp [q]; omega
  let L := (2 * m - 2) / q + 1
  have hL : 0 < L := Nat.succ_pos _
  have hmod := Nat.mod_add_div (2 * m - 2) q
  have hmod_lt := Nat.mod_lt (2 * m - 2) hq
  have hLSize : 2 * m - 1 ≤ L * q := by
    dsimp only [L]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 * m - 2) / q) q]
    omega
  have hLH : 5 * (L * h) ≤ 32 * m + 5 * h := by
    have hmultip := Nat.mul_le_mul_left ((2 * m - 2) / q) hqLarge
    have he₁ : (2 * m - 2) / q * (5 * h) = 5 * ((2 * m - 2) / q * h) := by ring
    have he₂ : (2 * m - 2) / q * (16 * q) = 16 * (q * ((2 * m - 2) / q)) := by ring
    rw [he₁, he₂] at hmultip
    dsimp only [L]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let X := 65 * (a * h)
  let den := 32 * k
  have hden : 0 < den := by dsimp [den]; omega
  let ceil := (X - 1) / den + 1
  let j := min a ceil
  have hj₁ : 1 ≤ j := le_min ha (Nat.succ_le_succ (Nat.zero_le _))
  have hj₂ : j ≤ a := min_le_left _ _
  have hjc : j ≤ ceil := min_le_right _ _
  have hCeilMod := Nat.mod_add_div (X - 1) den
  have hCeilModLt := Nat.mod_lt (X - 1) hden
  have hCeil : ceil * den = den * ((X - 1) / den) + den := by
    dsimp only [ceil]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((X - 1) / den) den]
  have hJDen : j * den = 32 * (j * k) := by dsimp [den]; ring
  have hjUpper : 32 * (j * k) ≤ 97 * (a * h) := by
    have hjmul := Nat.mul_le_mul_right den hjc
    rw [hJDen, hCeil] at hjmul
    dsimp only [X, den] at hCeilMod hCeilModLt hjmul
    omega
  have hjLower : j < a → 65 * a * h ≤ 32 * (j * k) := by
    intro hj
    have hjc_eq : j = ceil := by unfold j at hj ⊢; omega
    have heq : 65 * a * h = X := by dsimp only [X]; ring
    rw [heq, ← hJDen, hjc_eq, hCeil]
    omega
  have hBlockCap : 5 * (L * h) ≤ 79 * k := by omega
  have hWeight : k * (160 * (L * j)) ≤ k * (7663 * a) := calc
    k * (160 * (L * j)) = (5 * L) * (32 * (j * k)) := by ring
    _ ≤ (5 * L) * (97 * (a * h)) := Nat.mul_le_mul_left _ hjUpper
    _ = (97 * a) * (5 * (L * h)) := by ring
    _ ≤ (97 * a) * (79 * k) := Nat.mul_le_mul_left _ hBlockCap
    _ = k * (7663 * a) := by ring
  have hWeight' := Nat.le_of_mul_le_mul_left hWeight hkPos
  exact ⟨j, q, L, hj₁, hj₂, hq, hL, hqSmall, hLSize, by omega, hjLower⟩

end SumnerHallConnector
