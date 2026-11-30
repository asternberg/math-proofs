import Mathlib

/-! Finite arithmetic for the order-twelve centroid argument. The states are signed
integer partitions of eleven, not graph or tournament enumerations. -/

namespace SumnerOrderTwelve.Profile

abbrev Shape := List ℕ × List ℕ

def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s = 0 then [[]] else []
  | f + 1, s, m =>
    (if s = 0 then [[]] else []) ++
      (List.range (min s m)).flatMap (fun j =>
        (partitions f (s - (j + 1)) (j + 1)).map (fun xs => (j + 1) :: xs))

theorem mem_partitions {f s m : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ f) (hSum : xs.sum = s) (hSort : xs.Pairwise (fun a b => b ≤ a))
    (hRange : ∀ x ∈ xs, 0 < x ∧ x ≤ m) :
    xs ∈ partitions f s m := by
  induction f generalizing s m xs with
  | zero =>
    have hEmpty : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst xs
    simp at hSum
    simp [partitions, hSum]
  | succ f ih =>
    cases xs with
    | nil =>
      simp at hSum
      simp [partitions, hSum]
    | cons x xs =>
      have hx := hRange x (by simp)
      have hTail := (List.pairwise_cons.mp hSort)
      have hSum' : xs.sum = s - x := by simp only [List.sum_cons] at hSum; omega
      have hx' : x ≤ s := by simp only [List.sum_cons] at hSum; omega
      obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
      have hj : j < min s m := by omega
      rw [partitions, List.mem_append]
      right
      apply List.mem_flatMap.mpr
      refine ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨xs, ?_, rfl⟩⟩
      apply ih (by simpa using hlen) hSum' hTail.2
      intro z hz
      exact ⟨(hRange z (by simp [hz])).1, hTail.1 z hz⟩

def admissible (p : Shape) : Prop :=
  p.1.length + p.2.length ≤ 4 ∧
    (0 < p.1.length → 0 < p.2.length →
      p.1.length + p.2.length <
        (p.1.sum - 2 * p.1.length) + (p.2.sum - 2 * p.2.length))

instance (p : Shape) : Decidable (admissible p) := by unfold admissible; infer_instance

def profiles : List Shape :=
  ((List.range 12).flatMap (fun s => (partitions 4 s 11).flatMap (fun a =>
    (partitions 4 (11 - s) 11).map (fun b => (a, b))))).filter (fun p => decide (admissible p))

theorem mem_profiles {p : Shape} (hSum : p.1.sum + p.2.sum = 11)
    (h1 : p.1.Pairwise (fun a b => b ≤ a)) (h2 : p.2.Pairwise (fun a b => b ≤ a))
    (hp1 : ∀ x ∈ p.1, 0 < x ∧ x ≤ 11) (hp2 : ∀ x ∈ p.2, 0 < x ∧ x ≤ 11)
    (ha : admissible p) : p ∈ profiles := by
  unfold profiles
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p.1.sum, List.mem_range.mpr (by omega), ?_⟩, decide_eq_true ha⟩
  apply List.mem_flatMap.mpr
  have hlen := ha.1
  refine ⟨p.1, mem_partitions (by omega) rfl h1 hp1, List.mem_map.mpr ⟨p.2, ?_, Prod.eta _⟩⟩
  exact mem_partitions (by omega) (by omega) h2 hp2

def demand (a : List ℕ) : ℕ :=
  max a.sum <|
    max (2 * a[0]?.getD 0 - 2) <|
      max (a[0]?.getD 0 + 2 * a[1]?.getD 0 - 2) <|
        max (a[0]?.getD 0 + a[1]?.getD 0 + 2 * a[2]?.getD 0 - 2)
          (a[0]?.getD 0 + a[1]?.getD 0 + a[2]?.getD 0 + 2 * a[3]?.getD 0 - 2)

def fits (p : Shape) (score : ℕ) : Prop :=
  demand p.1 ≤ score ∧ demand p.2 ≤ 21 - score

instance (p : Shape) (score : ℕ) : Decidable (fits p score) := by unfold fits; infer_instance

/-- A successful root or a choice of an outgoing or incoming branch of size at most six.
Every possible profile at the next root is checked using the size of its returning branch. -/
def works (lo hi : ℕ) : ℕ → Shape → Bool
  | 0, p => decide (fits p lo ∨ fits p hi)
  | f + 1, p =>
    decide (fits p lo ∨ fits p hi) ||
      (p.1.any (fun b => decide (0 < b ∧ b ≤ 6) &&
        profiles.all (fun q => if q.2.headD 0 = 12 - b then works lo hi f q else true))) ||
      (p.2.any (fun b => decide (0 < b ∧ b ≤ 6) &&
        profiles.all (fun q => if q.1.headD 0 = 12 - b then works lo hi f q else true)))

def covers_centroids (lo hi : ℕ) : Bool :=
  profiles.all (fun p =>
    if p.1.headD 0 ≤ 6 ∧ p.2.headD 0 ≤ 6 then works lo hi 2 p else true)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem centroid_certificate (lo hi : ℕ) (hl : 4 ≤ lo) (hul : lo ≤ 7)
    (hh : 12 ≤ hi) (huh : hi ≤ 17) : covers_centroids lo hi = true := by
  interval_cases lo <;> interval_cases hi <;> decide

end SumnerOrderTwelve.Profile
