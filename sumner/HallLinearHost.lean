import HallLinearBudget
import HallLinearIngredients

/-!
# Directional scores and the allowed host vertices

The smaller high-score class controls how many vertices have low degree in either direction.
Removing those vertices preserves enough choices for the greedy core extension.
-/

namespace SumnerHallConnector

open Finset Digraph

/-- Neighbors in the specified direction. -/
def directionalNeighbors {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (sign : Bool) (v : V) : Finset V :=
  if sign then Finset.univ.filter (G.Adj v) else Finset.univ.filter (fun u => G.Adj u v)

/-- Vertices with directional score at least `n - 1`. -/
def highScore {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (n : ℕ) (sign : Bool) : Finset V :=
  Finset.univ.filter (fun v => n - 2 < (directionalNeighbors G sign v).card)

/-- The threshold and host sets used by the linear semidegree embedding argument. -/
structure LinearHostSetup {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (n k m : ℕ) where
  threshold : ℕ
  window : ℕ
  blocks : ℕ
  excluded : Finset V
  thresholdLeLeaf : threshold ≤ k
  windowPositive : 0 < window
  blocksPositive : 0 < blocks
  highCapacity : ∀ s, 3 * window ≤ (highScore G n s).card
  coversWalk : 2 * m - 1 ≤ blocks * window
  weightCapacity : 2 * (blocks * threshold) ≤ k
  goodScores : ∀ v ∉ excluded, ∀ s, n - 1 - threshold ≤ (directionalNeighbors G s v).card
  allowedDegree : ∀ v s, m - 1 ≤ (directionalNeighbors G s v \ excluded).card

set_option maxHeartbeats 800000 in
/-- The linear numerical budget yields a deletion set and two sufficiently large score classes. -/
theorem exists_linear_host_setup {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) {n k m a : ℕ}
    (hV : Fintype.card V = 2 * n - 2) (hn : m + k = n) (hm : 1 ≤ m) (hmk : m ≤ 2 * k)
    (ha : 1 ≤ a) (hk : 96 * a ≤ k)
    (hSemi : ∀ v, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                   n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card) :
    Nonempty (LinearHostSetup G n k m) := by
  classical
  let score (s : Bool) (v : V) := (directionalNeighbors G s v).card
  have hscoreSemi (s : Bool) (v : V) : n - 1 - a ≤ score s v := by
    cases s
    · simpa [score, directionalNeighbors] using (hSemi v).2
    · simpa [score, directionalNeighbors] using (hSemi v).1
  have hpair (s : Bool) (v : V) : score s v + score (!s) v = 2 * n - 3 := by
    have h := SumnerHallMaster.degree_sum_finset hG (Finset.univ : Finset V) v (Finset.mem_univ v)
    simp only [Finset.card_univ, hV] at h
    cases s <;> simpa [score, directionalNeighbors, Nat.add_comm,
      show 2 * n - 2 - 1 = 2 * n - 3 by omega] using h
  have hcap (s : Bool) (v : V) : score s v ≤ n - 2 + a := by
    have := hscoreSemi (!s) v
    have := hpair s v
    omega
  have htotal (s : Bool) : ∑ v : V, score s v = Fintype.card V * (n - 2) + (n - 1) := by
    have hdouble : 2 * (∑ v : V, score s v) = Fintype.card V * (Fintype.card V - 1) := by
      cases s
      · simpa [score, directionalNeighbors] using
          SumnerHallMaster.two_mul_sum_inDeg_finset hG (Finset.univ : Finset V)
      · simpa [score, directionalNeighbors] using
          SumnerHallMaster.two_mul_sum_outDeg_finset hG (Finset.univ : Finset V)
    have heq : Fintype.card V - 1 = 2 * (n - 2) + 1 := by omega
    have heq' : Fintype.card V = 2 * (n - 1) := by omega
    rw [heq] at hdouble
    nlinarith [heq']
  let high := highScore G n
  have hComplement : high false = (Finset.univ : Finset V) \ high true := by
    ext v
    have h := hpair true v
    simp only [Bool.not_true] at h
    change ((v ∈ Finset.univ.filter (fun v => n - 2 < score false v)) ↔
      v ∈ Finset.univ \ Finset.univ.filter (fun v => n - 2 < score true v))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_lt]
    omega
  have hsumHigh : (high false).card + (high true).card = 2 * n - 2 := by
    rw [hComplement, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV]
    have := Finset.card_le_univ (high true)
    omega
  let h := min (high false).card (high true).card
  let sign : Bool := if (high false).card ≤ (high true).card then false else true
  have hsign : (high sign).card = h := by
    dsimp only [sign]
    split
    · next hs => simp [h, min_eq_left hs]
    · next hs => simp [h, min_eq_right (by omega : (high true).card ≤ (high false).card)]
  have hh₂ : h ≤ n - 1 := by
    have hf : h ≤ (high false).card := min_le_left _ _
    have ht : h ≤ (high true).card := min_le_right _ _
    omega
  have hLowBound (j : ℕ) (hj : j ≤ n - 2) :
      (Finset.univ.filter (fun v => score sign v ≤ n - 2 - j)).card * j + (n - 1) ≤ h * a := by
    have h0 := weighted_low_score_count (Finset.univ : Finset V) (score sign) hj
      (by simpa using htotal sign) (fun v _ => hcap sign v)
    change _ ≤ (high sign).card * a at h0
    simpa only [hsign] using h0
  have hh₁ : n - 1 ≤ a * h := by
    have h0 := hLowBound 0 (by omega)
    simpa [Nat.mul_comm] using h0
  obtain ⟨j, q, blocks, hj₁, hj₂, hq, hblocks, hqHigh, hWalk, hWeight, hjLower⟩ :=
    exists_linear_budget hn hm hmk ha hk hh₁ hh₂
  let low (v : V) : Prop := ∃ s : Bool, score s v ≤ n - 2 - j
  let B := if j < a then Finset.univ.filter low else ∅
  have hB : 65 * B.card ≤ 64 * k := by
    by_cases hj : j < a
    · have hUpper := hjLower hj
      have hSmall : 65 * h < 32 * k := by
        have hlt := Nat.mul_lt_mul_of_pos_right hj (show 0 < k by omega)
        have hlt' := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 32 by omega)
        have hlt'' := hUpper.trans_lt hlt'
        have hcomm : 65 * a * h = (65 * h) * a := by ring
        have hcomm' : 32 * (a * k) = (32 * k) * a := by ring
        rw [hcomm, hcomm'] at hlt''
        exact Nat.lt_of_mul_lt_mul_right hlt''
      let Low := Finset.univ.filter (fun v => score sign v ≤ n - 2 - j)
      have hLower := hLowBound j (by omega)
      change Low.card * j + (n - 1) ≤ h * a at hLower
      have hLow : 65 * Low.card ≤ 32 * k := by
        have hm := Nat.mul_le_mul_left 65 (show Low.card * j ≤ h * a by omega)
        have he₁ : 65 * (Low.card * j) = (65 * Low.card) * j := by ring
        have he₂ : 65 * (h * a) = 65 * a * h := by ring
        have he₃ : 32 * (j * k) = (32 * k) * j := by ring
        rw [he₁, he₂] at hm
        have hm' := hm.trans hUpper
        rw [he₃] at hm'
        exact Nat.le_of_mul_le_mul_right hm' (by omega)
      have hSub : B ⊆ high sign ∪ Low := by
        intro v hv
        have hlow : low v := by simpa [B, hj] using hv
        by_cases hvHigh : v ∈ high sign
        · exact Finset.mem_union_left _ hvHigh
        · have hbelow : score sign v ≤ n - 2 := by
            have hnot : ¬ n - 2 < score sign v := by simpa [high, highScore, score] using hvHigh
            omega
          have hother : n - 1 ≤ score (!sign) v := by have := hpair sign v; omega
          obtain ⟨t, ht⟩ := hlow
          have htSign : t = sign := by
            by_contra! hne
            have htFlip : t = !sign := Bool.eq_not_of_ne hne
            rw [htFlip] at ht
            omega
          subst t
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      have hu := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
      rw [hsign] at hu
      omega
    · simp [B, hj]
  refine ⟨⟨j, q, blocks, B, (by omega), hq, hblocks, ?_, hWalk, hWeight, ?_, ?_⟩⟩
  · intro s
    apply hqHigh.trans
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro v hv s
    by_cases hj : j < a
    · by_contra! hd
      apply hv
      simp only [B, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s, by change score s v < _ at hd; omega⟩
    · have heq : j = a := by omega
      rw [heq]
      exact hscoreSemi s v
  · intro v s
    have h0 := hscoreSemi s v
    have hdiff := Finset.le_card_sdiff B (directionalNeighbors G s v)
    change score s v - B.card ≤ _ at hdiff
    omega

end SumnerHallConnector
