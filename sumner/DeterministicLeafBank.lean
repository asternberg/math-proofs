import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Deterministic directional reserves obtained by halving the weight of each hit vertex. -/

namespace SumnerDeterministicBank

open Finset Digraph
open scoped BigOperators

private theorem cheap_vertex {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (S : Finset V) (hs : S.Nonempty)
    (w : V → ℕ) (hw : ∀ v ∈ S, 0 < w v) :
    ∃ u ∈ S, 2 * (∑ v ∈ S, if G.Adj u v then w v else 0) ≤ ∑ v ∈ S, w v := by
  classical
  let f (u v : V) := if G.Adj u v then w u * w v else 0
  have pair (u v : V) : f u v + f v u ≤ w u * w v := by
    by_cases h : G.Adj u v
    · have hn : u ≠ v := fun he => hG.1 u (he ▸ h)
      have hr := (hG.2 _ _ hn).mp h
      simp [f, h, hr]
    · by_cases hr : G.Adj v u <;> simp [f, h, hr, Nat.mul_comm]
  have bound := sum_le_sum (s := S) (fun u _ => sum_le_sum (s := S) (fun v _ => pair u v))
  simp only [sum_add_distrib] at bound
  have swap : (∑ u ∈ S, ∑ v ∈ S, f v u) = ∑ u ∈ S, ∑ v ∈ S, f u v := sum_comm
  rw [swap] at bound
  have row (u : V) : (∑ v ∈ S, f u v) =
      w u * (∑ v ∈ S, if G.Adj u v then w v else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    by_cases h : G.Adj u v <;> simp [h, f]
  simp_rw [row, ← mul_sum] at bound
  rw [← sum_mul] at bound
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty hs (fun u hu =>
    Nat.mul_lt_mul_of_pos_left (bad u hu) (hw u hu))
  simp_rw [Nat.mul_left_comm (w _) 2] at strict
  rw [← mul_sum, ← sum_mul] at strict
  omega

theorem bank_potential {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (S : Finset V) (t : ℕ)
    (ht : t ≤ S.card) :
    ∃ R ⊆ S, R.card = t ∧
      2^t * (∑ v ∈ S \ R, 2^((R.filter (fun u => G.Adj u v)).card)) ≤ 3^t*S.card := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, empty_subset _, rfl, ?_⟩
    simp
  | succ t ih =>
    obtain ⟨R, hr, hsize, hpotential⟩ := ih (by omega)
    let A := S \ R
    let w (v : V) := 2^((R.filter (fun u => G.Adj u v)).card)
    have hac : A.card = S.card - t := by simp [A, card_sdiff_of_subset hr, hsize]
    have hne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu, hcheap⟩ := cheap_vertex G hG A hne w (fun _ _ => by simp [w])
    have huS : u ∈ S := (mem_sdiff.mp hu).1
    have hun : u ∉ R := (mem_sdiff.mp hu).2
    refine ⟨insert u R, insert_subset huS hr, by simp [hun, hsize], ?_⟩
    have step (v : V) :
        2^(((insert u R).filter (fun x => G.Adj x v)).card) =
        w v + (if G.Adj u v then w v else 0) := by
      by_cases h : G.Adj u v
      · have hnu : u ∉ R.filter (fun x => G.Adj x v) := fun hm => hun (mem_filter.mp hm).1
        simp [filter_insert, h, hnu, w, pow_succ, Nat.mul_two]
      · simp [filter_insert, h, w]
    have sub : S \ insert u R ⊆ A := by
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_insert_of_mem h)⟩
    have onestep :
        2 * (∑ v ∈ S \ insert u R, 2^(((insert u R).filter (fun x => G.Adj x v)).card)) ≤
        3 * (∑ v ∈ A, w v) := by
      simp_rw [step]
      rw [sum_add_distrib]
      have subSum := sum_le_sum_of_subset_of_nonneg sub
        (f := fun v => w v + (if G.Adj u v then w v else 0)) (fun _ _ _ => Nat.zero_le _)
      rw [sum_add_distrib] at subSum
      rw [sum_add_distrib] at subSum
      omega
    change 2^t * (∑ v ∈ A, w v) ≤ 3^t*S.card at hpotential
    calc
      _ = 2^t * (2 * (∑ v ∈ S \ insert u R, 2^(((insert u R).filter (fun x => G.Adj x v)).card))) := by ring
      _ ≤ 2^t * (3 * ∑ v ∈ A, w v) := Nat.mul_le_mul_left _ onestep
      _ = 3 * (2^t * ∑ v ∈ A, w v) := by ring
      _ ≤ 3 * (3^t*S.card) := Nat.mul_le_mul_left _ hpotential
      _ = _ := by ring

theorem exists_in_bank {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (S : Finset V) (t r : ℕ)
    (ht : t ≤ S.card) (hn : 2^r * (3^t*S.card) < 4^t) :
    ∃ R ⊆ S, R.card = t ∧ ∀ v ∈ S \ R, r ≤ (R.filter (G.Adj v)).card := by
  classical
  obtain ⟨R, hrs, hsize, hpot⟩ := bank_potential G hG S t ht
  refine ⟨R, hrs, hsize, ?_⟩
  intro v hv
  by_contra! hsmall
  let b := (R.filter (fun u => G.Adj u v)).card
  have part : b + (R.filter (G.Adj v)).card = t := by
    have eq : R.filter (fun u => ¬ G.Adj u v) = R.filter (G.Adj v) := by
      apply filter_congr
      intro u hu
      have hne : v ≠ u := fun h => (mem_sdiff.mp hv).2 (h ▸ hu)
      exact (hG.2 _ _ hne).symm
    simp only [b, ← eq, card_filter_add_card_filter_not, hsize]
  have single : 2^b ≤ ∑ x ∈ S \ R, 2^((R.filter (fun u => G.Adj u x)).card) :=
    single_le_sum (f := fun x => 2^((R.filter (fun u => G.Adj u x)).card)) (fun _ _ => Nat.zero_le _) hv
  have e : t ≤ r+b := by omega
  have powbound : 2^t ≤ 2^r*2^b := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) e
  have cap := (Nat.mul_le_mul_left (2^t) single).trans hpot
  have lhs : 4^t ≤ 2^r*(3^t*S.card) := calc
    4^t = 2^t * 2^t := by rw [← mul_pow]; rfl
    _ ≤ 2^t * (2^r * 2^b) := Nat.mul_le_mul_left _ powbound
    _ = 2^r * (2^t * 2^b) := by ring
    _ ≤ 2^r * (3^t*S.card) := Nat.mul_le_mul_left _ cap
  omega

theorem exists_signed_bank {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (k r : ℕ)
    (hk : 2*k ≤ Fintype.card V) (hn : 2^r * (3^k*Fintype.card V) < 4^k) :
    ∃ R : Finset V, R.card = 2*k ∧ ∀ v ∉ R,
      r ≤ (R.filter (G.Adj v)).card ∧ r ≤ (R.filter (fun u => G.Adj u v)).card := by
  classical
  obtain ⟨A, _, ha, hitsA⟩ := exists_in_bank G hG univ k r (by simpa using (by omega : k ≤ Fintype.card V)) (by simpa using hn)
  let rev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hrev : rev.IsTournament := ⟨hG.1, fun u v h => hG.2 _ _ h.symm⟩
  let U := univ \ A
  have hu : U.card = Fintype.card V - k := by rw [show U = univ \ A from rfl, card_sdiff_of_subset (subset_univ _), card_univ, ha]
  obtain ⟨B, hBU, hb, hitsB⟩ := exists_in_bank rev hrev U k r (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_univ U))) hn)
  have hdis : Disjoint A B := disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (hBU hb)).2 ha)
  refine ⟨A∪B, by rw [card_union_of_disjoint hdis, ha, hb]; omega, ?_⟩
  intro v hv
  have hvu : v ∈ U := mem_sdiff.mpr ⟨mem_univ _, fun h => hv (mem_union_left _ h)⟩
  have hvb : v ∉ B := fun h => hv (mem_union_right _ h)
  exact ⟨(hitsA _ hvu).trans (card_le_card (filter_subset_filter _ subset_union_left)),
    (hitsB _ (mem_sdiff.mpr ⟨hvu, hvb⟩)).trans (card_le_card (filter_subset_filter _ subset_union_right))⟩

theorem eight_block_threshold {N k s : ℕ} (hs : 0 < s) (hk : 8*s ≤ k)
    (hN : N ≤ 2^s) : 2^(2*s) * (3^k*N) < 4^k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hstrict : (2^2 * 3^8 * 2 : ℕ)^s < (4^8)^s :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have hextra : (3:ℕ)^e ≤ 4^e := Nat.pow_le_pow_left (by decide) e
  calc
    2^(2*s) * (3^(8*s+e)*N) ≤ 2^(2*s) * (3^(8*s+e)*2^s) := by gcongr
    _ = (2^2*3^8*2)^s * 3^e := by rw [pow_add, pow_mul, pow_mul, mul_pow, mul_pow]; ring
    _ < (4^8)^s * 4^e := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hstrict (by positivity))
      (Nat.mul_le_mul_left _ hextra)
    _ = 4^(8*s+e) := by rw [pow_add, pow_mul]

/-- An explicit uniform choice in the leaf-rich regime not covered by the few-leaf theorem. -/
theorem hard_regime_threshold {n k : ℕ} (hn : 210 ≤ n) (hk : n+3 < 3*k) :
    2^(2*(k/8))*(3^k*(2*n-2)) < 4^k := by
  have powbound (s : ℕ) (hs : 9 ≤ s) : 48*s+32 ≤ 2^s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ]; omega
  have hs : 9 ≤ k/8 := by omega
  apply eight_block_threshold (by omega) (by omega)
  have := powbound _ hs
  omega

end SumnerDeterministicBank
