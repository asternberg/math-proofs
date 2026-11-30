import OMAStatements.S_mo_447306
import Mathlib

/-! Project each centre to its coordinate parities. A nonzero parity difference
of weight at most three has a lift of the same squared norm in either checkerboard
coset: changing one odd coordinate from 1 to −1 switches the sum by two.
Each parity word has at most two separated preimages. -/
namespace CheckerboardProjection
open Finset OMA.S_mo_447306
variable {n : ℕ}

private def bit (a : ℤ) : Bool := decide (a % 2 = 1)
private def bits (x : Fin n → ℤ) (i : Fin n) := bit (x i)
private def tag (x : Fin n → ℤ) := bit (∑ i, x i / 2)

private lemma bit_eq {a b : ℤ} : bit a = bit b ↔ a % 2 = b % 2 := by
  simp only [bit, decide_eq_decide]
  omega

private lemma half_sum {x y : Fin n → ℤ} (he : bits x = bits y) :
    ∑ i, (x i-y i) = 2 * ((∑ i, x i/2) - ∑ i, y i/2) := by
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have h := bit_eq.mp (congrFun he i)
  omega

private lemma zero_lift {x y : Fin n → ℤ} (he : bits x = bits y) (ht : tag x = tag y) :
    hasShortRepresentative (x-y) := by
  refine ⟨0, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have h := bit_eq.mp (congrFun he i)
    change 2 ∣ x i - y i - 0
    omega
  · have h := bit_eq.mp ht
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, half_sum he]
    omega
  · simp

private lemma short_lift (x y : Fin n → ℤ) (hne : bits x ≠ bits y)
    (hs : hammingDist (bits x) (bits y) < 4) : hasShortRepresentative (x-y) := by
  classical
  let z : Fin n → ℤ := fun i => (x i-y i)%2
  have hr (i : Fin n) : z i = 0 ∨ z i = 1 := by dsimp [z]; omega
  have he (i : Fin n) : bits x i = bits y i ↔ z i = 0 := by
    change bit (x i) = bit (y i) ↔ (x i-y i)%2 = 0
    rw [bit_eq]
    omega
  have hnorm : (hammingDist (bits x) (bits y) : ℤ) = ∑ i, (z i)^2 := by
    calc
      _ = ∑ _i ∈ univ.filter (fun i => bits x i ≠ bits y i), (1:ℤ) := by simp [hammingDist]
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        rcases hr i with h|h <;> simp [he i,h]
  have small : ∑ i, (z i)^2 < 4 := by exact_mod_cast hnorm ▸ (show (hammingDist (bits x) (bits y) : ℤ) < 4 by exact_mod_cast hs)
  have two (i : Fin n) : 2 ∣ (x i-y i)-z i := by dsimp [z]; omega
  have twos : 2 ∣ ∑ i, ((x i-y i)-z i) := Finset.dvd_sum fun i _ => two i
  by_cases h4 : 4 ∣ ∑ i, ((x i-y i)-z i)
  · exact ⟨z, ⟨two,h4⟩, small⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hj' : z j = 1 := (hr j).resolve_left (fun h => hj ((he j).mpr h))
  let z' : Fin n → ℤ := fun i => z i - if i = j then 2 else 0
  refine ⟨z', ⟨?_,?_⟩,?_⟩
  · intro i
    change 2 ∣ x i-y i-(z i - if i=j then 2 else 0)
    split_ifs <;> have := two i <;> omega
  · have eqSum : (∑ i, (x i-y i-z' i)) = (∑ i, (x i-y i-z i)) + 2 := by
      simp only [z', sub_sub_eq_add_sub, sub_sub]
      simp [sub_eq_add_neg, add_assoc, sum_add_distrib, add_comm, add_left_comm]
    change 4 ∣ ∑ i, (x i-y i-z' i)
    rw [eqSum]
    omega
  · convert small using 1
    apply sum_congr rfl
    intro i _
    by_cases e : i=j
    · subst i; simp [z',hj']
    · simp [z',e]

end CheckerboardProjection

open OMA.S_mo_447306 CheckerboardProjection Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447306.main) := by
  classical
  rintro ⟨n,hn,C,sep,better⟩
  let B := C.image bits
  have code : IsBinaryCode B := by
    intro a ha b hb hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    by_contra! h
    exact sep x hx y hy (fun e => hne (congrArg bits e)) (short_lift x y hne h)
  have size : C.card ≤ (B ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x => (bits x, tag x))
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
    · intro x hx y hy eqn
      by_contra h
      exact sep x hx y hy h (zero_lift (congrArg Prod.fst eqn) (congrArg Prod.snd eqn))
  have := better B code
  simp only [card_product, card_univ, Fintype.card_bool] at size
  omega
