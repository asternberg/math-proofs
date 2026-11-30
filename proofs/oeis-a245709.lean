import OMAStatements.S_oeis_a245709
import Mathlib

/-!
The prime-shift multiplicativity argument follows the factorization argument in
`proofs/oeis-a247284.lean` (the lemmas `shift_mul` and `shift_pow_four_le`).
Shifting prime indices down and then back up fixes odd inputs. Strong induction
then gives the left inverse for the two recursive permutations. Restricting that
inverse to their even inputs suffices for the first fixed-point equation.
-/
namespace A245709Proof
open OMA.S_oeis_a245709

private lemma shift_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization.prod (fun p e => f p ^ e) =
    a.factorization.prod (fun p e => f p ^ e) * b.factorization.prod (fun p e => f p ^ e) := by
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private lemma down_pos (n : ℕ) : 0 < a064989 n := by
  change 0 < ∏ p ∈ n.primeFactors, pp p ^ n.factorization p
  apply Finset.prod_pos
  intro p _
  apply pow_pos
  unfold pp
  split
  · decide
  · exact (Nat.prime_nth_prime _).pos

private lemma down_le {n : ℕ} (hn : n ≠ 0) : a064989 n ≤ n := by
  unfold a064989
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  apply Finset.prod_le_prod'
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  apply Nat.pow_le_pow_left
  unfold pp
  split
  · exact hpp.pos
  · calc Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
           (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (Nat.sub_le _ _)
         _ = p := Nat.nth_count hpp

private lemma up_down {n : ℕ} (ho : ¬ 2 ∣ n) : a003961 (a064989 n) = n := by
  induction n using Nat.recOnMul with
  | zero => simp at ho
  | one => simp [a064989, a003961]
  | prime p hp =>
    have hne : p ≠ 2 := by rintro rfl; exact ho dvd_rfl
    have hq : (pp p).Prime := by simpa [pp, hne] using Nat.prime_nth_prime (Nat.count Nat.Prime p - 1)
    have hidx : Nat.count Nat.Prime p ≠ 0 := by
      intro h
      have he := Nat.nth_count hp
      rw [h, Nat.nth_prime_zero_eq_two] at he
      exact hne he.symm
    calc
      a003961 (a064989 p) = sp (pp p) := by simp [a064989, a003961, hp.factorization, hq.factorization]
      _ = p := by
        simp only [sp, pp, if_neg hne, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
        rw [show Nat.count Nat.Prime p - 1 + 1 = Nat.count Nat.Prime p by omega, Nat.nth_count hp]
  | mul a b ia ib =>
    have h0 : a*b ≠ 0 := by intro h; apply ho; rw [h]; exact dvd_zero _
    have hd : a064989 (a*b) = a064989 a * a064989 b :=
      shift_mul pp (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    rw [hd, show a003961 (a064989 a * a064989 b) = a003961 (a064989 a) * a003961 (a064989 b) from
      shift_mul sp (down_pos _).ne' (down_pos _).ne', ia (fun h => ho (h.mul_right b)), ib (fun h => ho (h.mul_left a))]

private lemma inverse (m : ℕ) (hm : 0 < m) :
    0 < a245605 m ∧ a245606 (a245605 m) = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m; simp [a245605, a245606]
    have h0 : m ≠ 0 := by omega
    by_cases he : m % 2 = 0
    · have hd := down_le (n := m-1) (by omega)
      obtain ⟨ht, hrec⟩ := ih (a064989 (m-1)) (by omega) (down_pos _)
      rw [a245605.eq_def m, if_neg h0, if_neg h1, if_pos he]
      constructor
      · omega
      · rw [a245606.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [show (2 * a245605 (a064989 (m - 1))) / 2 = a245605 (a064989 (m - 1)) by omega, hrec,
            up_down (n := m-1) (by omega)]
        omega
    · have hid := up_down (n := m) (by omega)
      have hd := down_le h0
      have hdpos := down_pos m
      have hd2 : 1 < a064989 m := by
        by_contra! h
        rw [show a064989 m = 1 by omega] at hid
        simp [a003961] at hid
        omega
      obtain ⟨ht,hrec⟩ := ih (a064989 m - 1) (by omega) (by omega)
      rw [a245605.eq_def m, if_neg h0, if_neg h1, if_neg he]
      constructor
      · omega
      · rw [a245606.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show (1 + 2 * a245605 (a064989 m - 1)) / 2 = a245605 (a064989 m - 1) by omega,
            hrec, show 1 + (a064989 m - 1) = a064989 m by omega]
        exact hid

private lemma even_inverse (y : ℕ) : a245608 (a245607 y) = y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [a245608, a245607, a245605, a245606]
  · have he : 2 * (a245605 (2*y) / 2) = a245605 (2*y) := by
      rw [a245605.eq_def (2*y), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      omega
    unfold a245608 a245607
    rw [he, (inverse _ (by omega)).2]
    omega

theorem result (k : ℕ) (h : a245705 k = k ∧ a245706 k = k) : a245608 k = a245708 k := by
  calc a245608 k = a245608 (a245607 (a245708 k)) := congrArg a245608 h.1.symm
       _ = a245708 k := even_inverse _

end A245709Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main := A245709Proof.result
