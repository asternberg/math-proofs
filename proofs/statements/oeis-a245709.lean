import Mathlib

/-!
# A245709: Fixed points of A245705 and A245706.

Source: https://oeis.org/A245709
Credit: @gaudinfrederic

A245709 is defined in the OEIS as the fixed points of A245705 and A245706,
two permutations of ℕ built from the prime-index shifts A003961 (shift up) and
A064989 (shift down) and their mutual inverses A245605, A245606:

* A245605: `a(1) = 1`, `a(2n) = 2*a(A064989(2n-1))`, `a(2n-1) = 1 + 2*a(A064989(2n-1)-1)`;
* A245606: `a(1) = 1`, `a(2n) = 1 + A003961(a(n))`, `a(2n+1) = A003961(1 + a(n))`;
* A245607(n) = A245605(2n)/2,   A245608(n) = A245606(2n)/2;
* A245707(n) = (1 + A245605(2n-1))/2,   A245708(n) = (1 + A245606(2n-1))/2;
* A245705 = A245607 ∘ A245708 and A245706 = A245707 ∘ A245608.

The OEIS comment records: "Contains also all such numbers k that
A245608(k) = A245708(k), because that condition implies that
A245607(A245708(k)) = k = A245707(A245608(k)). Conjecture: contains no numbers
outside of that set, that is, for all n, A245608(a(n)) = A245708(a(n))."

We state the conjecture as: for every k, if k is a fixed point of both A245705
and A245706, then A245608(k) = A245708(k).
-/

namespace OMA.S_oeis_a245709

/-- `sp p` = successor of `p` in prime-index: `p_k ↦ p_{k+1}` where `k = Nat.count Nat.Prime p`. -/
noncomputable def sp (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
/-- `pp` = predecessor of `p` in prime-index: `pp 2 = 1`, `pp p_k = p_{k-1}`. -/
noncomputable def pp (p : ℕ) : ℕ := if p = 2 then 1 else Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)

/-- OEIS A003961: completely multiplicative, primes shifted one index up. -/
noncomputable def a003961 (n : ℕ) : ℕ := n.factorization.prod fun p e => sp p ^ e
/-- OEIS A064989: multiplicative, `a(2^e) = 1`, odd primes shifted one index down. -/
noncomputable def a064989 (n : ℕ) : ℕ := n.factorization.prod fun p e => pp p ^ e

/-- OEIS A245605. -/
noncomputable def a245605 (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m = 1 then 1
  else if m % 2 = 0 then 2 * a245605 (a064989 (m - 1))
  else 1 + 2 * a245605 (a064989 m - 1)
termination_by m
decreasing_by
  all_goals
    have hb : ∀ k : ℕ, 1 ≤ k → a064989 k ≤ k := by
      intro k hk
      unfold a064989
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)]
      apply Finset.prod_le_prod'
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hle : pp p ≤ p := by
        unfold pp
        by_cases h2 : p = 2
        · rw [if_pos h2]; exact hpp.pos
        · rw [if_neg h2]
          calc Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
              ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
                (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (Nat.sub_le _ _)
            _ = p := Nat.nth_count hpp
      exact Nat.pow_le_pow_left hle _
  · have h' := hb (m - 1) (by omega); omega
  · have h' := hb m (by omega); omega

/-- OEIS A245606. -/
noncomputable def a245606 (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m = 1 then 1
  else if m % 2 = 0 then 1 + a003961 (a245606 (m / 2))
  else a003961 (1 + a245606 (m / 2))
termination_by m
decreasing_by all_goals omega

/-- OEIS A245607(n) = A245605(2n)/2. -/
noncomputable def a245607 (n : ℕ) : ℕ := a245605 (2 * n) / 2
/-- OEIS A245608(n) = A245606(2n)/2. -/
noncomputable def a245608 (n : ℕ) : ℕ := a245606 (2 * n) / 2
/-- OEIS A245707(n) = (1 + A245605(2n-1))/2. -/
noncomputable def a245707 (n : ℕ) : ℕ := (1 + a245605 (2 * n - 1)) / 2
/-- OEIS A245708(n) = (1 + A245606(2n-1))/2. -/
noncomputable def a245708 (n : ℕ) : ℕ := (1 + a245606 (2 * n - 1)) / 2
/-- OEIS A245705 = A245607 ∘ A245708. -/
noncomputable def a245705 (k : ℕ) : ℕ := a245607 (a245708 k)
/-- OEIS A245706 = A245707 ∘ A245608. -/
noncomputable def a245706 (k : ℕ) : ℕ := a245707 (a245608 k)

theorem main : ∀ k : ℕ, (a245705 k = k ∧ a245706 k = k) → a245608 k = a245708 k := by
  sorry

end OMA.S_oeis_a245709
