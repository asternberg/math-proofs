import OMAStatements.S_oeis_a090496
import Mathlib

/-!
The witness prime 157 has two irregular indices, 62 and 110, as recorded by
Bernd Kellner in arXiv:math/0410297. The indices 4789 and 8557 yield the
same prime quotient in different residue classes modulo 157 * 78.
We certify its gcd with the Bernoulli numerator by Faulhaber's formula and
von Staudt–Clausen, reducing the four divisibility checks to power sums modulo
prime squares. The binary modular power implementation is adapted from
Left to Solve's proof for OEIS A114785, reduction step R1.H1.
-/
open Finset
namespace BernCertificate
variable {p : ℕ} [hp : Fact p.Prime]
private abbrev V (p : ℕ) [Fact p.Prime] := Rat.padicValuation p

private lemma val_nat_le (a : ℕ) : V p (a : ℚ) ≤ 1 := by
  simpa only [← Rat.padicValuation_cast, Int.cast_natCast] using Int.padicValuation_le_one p (a : ℤ)

private lemma val_nat_unit {a : ℕ} (h : ¬ p ∣ a) : V p (a : ℚ) = 1 := by
  have h' : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast h
  simpa only [← Rat.padicValuation_cast, Int.cast_natCast] using Int.padicValuation_eq_one_iff.mpr h'

private lemma val_prime_lt : V p (p : ℚ) < 1 := by
  simpa only [← Rat.padicValuation_cast, Int.cast_natCast] using
    (Int.padicValuation_lt_one_iff (p := p) (x := (p : ℤ))).2 dvd_rfl

private lemma val_num {x : ℚ} : V p x < 1 ↔ p ∣ x.num.natAbs := by
  by_cases h : p ∣ x.den
  · have h1 : ¬ V p x ≤ 1 := by simpa [Rat.padicValuation_le_one_iff] using h
    have h2 : ¬ p ∣ x.num.natAbs := fun h' =>
      Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt h' h x.reduced
    simp only [h2, iff_false]; exact fun hx => h1 hx.le
  · have hu := val_nat_unit h
    nth_rw 1 [← x.num_div_den]
    rw [map_div₀, hu, div_one, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff,
      ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

private lemma val_bernoulli_mul (i : ℕ) (hodd : p ≠ 2) : V p ((p : ℚ) * bernoulli i) ≤ 1 := by
  rcases Nat.even_or_odd i with ⟨k,rfl⟩ | h
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [← two_mul] at *
    rw [show (p : ℚ) * bernoulli (2*k) =
      p*z - ∑ q ∈ range (2*k+2) with q.Prime ∧ (q-1) ∣ 2*k, (p : ℚ)/q by
        rw [hz, mul_add, mul_sum]; simp; ring]
    apply (V p).map_sub_le
    · apply (map_mul _ _ _).trans_le
      exact mul_le_one' (val_nat_le _) (by simpa only [Rat.padicValuation_cast] using Int.padicValuation_le_one p z)
    · apply (V p).map_sum_le
      intro q hq
      by_cases heq : p=q
      · subst q; simp [Nat.cast_ne_zero.mpr hp.out.ne_zero]
      · have hnd : ¬ p ∣ q := by
          have hprime := (Finset.mem_filter.mp hq).2.1
          exact fun h => heq (Nat.prime_dvd_prime_iff_eq hp.out hprime |>.1 h)
        rw [map_div₀, val_nat_unit hnd, div_one]
        exact val_nat_le _
  · by_cases he : i=1
    · subst i; rw [bernoulli_one]
      have h2 : ¬ p ∣ 2 := fun hh => hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hh)
      have hv : V p (2 : ℚ) = 1 := val_nat_unit h2
      rw [map_mul, map_div₀, (V p).map_neg, map_one, hv, div_one, mul_one]
      exact val_nat_le (p:=p) p
    · rw [bernoulli_eq_zero_of_odd h (by rcases h with ⟨s,hs⟩; omega), mul_zero, map_zero]
      exact zero_le

private lemma val_error {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hodd : p ≠ 2)
    (hu : ¬ p ∣ m+1) :
    V p (((∑ v ∈ range p, (v : ℚ)^m) / p - bernoulli m) / p) ≤ 1 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right,
      show m+1-m = 1 by omega]
  push_cast
  have hm0 : (m : ℚ)+1 ≠ 0 := by positivity
  rw [show ((∑ i ∈ range m, bernoulli i * ((m+1).choose i) * (p:ℚ)^(m+1-i) / (m+1)) +
      bernoulli m * ((m : ℚ)+1) * p^1 / (m+1 : ℚ)) / p - bernoulli m =
      (∑ i ∈ range m, bernoulli i * ((m+1).choose i) * (p:ℚ)^(m+1-i) / (m+1)) / p by field_simp <;> ring]
  rw [Finset.sum_div, Finset.sum_div]
  apply (V p).map_sum_le
  intro i hi
  have hil := Finset.mem_range.mp hi
  by_cases heq : i+1=m
  · have hio : Odd i := by rcases hm with ⟨j,hj⟩; rw [Nat.odd_iff]; omega
    rw [bernoulli_eq_zero_of_odd hio (by omega)]; simp
  · have e : m+1-i = 1+(m-2-i)+2 := by omega
    rw [e, pow_add, pow_add, pow_one]
    rw [show bernoulli i * ↑((m + 1).choose i) * ((p : ℚ) * p^(m-2-i) * p^2) /
      ((m:ℚ)+1) / p / p = ((p : ℚ)*bernoulli i) * ↑((m+1).choose i) * p^(m-2-i) / ((m:ℚ)+1) by field_simp <;> ring]
    have hunn : V p ((m:ℚ)+1) = 1 := by exact_mod_cast val_nat_unit hu
    rw [map_div₀, hunn, div_one, map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' (val_bernoulli_mul i hodd) (val_nat_le _)) (pow_le_one' (val_nat_le _) _)

private lemma lt_iff_of_small_sub {x y : ℚ} (h : V p (x-y) < 1) :
    V p x < 1 ↔ V p y < 1 := by
  constructor
  · intro hx
    have h' : V p (y-x) < 1 := by rw [← neg_sub x y, (V p).map_neg]; exact h
    calc V p y = V p ((y-x)+x) := by ring_nf
         _ ≤ max (V p (y-x)) (V p x) := (V p).map_add _ _
         _ < 1 := max_lt h' hx
  · intro hy
    calc V p x = V p ((x-y)+y) := by ring_nf
         _ ≤ max (V p (x-y)) (V p y) := (V p).map_add _ _
         _ < 1 := max_lt h hy

private def S (p m : ℕ) := ∑ i ∈ range p, i^m

private lemma cert {m : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hodd : p ≠ 2)
    (hu : ¬ p ∣ m+1) (hu' : ¬ p ∣ m) (hS : p ∣ S p m) :
    p ∣ (bernoulli m / m).num.natAbs ↔ p^2 ∣ S p m := by
  obtain ⟨j,hj⟩ := hS
  have hp0 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum : (∑ i ∈ range p, (i:ℚ)^m) / p = (j:ℚ) := by
    rw [div_eq_iff hp0]; rw [mul_comm]; exact_mod_cast hj
  have h := val_error hm hm4 hodd hu
  rw [hsum] at h
  have hsmall : V p ((j:ℚ)-bernoulli m) < 1 := by
    calc V p ((j:ℚ)-bernoulli m) = V p (((j:ℚ)-bernoulli m)/p*p) := by rw [div_mul_cancel₀ _ hp0]
         _ = _ := map_mul _ _ _
         _ < 1 := by
           calc _ ≤ 1 * V p (p:ℚ) := by gcongr
                _ < 1 := by simpa only [one_mul] using (val_prime_lt (p:=p))
  rw [← val_num, map_div₀, val_nat_unit hu', div_one, ← lt_iff_of_small_sub hsmall,
      ← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff,
      Int.natCast_dvd_natCast, hj, pow_two]
  exact (Nat.mul_dvd_mul_iff_left hp.out.pos).symm

-- Adapted from the modular-exponentiation checker in OEIS A114785, step R1.H1.
private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private lemma S_mod (p m : ℕ) :
    S p m % p^2 = (∑ i ∈ range p, powMod i (p^2) m) % p^2 := by
  unfold S
  apply Nat.ModEq.sum
  intro i _
  simp [powMod_eq, Nat.ModEq]

private lemma tested {p m r : ℕ} [Fact p.Prime] (hm : Even m) (hm4 : 4 ≤ m) (hodd : p ≠ 2)
    (hu : ¬ p ∣ m+1) (hu' : ¬ p ∣ m)
    (hval : (∑ i ∈ range p, powMod i (p^2) m) % p^2 = r)
    (hr : p ∣ r) : (p ∣ (bernoulli m / m).num.natAbs ↔ r = 0) := by
  have he := (S_mod p m).trans hval
  have hd : p ∣ S p m := by
    have h1 : p ∣ S p m % (p^2) := he ▸ hr
    rwa [Nat.dvd_mod_iff (dvd_pow_self p (by decide : 2 ≠ 0))] at h1
  rw [cert hm hm4 hodd hu hu' hd, Nat.dvd_iff_mod_eq_zero, he]

private lemma gcd_pair {x a b : ℕ} (hb : b.Prime) (ha : a ∣ x) (hne : ¬ b ∣ x) :
    Nat.gcd x (a*b) = a := by
  obtain ⟨v,rfl⟩ := ha
  rw [Nat.gcd_mul_left, (hb.coprime_iff_not_dvd.2 (fun h => hne (h.mul_left a))).symm.gcd_eq_one, mul_one]

private lemma q_of_factors {n m p b : ℕ} (hm : 2*n=m) (hm' : m-1=p*b) (hb : b.Prime)
    (hp : p ∣ (bernoulli m / (m:ℚ)).num.natAbs)
    (hnb : ¬ b ∣ (bernoulli m / (m:ℚ)).num.natAbs) : OMA.S_oeis_a090496.q n = p := by
  have hcast : (2:ℚ) * n = m := by exact_mod_cast hm
  unfold OMA.S_oeis_a090496.q OMA.S_oeis_a090496.N1
  rw [hm, hcast, hm']
  exact gcd_pair hb hp hnb

set_option maxRecDepth 8192 in
private theorem sum157_9578 :
    (∑ i ∈ range 157, powMod i (157^2) 9578) % 157^2 = 0 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem sum61_9578 :
    (∑ i ∈ range 61, powMod i (61^2) 9578) % 61^2 = 1464 := by decide +kernel

set_option maxRecDepth 8192 in
private lemma value1 : OMA.S_oeis_a090496.q 4789 = 157 := by
  haveI : Fact (Nat.Prime 157) := ⟨by decide +kernel⟩
  haveI : Fact (Nat.Prime 61) := ⟨by decide +kernel⟩
  apply q_of_factors (m:=9578) (b:=61) (by decide) (by decide) (by decide +kernel)
  · exact (tested (p:=157) (m:=9578) (r:=0) (by decide) (by decide) (by decide) (by decide) (by decide) sum157_9578 (by decide)).2 rfl
  · intro h
    have := (tested (p:=61) (m:=9578) (r:=1464) (by decide) (by decide) (by decide) (by decide) (by decide) sum61_9578 (by decide)).1 h
    omega

set_option maxRecDepth 8192 in
private theorem sum157_17114 :
    (∑ i ∈ range 157, powMod i (157^2) 17114) % 157^2 = 0 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem sum109_17114 :
    (∑ i ∈ range 109, powMod i (109^2) 17114) % 109^2 = 6758 := by decide +kernel

set_option maxRecDepth 8192 in
private lemma value2 : OMA.S_oeis_a090496.q 8557 = 157 := by
  haveI : Fact (Nat.Prime 157) := ⟨by decide +kernel⟩
  haveI : Fact (Nat.Prime 109) := ⟨by decide +kernel⟩
  apply q_of_factors (m:=17114) (b:=109) (by decide) (by decide) (by decide +kernel)
  · exact (tested (p:=157) (m:=17114) (r:=0) (by decide) (by decide) (by decide) (by decide) (by decide) sum157_17114 (by decide)).2 rfl
  · intro h
    have := (tested (p:=109) (m:=17114) (r:=6758) (by decide) (by decide) (by decide) (by decide) (by decide) sum109_17114 (by decide)).1 h
    omega

end BernCertificate

open BernCertificate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090496.main) := by
  intro hc
  obtain ⟨base, h⟩ := hc 157 (by decide)
  obtain ⟨a,ha⟩ := h 4789 value1
  obtain ⟨b,hb⟩ := h 8557 value2
  norm_num at ha hb
  omega
