import OMAReductions.R_oeis_a084318_R1
import Mathlib

/-! For the initial values 1–100, we certify each orbit transition by a prime factorization.
The long trajectory starting at 91 uses values from the A084319 b-file.
The elliptic certificate verifier is reused from the unfinished A38771 reduction at
`proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean` and its credited Hex ECPP sources.
The Lucas certificate verifier below is adapted from the unfinished A114785 reduction
`proofs/oeis-a114785.R1.H1.lean` by @i-kacba (commit cd47f53da0).
-/

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

namespace A084318Orbit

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

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)


private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime29 : Nat.Prime 29 := by norm_num

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime37 : Nat.Prime 37 := by norm_num

private theorem prime41 : Nat.Prime 41 := by norm_num

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime53 : Nat.Prime 53 := by norm_num

private theorem prime59 : Nat.Prime 59 := by norm_num

private theorem prime61 : Nat.Prime 61 := by norm_num

private theorem prime67 : Nat.Prime 67 := by norm_num

private theorem prime71 : Nat.Prime 71 := by norm_num

private theorem prime73 : Nat.Prime 73 := by norm_num

private theorem prime79 : Nat.Prime 79 := by norm_num

private theorem prime83 : Nat.Prime 83 := by norm_num

private theorem prime89 : Nat.Prime 89 := by norm_num

private theorem prime97 : Nat.Prime 97 := by norm_num

private theorem prime101 : Nat.Prime 101 := by norm_num

private theorem prime103 : Nat.Prime 103 := by norm_num

private theorem prime107 : Nat.Prime 107 := by norm_num

private theorem prime109 : Nat.Prime 109 := by norm_num

private theorem prime113 : Nat.Prime 113 := by norm_num

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem prime131 : Nat.Prime 131 := by norm_num

private theorem prime137 : Nat.Prime 137 := by norm_num

private theorem prime139 : Nat.Prime 139 := by norm_num

private theorem prime149 : Nat.Prime 149 := by norm_num

private theorem prime151 : Nat.Prime 151 := by norm_num

private theorem prime157 : Nat.Prime 157 := by norm_num

private theorem prime163 : Nat.Prime 163 := by norm_num

private theorem prime167 : Nat.Prime 167 := by norm_num

private theorem prime173 : Nat.Prime 173 := by norm_num

private theorem prime179 : Nat.Prime 179 := by norm_num

private theorem prime181 : Nat.Prime 181 := by norm_num

private theorem prime191 : Nat.Prime 191 := by norm_num

private theorem prime193 : Nat.Prime 193 := by norm_num

private theorem prime197 : Nat.Prime 197 := by norm_num

private theorem prime199 : Nat.Prime 199 := by norm_num

private theorem prime211 : Nat.Prime 211 := by norm_num

private theorem prime223 : Nat.Prime 223 := by norm_num

private theorem prime227 : Nat.Prime 227 := by norm_num

private theorem prime229 : Nat.Prime 229 := by norm_num

private theorem prime233 : Nat.Prime 233 := by norm_num

private theorem prime239 : Nat.Prime 239 := by norm_num

private theorem prime241 : Nat.Prime 241 := by norm_num

private theorem prime251 : Nat.Prime 251 := by norm_num

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem prime263 : Nat.Prime 263 := by norm_num

private theorem prime269 : Nat.Prime 269 := by norm_num

private theorem prime271 : Nat.Prime 271 := by norm_num

private theorem prime277 : Nat.Prime 277 := by norm_num

private theorem prime281 : Nat.Prime 281 := by norm_num

private theorem prime283 : Nat.Prime 283 := by norm_num

private theorem prime293 : Nat.Prime 293 := by norm_num

private theorem prime307 : Nat.Prime 307 := by norm_num

private theorem prime311 : Nat.Prime 311 := by norm_num

private theorem prime313 : Nat.Prime 313 := by norm_num

private theorem prime317 : Nat.Prime 317 := by norm_num

private theorem prime331 : Nat.Prime 331 := by norm_num

private theorem prime347 : Nat.Prime 347 := by norm_num

private theorem prime349 : Nat.Prime 349 := by norm_num

private theorem prime359 : Nat.Prime 359 := by norm_num

private theorem prime367 : Nat.Prime 367 := by norm_num

private theorem prime373 : Nat.Prime 373 := by norm_num

private theorem prime379 : Nat.Prime 379 := by norm_num

private theorem prime383 : Nat.Prime 383 := by norm_num

private theorem prime389 : Nat.Prime 389 := by norm_num

private theorem prime397 : Nat.Prime 397 := by norm_num

private theorem prime401 : Nat.Prime 401 := by norm_num

private theorem prime419 : Nat.Prime 419 := by norm_num

private theorem prime421 : Nat.Prime 421 := by norm_num

private theorem prime431 : Nat.Prime 431 := by norm_num

private theorem prime433 : Nat.Prime 433 := by norm_num

private theorem prime443 : Nat.Prime 443 := by norm_num

private theorem prime449 : Nat.Prime 449 := by norm_num

private theorem prime457 : Nat.Prime 457 := by norm_num

private theorem prime461 : Nat.Prime 461 := by norm_num

private theorem prime463 : Nat.Prime 463 := by norm_num

private theorem prime479 : Nat.Prime 479 := by norm_num

private theorem prime487 : Nat.Prime 487 := by norm_num

private theorem prime503 : Nat.Prime 503 := by norm_num

private theorem prime509 : Nat.Prime 509 := by norm_num

private theorem prime521 : Nat.Prime 521 := by norm_num

private theorem prime523 : Nat.Prime 523 := by norm_num

private theorem prime541 : Nat.Prime 541 := by norm_num

private theorem prime547 : Nat.Prime 547 := by norm_num

private theorem prime557 : Nat.Prime 557 := by norm_num

private theorem prime571 : Nat.Prime 571 := by norm_num

private theorem prime577 : Nat.Prime 577 := by norm_num

private theorem prime601 : Nat.Prime 601 := by norm_num

private theorem prime617 : Nat.Prime 617 := by norm_num

private theorem prime641 : Nat.Prime 641 := by norm_num

private theorem prime653 : Nat.Prime 653 := by norm_num

private theorem prime659 : Nat.Prime 659 := by norm_num

private theorem prime661 : Nat.Prime 661 := by norm_num

private theorem prime709 : Nat.Prime 709 := by norm_num

private theorem prime719 : Nat.Prime 719 := by norm_num

private theorem prime739 : Nat.Prime 739 := by norm_num

private theorem prime769 : Nat.Prime 769 := by norm_num

private theorem prime773 : Nat.Prime 773 := by norm_num

private theorem prime797 : Nat.Prime 797 := by norm_num

private theorem prime809 : Nat.Prime 809 := by norm_num

private theorem prime827 : Nat.Prime 827 := by norm_num

private theorem prime853 : Nat.Prime 853 := by norm_num

private theorem prime857 : Nat.Prime 857 := by norm_num

private theorem prime911 : Nat.Prime 911 := by norm_num

private theorem prime919 : Nat.Prime 919 := by norm_num

private theorem prime971 : Nat.Prime 971 := by norm_num

private theorem prime977 : Nat.Prime 977 := by norm_num

private theorem prime1009 : Nat.Prime 1009 := by
  apply check_sound (c := ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩) (verified := [2, 3, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
  · decide +kernel

private theorem prime1031 : Nat.Prime 1031 := by
  apply check_sound (c := ⟨1031, 14, [2, 5, 103]⟩) (verified := [2, 5, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime103
  · decide +kernel

private theorem prime1033 : Nat.Prime 1033 := by
  apply check_sound (c := ⟨1033, 5, [2, 2, 2, 3, 43]⟩) (verified := [2, 3, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
  · decide +kernel

private theorem prime1039 : Nat.Prime 1039 := by
  apply check_sound (c := ⟨1039, 3, [2, 3, 173]⟩) (verified := [2, 3, 173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime173
  · decide +kernel

private theorem prime1063 : Nat.Prime 1063 := by
  apply check_sound (c := ⟨1063, 3, [2, 3, 3, 59]⟩) (verified := [2, 3, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime59
  · decide +kernel

private theorem prime1069 : Nat.Prime 1069 := by
  apply check_sound (c := ⟨1069, 6, [2, 2, 3, 89]⟩) (verified := [2, 3, 89])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime89
  · decide +kernel

private theorem prime1087 : Nat.Prime 1087 := by
  apply check_sound (c := ⟨1087, 3, [2, 3, 181]⟩) (verified := [2, 3, 181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime181
  · decide +kernel

private theorem prime1091 : Nat.Prime 1091 := by
  apply check_sound (c := ⟨1091, 2, [2, 5, 109]⟩) (verified := [2, 5, 109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime109
  · decide +kernel

private theorem prime1129 : Nat.Prime 1129 := by
  apply check_sound (c := ⟨1129, 11, [2, 2, 2, 3, 47]⟩) (verified := [2, 3, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
  · decide +kernel

private theorem prime1229 : Nat.Prime 1229 := by
  apply check_sound (c := ⟨1229, 2, [2, 2, 307]⟩) (verified := [2, 307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime307
  · decide +kernel

private theorem prime1237 : Nat.Prime 1237 := by
  apply check_sound (c := ⟨1237, 2, [2, 2, 3, 103]⟩) (verified := [2, 3, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime103
  · decide +kernel

private theorem prime1259 : Nat.Prime 1259 := by
  apply check_sound (c := ⟨1259, 2, [2, 17, 37]⟩) (verified := [2, 17, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime37
  · decide +kernel

private theorem prime1279 : Nat.Prime 1279 := by
  apply check_sound (c := ⟨1279, 3, [2, 3, 3, 71]⟩) (verified := [2, 3, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime71
  · decide +kernel

private theorem prime1283 : Nat.Prime 1283 := by
  apply check_sound (c := ⟨1283, 2, [2, 641]⟩) (verified := [2, 641])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime641
  · decide +kernel

private theorem prime1291 : Nat.Prime 1291 := by
  apply check_sound (c := ⟨1291, 2, [2, 3, 5, 43]⟩) (verified := [2, 3, 5, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime43
  · decide +kernel

private theorem prime1307 : Nat.Prime 1307 := by
  apply check_sound (c := ⟨1307, 2, [2, 653]⟩) (verified := [2, 653])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime653
  · decide +kernel

private theorem prime1319 : Nat.Prime 1319 := by
  apply check_sound (c := ⟨1319, 13, [2, 659]⟩) (verified := [2, 659])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime659
  · decide +kernel

private theorem prime1361 : Nat.Prime 1361 := by
  apply check_sound (c := ⟨1361, 3, [2, 2, 2, 2, 5, 17]⟩) (verified := [2, 5, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
  · decide +kernel

private theorem prime1409 : Nat.Prime 1409 := by
  apply check_sound (c := ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩) (verified := [2, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime11
  · decide +kernel

private theorem prime1423 : Nat.Prime 1423 := by
  apply check_sound (c := ⟨1423, 3, [2, 3, 3, 79]⟩) (verified := [2, 3, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime79
  · decide +kernel

private theorem prime1427 : Nat.Prime 1427 := by
  apply check_sound (c := ⟨1427, 2, [2, 23, 31]⟩) (verified := [2, 23, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime31
  · decide +kernel

private theorem prime1429 : Nat.Prime 1429 := by
  apply check_sound (c := ⟨1429, 6, [2, 2, 3, 7, 17]⟩) (verified := [2, 3, 7, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime17
  · decide +kernel

private theorem prime1433 : Nat.Prime 1433 := by
  apply check_sound (c := ⟨1433, 3, [2, 2, 2, 179]⟩) (verified := [2, 179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime179
  · decide +kernel

private theorem prime1439 : Nat.Prime 1439 := by
  apply check_sound (c := ⟨1439, 7, [2, 719]⟩) (verified := [2, 719])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime719
  · decide +kernel

private theorem prime1447 : Nat.Prime 1447 := by
  apply check_sound (c := ⟨1447, 3, [2, 3, 241]⟩) (verified := [2, 3, 241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime241
  · decide +kernel

private theorem prime1459 : Nat.Prime 1459 := by
  apply check_sound (c := ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩) (verified := [2, 3])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime3
  · decide +kernel

private theorem prime1481 : Nat.Prime 1481 := by
  apply check_sound (c := ⟨1481, 3, [2, 2, 2, 5, 37]⟩) (verified := [2, 5, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime37
  · decide +kernel

private theorem prime1583 : Nat.Prime 1583 := by
  apply check_sound (c := ⟨1583, 5, [2, 7, 113]⟩) (verified := [2, 7, 113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime113
  · decide +kernel

private theorem prime1597 : Nat.Prime 1597 := by
  apply check_sound (c := ⟨1597, 11, [2, 2, 3, 7, 19]⟩) (verified := [2, 3, 7, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
  · decide +kernel

private theorem prime1601 : Nat.Prime 1601 := by
  apply check_sound (c := ⟨1601, 3, [2, 2, 2, 2, 2, 2, 5, 5]⟩) (verified := [2, 5])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime5
  · decide +kernel

private theorem prime1607 : Nat.Prime 1607 := by
  apply check_sound (c := ⟨1607, 5, [2, 11, 73]⟩) (verified := [2, 11, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime73
  · decide +kernel

private theorem prime1663 : Nat.Prime 1663 := by
  apply check_sound (c := ⟨1663, 3, [2, 3, 277]⟩) (verified := [2, 3, 277])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime277
  · decide +kernel

private theorem prime1667 : Nat.Prime 1667 := by
  apply check_sound (c := ⟨1667, 2, [2, 7, 7, 17]⟩) (verified := [2, 7, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime17
  · decide +kernel

private theorem prime1669 : Nat.Prime 1669 := by
  apply check_sound (c := ⟨1669, 2, [2, 2, 3, 139]⟩) (verified := [2, 3, 139])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime139
  · decide +kernel

private theorem prime1733 : Nat.Prime 1733 := by
  apply check_sound (c := ⟨1733, 2, [2, 2, 433]⟩) (verified := [2, 433])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime433
  · decide +kernel

private theorem prime1823 : Nat.Prime 1823 := by
  apply check_sound (c := ⟨1823, 5, [2, 911]⟩) (verified := [2, 911])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime911
  · decide +kernel

private theorem prime1831 : Nat.Prime 1831 := by
  apply check_sound (c := ⟨1831, 3, [2, 3, 5, 61]⟩) (verified := [2, 3, 5, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime61
  · decide +kernel

private theorem prime1877 : Nat.Prime 1877 := by
  apply check_sound (c := ⟨1877, 2, [2, 2, 7, 67]⟩) (verified := [2, 7, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime67
  · decide +kernel

private theorem prime1879 : Nat.Prime 1879 := by
  apply check_sound (c := ⟨1879, 6, [2, 3, 313]⟩) (verified := [2, 3, 313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime313
  · decide +kernel

private theorem prime1933 : Nat.Prime 1933 := by
  apply check_sound (c := ⟨1933, 5, [2, 2, 3, 7, 23]⟩) (verified := [2, 3, 7, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime23
  · decide +kernel

private theorem prime2063 : Nat.Prime 2063 := by
  apply check_sound (c := ⟨2063, 5, [2, 1031]⟩) (verified := [2, 1031])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1031
  · decide +kernel

private theorem prime2069 : Nat.Prime 2069 := by
  apply check_sound (c := ⟨2069, 2, [2, 2, 11, 47]⟩) (verified := [2, 11, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime47
  · decide +kernel

private theorem prime2083 : Nat.Prime 2083 := by
  apply check_sound (c := ⟨2083, 2, [2, 3, 347]⟩) (verified := [2, 3, 347])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime347
  · decide +kernel

private theorem prime2129 : Nat.Prime 2129 := by
  apply check_sound (c := ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩) (verified := [2, 7, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime19
  · decide +kernel

private theorem prime2153 : Nat.Prime 2153 := by
  apply check_sound (c := ⟨2153, 3, [2, 2, 2, 269]⟩) (verified := [2, 269])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime269
  · decide +kernel

private theorem prime2309 : Nat.Prime 2309 := by
  apply check_sound (c := ⟨2309, 2, [2, 2, 577]⟩) (verified := [2, 577])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime577
  · decide +kernel

private theorem prime2311 : Nat.Prime 2311 := by
  apply check_sound (c := ⟨2311, 3, [2, 3, 5, 7, 11]⟩) (verified := [2, 3, 5, 7, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime11
  · decide +kernel

private theorem prime2333 : Nat.Prime 2333 := by
  apply check_sound (c := ⟨2333, 2, [2, 2, 11, 53]⟩) (verified := [2, 11, 53])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime53
  · decide +kernel

private theorem prime2377 : Nat.Prime 2377 := by
  apply check_sound (c := ⟨2377, 5, [2, 2, 2, 3, 3, 3, 11]⟩) (verified := [2, 3, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
  · decide +kernel

private theorem prime2383 : Nat.Prime 2383 := by
  apply check_sound (c := ⟨2383, 5, [2, 3, 397]⟩) (verified := [2, 3, 397])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime397
  · decide +kernel

private theorem prime2393 : Nat.Prime 2393 := by
  apply check_sound (c := ⟨2393, 3, [2, 2, 2, 13, 23]⟩) (verified := [2, 13, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime23
  · decide +kernel

private theorem prime2417 : Nat.Prime 2417 := by
  apply check_sound (c := ⟨2417, 3, [2, 2, 2, 2, 151]⟩) (verified := [2, 151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime151
  · decide +kernel

private theorem prime2441 : Nat.Prime 2441 := by
  apply check_sound (c := ⟨2441, 6, [2, 2, 2, 5, 61]⟩) (verified := [2, 5, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime61
  · decide +kernel

private theorem prime2617 : Nat.Prime 2617 := by
  apply check_sound (c := ⟨2617, 5, [2, 2, 2, 3, 109]⟩) (verified := [2, 3, 109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime109
  · decide +kernel

private theorem prime2647 : Nat.Prime 2647 := by
  apply check_sound (c := ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩) (verified := [2, 3, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
  · decide +kernel

private theorem prime2699 : Nat.Prime 2699 := by
  apply check_sound (c := ⟨2699, 2, [2, 19, 71]⟩) (verified := [2, 19, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime71
  · decide +kernel

private theorem prime2741 : Nat.Prime 2741 := by
  apply check_sound (c := ⟨2741, 2, [2, 2, 5, 137]⟩) (verified := [2, 5, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime137
  · decide +kernel

private theorem prime2753 : Nat.Prime 2753 := by
  apply check_sound (c := ⟨2753, 3, [2, 2, 2, 2, 2, 2, 43]⟩) (verified := [2, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime43
  · decide +kernel

private theorem prime2767 : Nat.Prime 2767 := by
  apply check_sound (c := ⟨2767, 3, [2, 3, 461]⟩) (verified := [2, 3, 461])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime461
  · decide +kernel

private theorem prime2971 : Nat.Prime 2971 := by
  apply check_sound (c := ⟨2971, 10, [2, 3, 3, 3, 5, 11]⟩) (verified := [2, 3, 5, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
  · decide +kernel

private theorem prime3049 : Nat.Prime 3049 := by
  apply check_sound (c := ⟨3049, 11, [2, 2, 2, 3, 127]⟩) (verified := [2, 3, 127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime127
  · decide +kernel

private theorem prime3121 : Nat.Prime 3121 := by
  apply check_sound (c := ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩) (verified := [2, 3, 5, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
  · decide +kernel

private theorem prime3137 : Nat.Prime 3137 := by
  apply check_sound (c := ⟨3137, 3, [2, 2, 2, 2, 2, 2, 7, 7]⟩) (verified := [2, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime7
  · decide +kernel

private theorem prime3167 : Nat.Prime 3167 := by
  apply check_sound (c := ⟨3167, 5, [2, 1583]⟩) (verified := [2, 1583])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1583
  · decide +kernel

private theorem prime3169 : Nat.Prime 3169 := by
  apply check_sound (c := ⟨3169, 7, [2, 2, 2, 2, 2, 3, 3, 11]⟩) (verified := [2, 3, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
  · decide +kernel

private theorem prime3191 : Nat.Prime 3191 := by
  apply check_sound (c := ⟨3191, 11, [2, 5, 11, 29]⟩) (verified := [2, 5, 11, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime29
  · decide +kernel

private theorem prime3229 : Nat.Prime 3229 := by
  apply check_sound (c := ⟨3229, 6, [2, 2, 3, 269]⟩) (verified := [2, 3, 269])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime269
  · decide +kernel

private theorem prime3251 : Nat.Prime 3251 := by
  apply check_sound (c := ⟨3251, 6, [2, 5, 5, 5, 13]⟩) (verified := [2, 5, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
  · decide +kernel

private theorem prime3257 : Nat.Prime 3257 := by
  apply check_sound (c := ⟨3257, 3, [2, 2, 2, 11, 37]⟩) (verified := [2, 11, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime37
  · decide +kernel

private theorem prime3301 : Nat.Prime 3301 := by
  apply check_sound (c := ⟨3301, 6, [2, 2, 3, 5, 5, 11]⟩) (verified := [2, 3, 5, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
  · decide +kernel

private theorem prime3319 : Nat.Prime 3319 := by
  apply check_sound (c := ⟨3319, 6, [2, 3, 7, 79]⟩) (verified := [2, 3, 7, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime79
  · decide +kernel

private theorem prime3373 : Nat.Prime 3373 := by
  apply check_sound (c := ⟨3373, 5, [2, 2, 3, 281]⟩) (verified := [2, 3, 281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime281
  · decide +kernel

private theorem prime3517 : Nat.Prime 3517 := by
  apply check_sound (c := ⟨3517, 2, [2, 2, 3, 293]⟩) (verified := [2, 3, 293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime293
  · decide +kernel

private theorem prime3539 : Nat.Prime 3539 := by
  apply check_sound (c := ⟨3539, 2, [2, 29, 61]⟩) (verified := [2, 29, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime61
  · decide +kernel

private theorem prime3671 : Nat.Prime 3671 := by
  apply check_sound (c := ⟨3671, 13, [2, 5, 367]⟩) (verified := [2, 5, 367])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime367
  · decide +kernel

private theorem prime3673 : Nat.Prime 3673 := by
  apply check_sound (c := ⟨3673, 5, [2, 2, 2, 3, 3, 3, 17]⟩) (verified := [2, 3, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
  · decide +kernel

private theorem prime3833 : Nat.Prime 3833 := by
  apply check_sound (c := ⟨3833, 3, [2, 2, 2, 479]⟩) (verified := [2, 479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime479
  · decide +kernel

private theorem prime3907 : Nat.Prime 3907 := by
  apply check_sound (c := ⟨3907, 2, [2, 3, 3, 7, 31]⟩) (verified := [2, 3, 7, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime31
  · decide +kernel

private theorem prime3967 : Nat.Prime 3967 := by
  apply check_sound (c := ⟨3967, 6, [2, 3, 661]⟩) (verified := [2, 3, 661])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime661
  · decide +kernel

private theorem prime4111 : Nat.Prime 4111 := by
  apply check_sound (c := ⟨4111, 12, [2, 3, 5, 137]⟩) (verified := [2, 3, 5, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime137
  · decide +kernel

private theorem prime4139 : Nat.Prime 4139 := by
  apply check_sound (c := ⟨4139, 2, [2, 2069]⟩) (verified := [2, 2069])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2069
  · decide +kernel

private theorem prime4177 : Nat.Prime 4177 := by
  apply check_sound (c := ⟨4177, 5, [2, 2, 2, 2, 3, 3, 29]⟩) (verified := [2, 3, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
  · decide +kernel

private theorem prime4243 : Nat.Prime 4243 := by
  apply check_sound (c := ⟨4243, 2, [2, 3, 7, 101]⟩) (verified := [2, 3, 7, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime101
  · decide +kernel

private theorem prime4261 : Nat.Prime 4261 := by
  apply check_sound (c := ⟨4261, 2, [2, 2, 3, 5, 71]⟩) (verified := [2, 3, 5, 71])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime71
  · decide +kernel

private theorem prime4271 : Nat.Prime 4271 := by
  apply check_sound (c := ⟨4271, 7, [2, 5, 7, 61]⟩) (verified := [2, 5, 7, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime61
  · decide +kernel

private theorem prime4337 : Nat.Prime 4337 := by
  apply check_sound (c := ⟨4337, 3, [2, 2, 2, 2, 271]⟩) (verified := [2, 271])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime271
  · decide +kernel

private theorem prime4349 : Nat.Prime 4349 := by
  apply check_sound (c := ⟨4349, 2, [2, 2, 1087]⟩) (verified := [2, 1087])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1087
  · decide +kernel

private theorem prime4357 : Nat.Prime 4357 := by
  apply check_sound (c := ⟨4357, 2, [2, 2, 3, 3, 11, 11]⟩) (verified := [2, 3, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
  · decide +kernel

private theorem prime4421 : Nat.Prime 4421 := by
  apply check_sound (c := ⟨4421, 3, [2, 2, 5, 13, 17]⟩) (verified := [2, 5, 13, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime17
  · decide +kernel

private theorem prime4441 : Nat.Prime 4441 := by
  apply check_sound (c := ⟨4441, 21, [2, 2, 2, 3, 5, 37]⟩) (verified := [2, 3, 5, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime37
  · decide +kernel

private theorem prime4651 : Nat.Prime 4651 := by
  apply check_sound (c := ⟨4651, 3, [2, 3, 5, 5, 31]⟩) (verified := [2, 3, 5, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime31
  · decide +kernel

private theorem prime4787 : Nat.Prime 4787 := by
  apply check_sound (c := ⟨4787, 2, [2, 2393]⟩) (verified := [2, 2393])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2393
  · decide +kernel

private theorem prime4931 : Nat.Prime 4931 := by
  apply check_sound (c := ⟨4931, 6, [2, 5, 17, 29]⟩) (verified := [2, 5, 17, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
    · exact prime29
  · decide +kernel

private theorem prime4957 : Nat.Prime 4957 := by
  apply check_sound (c := ⟨4957, 2, [2, 2, 3, 7, 59]⟩) (verified := [2, 3, 7, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime59
  · decide +kernel

private theorem prime5059 : Nat.Prime 5059 := by
  apply check_sound (c := ⟨5059, 2, [2, 3, 3, 281]⟩) (verified := [2, 3, 281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime281
  · decide +kernel

private theorem prime5431 : Nat.Prime 5431 := by
  apply check_sound (c := ⟨5431, 3, [2, 3, 5, 181]⟩) (verified := [2, 3, 5, 181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime181
  · decide +kernel

private theorem prime5437 : Nat.Prime 5437 := by
  apply check_sound (c := ⟨5437, 5, [2, 2, 3, 3, 151]⟩) (verified := [2, 3, 151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime151
  · decide +kernel

private theorem prime5441 : Nat.Prime 5441 := by
  apply check_sound (c := ⟨5441, 3, [2, 2, 2, 2, 2, 2, 5, 17]⟩) (verified := [2, 5, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
  · decide +kernel

private theorem prime5479 : Nat.Prime 5479 := by
  apply check_sound (c := ⟨5479, 3, [2, 3, 11, 83]⟩) (verified := [2, 3, 11, 83])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime83
  · decide +kernel

private theorem prime5573 : Nat.Prime 5573 := by
  apply check_sound (c := ⟨5573, 2, [2, 2, 7, 199]⟩) (verified := [2, 7, 199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime199
  · decide +kernel

private theorem prime5689 : Nat.Prime 5689 := by
  apply check_sound (c := ⟨5689, 11, [2, 2, 2, 3, 3, 79]⟩) (verified := [2, 3, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime79
  · decide +kernel

private theorem prime5717 : Nat.Prime 5717 := by
  apply check_sound (c := ⟨5717, 2, [2, 2, 1429]⟩) (verified := [2, 1429])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1429
  · decide +kernel

private theorem prime5849 : Nat.Prime 5849 := by
  apply check_sound (c := ⟨5849, 3, [2, 2, 2, 17, 43]⟩) (verified := [2, 17, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime43
  · decide +kernel

private theorem prime5857 : Nat.Prime 5857 := by
  apply check_sound (c := ⟨5857, 7, [2, 2, 2, 2, 2, 3, 61]⟩) (verified := [2, 3, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime61
  · decide +kernel

private theorem prime5861 : Nat.Prime 5861 := by
  apply check_sound (c := ⟨5861, 3, [2, 2, 5, 293]⟩) (verified := [2, 5, 293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime293
  · decide +kernel

private theorem prime5987 : Nat.Prime 5987 := by
  apply check_sound (c := ⟨5987, 2, [2, 41, 73]⟩) (verified := [2, 41, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime73
  · decide +kernel

private theorem prime6007 : Nat.Prime 6007 := by
  apply check_sound (c := ⟨6007, 3, [2, 3, 7, 11, 13]⟩) (verified := [2, 3, 7, 11, 13])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime11
    · exact prime13
  · decide +kernel

private theorem prime6101 : Nat.Prime 6101 := by
  apply check_sound (c := ⟨6101, 2, [2, 2, 5, 5, 61]⟩) (verified := [2, 5, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime61
  · decide +kernel

private theorem prime6211 : Nat.Prime 6211 := by
  apply check_sound (c := ⟨6211, 2, [2, 3, 3, 3, 5, 23]⟩) (verified := [2, 3, 5, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime23
  · decide +kernel

private theorem prime6229 : Nat.Prime 6229 := by
  apply check_sound (c := ⟨6229, 2, [2, 2, 3, 3, 173]⟩) (verified := [2, 3, 173])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime173
  · decide +kernel

private theorem prime6373 : Nat.Prime 6373 := by
  apply check_sound (c := ⟨6373, 2, [2, 2, 3, 3, 3, 59]⟩) (verified := [2, 3, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime59
  · decide +kernel

private theorem prime6389 : Nat.Prime 6389 := by
  apply check_sound (c := ⟨6389, 2, [2, 2, 1597]⟩) (verified := [2, 1597])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1597
  · decide +kernel

private theorem prime6737 : Nat.Prime 6737 := by
  apply check_sound (c := ⟨6737, 3, [2, 2, 2, 2, 421]⟩) (verified := [2, 421])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime421
  · decide +kernel

private theorem prime6833 : Nat.Prime 6833 := by
  apply check_sound (c := ⟨6833, 3, [2, 2, 2, 2, 7, 61]⟩) (verified := [2, 7, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime61
  · decide +kernel

private theorem prime6917 : Nat.Prime 6917 := by
  apply check_sound (c := ⟨6917, 2, [2, 2, 7, 13, 19]⟩) (verified := [2, 7, 13, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime19
  · decide +kernel

private theorem prime6967 : Nat.Prime 6967 := by
  apply check_sound (c := ⟨6967, 5, [2, 3, 3, 3, 3, 43]⟩) (verified := [2, 3, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
  · decide +kernel

private theorem prime7019 : Nat.Prime 7019 := by
  apply check_sound (c := ⟨7019, 2, [2, 11, 11, 29]⟩) (verified := [2, 11, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime29
  · decide +kernel

private theorem prime7043 : Nat.Prime 7043 := by
  apply check_sound (c := ⟨7043, 2, [2, 7, 503]⟩) (verified := [2, 7, 503])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime503
  · decide +kernel

private theorem prime7079 : Nat.Prime 7079 := by
  apply check_sound (c := ⟨7079, 7, [2, 3539]⟩) (verified := [2, 3539])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime3539
  · decide +kernel

private theorem prime7103 : Nat.Prime 7103 := by
  apply check_sound (c := ⟨7103, 5, [2, 53, 67]⟩) (verified := [2, 53, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime67
  · decide +kernel

private theorem prime7349 : Nat.Prime 7349 := by
  apply check_sound (c := ⟨7349, 2, [2, 2, 11, 167]⟩) (verified := [2, 11, 167])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime167
  · decide +kernel

private theorem prime7451 : Nat.Prime 7451 := by
  apply check_sound (c := ⟨7451, 2, [2, 5, 5, 149]⟩) (verified := [2, 5, 149])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime149
  · decide +kernel

private theorem prime7873 : Nat.Prime 7873 := by
  apply check_sound (c := ⟨7873, 5, [2, 2, 2, 2, 2, 2, 3, 41]⟩) (verified := [2, 3, 41])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime41
  · decide +kernel

private theorem prime8419 : Nat.Prime 8419 := by
  apply check_sound (c := ⟨8419, 3, [2, 3, 23, 61]⟩) (verified := [2, 3, 23, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime61
  · decide +kernel

private theorem prime8447 : Nat.Prime 8447 := by
  apply check_sound (c := ⟨8447, 5, [2, 41, 103]⟩) (verified := [2, 41, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime103
  · decide +kernel

private theorem prime8849 : Nat.Prime 8849 := by
  apply check_sound (c := ⟨8849, 3, [2, 2, 2, 2, 7, 79]⟩) (verified := [2, 7, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime79
  · decide +kernel

private theorem prime9007 : Nat.Prime 9007 := by
  apply check_sound (c := ⟨9007, 3, [2, 3, 19, 79]⟩) (verified := [2, 3, 19, 79])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime79
  · decide +kernel

private theorem prime9521 : Nat.Prime 9521 := by
  apply check_sound (c := ⟨9521, 3, [2, 2, 2, 2, 5, 7, 17]⟩) (verified := [2, 5, 7, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime17
  · decide +kernel

private theorem prime10091 : Nat.Prime 10091 := by
  apply check_sound (c := ⟨10091, 2, [2, 5, 1009]⟩) (verified := [2, 5, 1009])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1009
  · decide +kernel

private theorem prime10253 : Nat.Prime 10253 := by
  apply check_sound (c := ⟨10253, 2, [2, 2, 11, 233]⟩) (verified := [2, 11, 233])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime233
  · decide +kernel

private theorem prime10789 : Nat.Prime 10789 := by
  apply check_sound (c := ⟨10789, 2, [2, 2, 3, 29, 31]⟩) (verified := [2, 3, 29, 31])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime31
  · decide +kernel

private theorem prime10831 : Nat.Prime 10831 := by
  apply check_sound (c := ⟨10831, 7, [2, 3, 5, 19, 19]⟩) (verified := [2, 3, 5, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
  · decide +kernel

private theorem prime10889 : Nat.Prime 10889 := by
  apply check_sound (c := ⟨10889, 3, [2, 2, 2, 1361]⟩) (verified := [2, 1361])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1361
  · decide +kernel

private theorem prime11699 : Nat.Prime 11699 := by
  apply check_sound (c := ⟨11699, 2, [2, 5849]⟩) (verified := [2, 5849])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime5849
  · decide +kernel

private theorem prime11903 : Nat.Prime 11903 := by
  apply check_sound (c := ⟨11903, 5, [2, 11, 541]⟩) (verified := [2, 11, 541])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime541
  · decide +kernel

private theorem prime12197 : Nat.Prime 12197 := by
  apply check_sound (c := ⟨12197, 2, [2, 2, 3049]⟩) (verified := [2, 3049])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime3049
  · decide +kernel

private theorem prime12239 : Nat.Prime 12239 := by
  apply check_sound (c := ⟨12239, 13, [2, 29, 211]⟩) (verified := [2, 29, 211])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime211
  · decide +kernel

private theorem prime12379 : Nat.Prime 12379 := by
  apply check_sound (c := ⟨12379, 2, [2, 3, 2063]⟩) (verified := [2, 3, 2063])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2063
  · decide +kernel

private theorem prime12671 : Nat.Prime 12671 := by
  apply check_sound (c := ⟨12671, 14, [2, 5, 7, 181]⟩) (verified := [2, 5, 7, 181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime181
  · decide +kernel

private theorem prime12713 : Nat.Prime 12713 := by
  apply check_sound (c := ⟨12713, 3, [2, 2, 2, 7, 227]⟩) (verified := [2, 7, 227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime227
  · decide +kernel

private theorem prime12809 : Nat.Prime 12809 := by
  apply check_sound (c := ⟨12809, 3, [2, 2, 2, 1601]⟩) (verified := [2, 1601])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1601
  · decide +kernel

private theorem prime12853 : Nat.Prime 12853 := by
  apply check_sound (c := ⟨12853, 5, [2, 2, 3, 3, 3, 7, 17]⟩) (verified := [2, 3, 7, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime17
  · decide +kernel

private theorem prime12917 : Nat.Prime 12917 := by
  apply check_sound (c := ⟨12917, 2, [2, 2, 3229]⟩) (verified := [2, 3229])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime3229
  · decide +kernel

private theorem prime12979 : Nat.Prime 12979 := by
  apply check_sound (c := ⟨12979, 2, [2, 3, 3, 7, 103]⟩) (verified := [2, 3, 7, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime103
  · decide +kernel

private theorem prime13457 : Nat.Prime 13457 := by
  apply check_sound (c := ⟨13457, 3, [2, 2, 2, 2, 29, 29]⟩) (verified := [2, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime29
  · decide +kernel

private theorem prime13807 : Nat.Prime 13807 := by
  apply check_sound (c := ⟨13807, 5, [2, 3, 3, 13, 59]⟩) (verified := [2, 3, 13, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime59
  · decide +kernel

private theorem prime13931 : Nat.Prime 13931 := by
  apply check_sound (c := ⟨13931, 2, [2, 5, 7, 199]⟩) (verified := [2, 5, 7, 199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime199
  · decide +kernel

private theorem prime14087 : Nat.Prime 14087 := by
  apply check_sound (c := ⟨14087, 5, [2, 7043]⟩) (verified := [2, 7043])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime7043
  · decide +kernel

private theorem prime14159 : Nat.Prime 14159 := by
  apply check_sound (c := ⟨14159, 13, [2, 7079]⟩) (verified := [2, 7079])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime7079
  · decide +kernel

private theorem prime14411 : Nat.Prime 14411 := by
  apply check_sound (c := ⟨14411, 2, [2, 5, 11, 131]⟩) (verified := [2, 5, 11, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime131
  · decide +kernel

private theorem prime15373 : Nat.Prime 15373 := by
  apply check_sound (c := ⟨15373, 2, [2, 2, 3, 3, 7, 61]⟩) (verified := [2, 3, 7, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime61
  · decide +kernel

private theorem prime15629 : Nat.Prime 15629 := by
  apply check_sound (c := ⟨15629, 2, [2, 2, 3907]⟩) (verified := [2, 3907])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime3907
  · decide +kernel

private theorem prime15923 : Nat.Prime 15923 := by
  apply check_sound (c := ⟨15923, 2, [2, 19, 419]⟩) (verified := [2, 19, 419])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime419
  · decide +kernel

private theorem prime16937 : Nat.Prime 16937 := by
  apply check_sound (c := ⟨16937, 3, [2, 2, 2, 29, 73]⟩) (verified := [2, 29, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime73
  · decide +kernel

private theorem prime19081 : Nat.Prime 19081 := by
  apply check_sound (c := ⟨19081, 17, [2, 2, 2, 3, 3, 5, 53]⟩) (verified := [2, 3, 5, 53])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime53
  · decide +kernel

private theorem prime20183 : Nat.Prime 20183 := by
  apply check_sound (c := ⟨20183, 5, [2, 10091]⟩) (verified := [2, 10091])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime10091
  · decide +kernel

private theorem prime20323 : Nat.Prime 20323 := by
  apply check_sound (c := ⟨20323, 2, [2, 3, 3, 1129]⟩) (verified := [2, 3, 1129])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime1129
  · decide +kernel

private theorem prime22067 : Nat.Prime 22067 := by
  apply check_sound (c := ⟨22067, 2, [2, 11, 17, 59]⟩) (verified := [2, 11, 17, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime17
    · exact prime59
  · decide +kernel

private theorem prime22111 : Nat.Prime 22111 := by
  apply check_sound (c := ⟨22111, 6, [2, 3, 5, 11, 67]⟩) (verified := [2, 3, 5, 11, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime67
  · decide +kernel

private theorem prime22549 : Nat.Prime 22549 := by
  apply check_sound (c := ⟨22549, 2, [2, 2, 3, 1879]⟩) (verified := [2, 3, 1879])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime1879
  · decide +kernel

private theorem prime23869 : Nat.Prime 23869 := by
  apply check_sound (c := ⟨23869, 2, [2, 2, 3, 3, 3, 13, 17]⟩) (verified := [2, 3, 13, 17])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime17
  · decide +kernel

private theorem prime24071 : Nat.Prime 24071 := by
  apply check_sound (c := ⟨24071, 11, [2, 5, 29, 83]⟩) (verified := [2, 5, 29, 83])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime29
    · exact prime83
  · decide +kernel

private theorem prime24113 : Nat.Prime 24113 := by
  apply check_sound (c := ⟨24113, 3, [2, 2, 2, 2, 11, 137]⟩) (verified := [2, 11, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime137
  · decide +kernel

private theorem prime24917 : Nat.Prime 24917 := by
  apply check_sound (c := ⟨24917, 2, [2, 2, 6229]⟩) (verified := [2, 6229])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime6229
  · decide +kernel

private theorem prime25247 : Nat.Prime 25247 := by
  apply check_sound (c := ⟨25247, 5, [2, 13, 971]⟩) (verified := [2, 13, 971])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime971
  · decide +kernel

private theorem prime25801 : Nat.Prime 25801 := by
  apply check_sound (c := ⟨25801, 7, [2, 2, 2, 3, 5, 5, 43]⟩) (verified := [2, 3, 5, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime43
  · decide +kernel

private theorem prime26647 : Nat.Prime 26647 := by
  apply check_sound (c := ⟨26647, 3, [2, 3, 4441]⟩) (verified := [2, 3, 4441])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime4441
  · decide +kernel

private theorem prime28201 : Nat.Prime 28201 := by
  apply check_sound (c := ⟨28201, 11, [2, 2, 2, 3, 5, 5, 47]⟩) (verified := [2, 3, 5, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime47
  · decide +kernel

private theorem prime28297 : Nat.Prime 28297 := by
  apply check_sound (c := ⟨28297, 5, [2, 2, 2, 3, 3, 3, 131]⟩) (verified := [2, 3, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime131
  · decide +kernel

private theorem prime28661 : Nat.Prime 28661 := by
  apply check_sound (c := ⟨28661, 2, [2, 2, 5, 1433]⟩) (verified := [2, 5, 1433])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1433
  · decide +kernel

private theorem prime29473 : Nat.Prime 29473 := by
  apply check_sound (c := ⟨29473, 5, [2, 2, 2, 2, 2, 3, 307]⟩) (verified := [2, 3, 307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime307
  · decide +kernel

private theorem prime29683 : Nat.Prime 29683 := by
  apply check_sound (c := ⟨29683, 11, [2, 3, 3, 17, 97]⟩) (verified := [2, 3, 17, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime97
  · decide +kernel

private theorem prime31237 : Nat.Prime 31237 := by
  apply check_sound (c := ⟨31237, 6, [2, 2, 3, 19, 137]⟩) (verified := [2, 3, 19, 137])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime137
  · decide +kernel

private theorem prime31259 : Nat.Prime 31259 := by
  apply check_sound (c := ⟨31259, 2, [2, 15629]⟩) (verified := [2, 15629])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime15629
  · decide +kernel

private theorem prime31397 : Nat.Prime 31397 := by
  apply check_sound (c := ⟨31397, 2, [2, 2, 47, 167]⟩) (verified := [2, 47, 167])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime167
  · decide +kernel

private theorem prime32771 : Nat.Prime 32771 := by
  apply check_sound (c := ⟨32771, 2, [2, 5, 29, 113]⟩) (verified := [2, 5, 29, 113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime29
    · exact prime113
  · decide +kernel

private theorem prime34381 : Nat.Prime 34381 := by
  apply check_sound (c := ⟨34381, 6, [2, 2, 3, 3, 5, 191]⟩) (verified := [2, 3, 5, 191])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime191
  · decide +kernel

private theorem prime35533 : Nat.Prime 35533 := by
  apply check_sound (c := ⟨35533, 2, [2, 2, 3, 3, 3, 7, 47]⟩) (verified := [2, 3, 7, 47])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime47
  · decide +kernel

private theorem prime36389 : Nat.Prime 36389 := by
  apply check_sound (c := ⟨36389, 3, [2, 2, 11, 827]⟩) (verified := [2, 11, 827])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime827
  · decide +kernel

private theorem prime38317 : Nat.Prime 38317 := by
  apply check_sound (c := ⟨38317, 2, [2, 2, 3, 31, 103]⟩) (verified := [2, 3, 31, 103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime103
  · decide +kernel

private theorem prime40357 : Nat.Prime 40357 := by
  apply check_sound (c := ⟨40357, 5, [2, 2, 3, 3, 19, 59]⟩) (verified := [2, 3, 19, 59])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime59
  · decide +kernel

private theorem prime40583 : Nat.Prime 40583 := by
  apply check_sound (c := ⟨40583, 5, [2, 103, 197]⟩) (verified := [2, 103, 197])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime103
    · exact prime197
  · decide +kernel

private theorem prime41771 : Nat.Prime 41771 := by
  apply check_sound (c := ⟨41771, 2, [2, 5, 4177]⟩) (verified := [2, 5, 4177])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime4177
  · decide +kernel

private theorem prime44053 : Nat.Prime 44053 := by
  apply check_sound (c := ⟨44053, 2, [2, 2, 3, 3671]⟩) (verified := [2, 3, 3671])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime3671
  · decide +kernel

private theorem prime46261 : Nat.Prime 46261 := by
  apply check_sound (c := ⟨46261, 2, [2, 2, 3, 3, 5, 257]⟩) (verified := [2, 3, 5, 257])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime257
  · decide +kernel

private theorem prime46549 : Nat.Prime 46549 := by
  apply check_sound (c := ⟨46549, 2, [2, 2, 3, 3, 3, 431]⟩) (verified := [2, 3, 431])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime431
  · decide +kernel

private theorem prime49277 : Nat.Prime 49277 := by
  apply check_sound (c := ⟨49277, 2, [2, 2, 97, 127]⟩) (verified := [2, 97, 127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime97
    · exact prime127
  · decide +kernel

private theorem prime51199 : Nat.Prime 51199 := by
  apply check_sound (c := ⟨51199, 12, [2, 3, 7, 23, 53]⟩) (verified := [2, 3, 7, 23, 53])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime23
    · exact prime53
  · decide +kernel

private theorem prime51991 : Nat.Prime 51991 := by
  apply check_sound (c := ⟨51991, 7, [2, 3, 5, 1733]⟩) (verified := [2, 3, 5, 1733])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime1733
  · decide +kernel

private theorem prime55229 : Nat.Prime 55229 := by
  apply check_sound (c := ⟨55229, 2, [2, 2, 13807]⟩) (verified := [2, 13807])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime13807
  · decide +kernel

private theorem prime55501 : Nat.Prime 55501 := by
  apply check_sound (c := ⟨55501, 6, [2, 2, 3, 5, 5, 5, 37]⟩) (verified := [2, 3, 5, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime37
  · decide +kernel

private theorem prime56431 : Nat.Prime 56431 := by
  apply check_sound (c := ⟨56431, 3, [2, 3, 3, 3, 5, 11, 19]⟩) (verified := [2, 3, 5, 11, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime19
  · decide +kernel

private theorem prime58693 : Nat.Prime 58693 := by
  apply check_sound (c := ⟨58693, 2, [2, 2, 3, 67, 73]⟩) (verified := [2, 3, 67, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime67
    · exact prime73
  · decide +kernel

private theorem prime60733 : Nat.Prime 60733 := by
  apply check_sound (c := ⟨60733, 2, [2, 2, 3, 3, 7, 241]⟩) (verified := [2, 3, 7, 241])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime241
  · decide +kernel

private theorem prime62969 : Nat.Prime 62969 := by
  apply check_sound (c := ⟨62969, 3, [2, 2, 2, 17, 463]⟩) (verified := [2, 17, 463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime463
  · decide +kernel

private theorem prime63059 : Nat.Prime 63059 := by
  apply check_sound (c := ⟨63059, 2, [2, 41, 769]⟩) (verified := [2, 41, 769])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime769
  · decide +kernel

private theorem prime63247 : Nat.Prime 63247 := by
  apply check_sound (c := ⟨63247, 5, [2, 3, 83, 127]⟩) (verified := [2, 3, 83, 127])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime83
    · exact prime127
  · decide +kernel

private theorem prime64921 : Nat.Prime 64921 := by
  apply check_sound (c := ⟨64921, 7, [2, 2, 2, 3, 5, 541]⟩) (verified := [2, 3, 5, 541])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime541
  · decide +kernel

private theorem prime67493 : Nat.Prime 67493 := by
  apply check_sound (c := ⟨67493, 2, [2, 2, 47, 359]⟩) (verified := [2, 47, 359])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime47
    · exact prime359
  · decide +kernel

private theorem prime72031 : Nat.Prime 72031 := by
  apply check_sound (c := ⟨72031, 3, [2, 3, 5, 7, 7, 7, 7]⟩) (verified := [2, 3, 5, 7])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
  · decide +kernel

private theorem prime81293 : Nat.Prime 81293 := by
  apply check_sound (c := ⟨81293, 2, [2, 2, 20323]⟩) (verified := [2, 20323])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime20323
  · decide +kernel

private theorem prime85447 : Nat.Prime 85447 := by
  apply check_sound (c := ⟨85447, 3, [2, 3, 3, 47, 101]⟩) (verified := [2, 3, 47, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime101
  · decide +kernel

private theorem prime86467 : Nat.Prime 86467 := by
  apply check_sound (c := ⟨86467, 2, [2, 3, 14411]⟩) (verified := [2, 3, 14411])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime14411
  · decide +kernel

private theorem prime86477 : Nat.Prime 86477 := by
  apply check_sound (c := ⟨86477, 2, [2, 2, 13, 1663]⟩) (verified := [2, 13, 1663])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime1663
  · decide +kernel

private theorem prime88861 : Nat.Prime 88861 := by
  apply check_sound (c := ⟨88861, 2, [2, 2, 3, 5, 1481]⟩) (verified := [2, 3, 5, 1481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime1481
  · decide +kernel

private theorem prime89227 : Nat.Prime 89227 := by
  apply check_sound (c := ⟨89227, 3, [2, 3, 3, 4957]⟩) (verified := [2, 3, 4957])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime4957
  · decide +kernel

private theorem prime89491 : Nat.Prime 89491 := by
  apply check_sound (c := ⟨89491, 2, [2, 3, 5, 19, 157]⟩) (verified := [2, 3, 5, 19, 157])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
    · exact prime157
  · decide +kernel

private theorem prime90217 : Nat.Prime 90217 := by
  apply check_sound (c := ⟨90217, 22, [2, 2, 2, 3, 3, 7, 179]⟩) (verified := [2, 3, 7, 179])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime179
  · decide +kernel

private theorem prime92111 : Nat.Prime 92111 := by
  apply check_sound (c := ⟨92111, 13, [2, 5, 61, 151]⟩) (verified := [2, 5, 61, 151])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime61
    · exact prime151
  · decide +kernel

private theorem prime96907 : Nat.Prime 96907 := by
  apply check_sound (c := ⟨96907, 2, [2, 3, 31, 521]⟩) (verified := [2, 3, 31, 521])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime521
  · decide +kernel

private theorem prime105499 : Nat.Prime 105499 := by
  apply check_sound (c := ⟨105499, 2, [2, 3, 3, 5861]⟩) (verified := [2, 3, 5861])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5861
  · decide +kernel

private theorem prime109313 : Nat.Prime 109313 := by
  apply check_sound (c := ⟨109313, 3, [2, 2, 2, 2, 2, 2, 2, 2, 7, 61]⟩) (verified := [2, 7, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime61
  · decide +kernel

private theorem prime129281 : Nat.Prime 129281 := by
  apply check_sound (c := ⟨129281, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 101]⟩) (verified := [2, 5, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime101
  · decide +kernel

private theorem prime136351 : Nat.Prime 136351 := by
  apply check_sound (c := ⟨136351, 3, [2, 3, 3, 3, 5, 5, 101]⟩) (verified := [2, 3, 5, 101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime101
  · decide +kernel

private theorem prime139021 : Nat.Prime 139021 := by
  apply check_sound (c := ⟨139021, 2, [2, 2, 3, 5, 7, 331]⟩) (verified := [2, 3, 5, 7, 331])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime331
  · decide +kernel

private theorem prime154807 : Nat.Prime 154807 := by
  apply check_sound (c := ⟨154807, 3, [2, 3, 25801]⟩) (verified := [2, 3, 25801])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime25801
  · decide +kernel

private theorem prime161773 : Nat.Prime 161773 := by
  apply check_sound (c := ⟨161773, 5, [2, 2, 3, 13, 17, 61]⟩) (verified := [2, 3, 13, 17, 61])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime17
    · exact prime61
  · decide +kernel

private theorem prime167173 : Nat.Prime 167173 := by
  apply check_sound (c := ⟨167173, 5, [2, 2, 3, 13931]⟩) (verified := [2, 3, 13931])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13931
  · decide +kernel

private theorem prime174281 : Nat.Prime 174281 := by
  apply check_sound (c := ⟨174281, 3, [2, 2, 2, 5, 4357]⟩) (verified := [2, 5, 4357])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime4357
  · decide +kernel

private theorem prime176383 : Nat.Prime 176383 := by
  apply check_sound (c := ⟨176383, 3, [2, 3, 3, 41, 239]⟩) (verified := [2, 3, 41, 239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime41
    · exact prime239
  · decide +kernel

private theorem prime176537 : Nat.Prime 176537 := by
  apply check_sound (c := ⟨176537, 3, [2, 2, 2, 22067]⟩) (verified := [2, 22067])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime22067
  · decide +kernel

private theorem prime183191 : Nat.Prime 183191 := by
  apply check_sound (c := ⟨183191, 7, [2, 5, 7, 2617]⟩) (verified := [2, 5, 7, 2617])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime2617
  · decide +kernel

private theorem prime184859 : Nat.Prime 184859 := by
  apply check_sound (c := ⟨184859, 2, [2, 17, 5437]⟩) (verified := [2, 17, 5437])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime5437
  · decide +kernel

private theorem prime185947 : Nat.Prime 185947 := by
  apply check_sound (c := ⟨185947, 3, [2, 3, 17, 1823]⟩) (verified := [2, 3, 17, 1823])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime1823
  · decide +kernel

private theorem prime186041 : Nat.Prime 186041 := by
  apply check_sound (c := ⟨186041, 3, [2, 2, 2, 5, 4651]⟩) (verified := [2, 5, 4651])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime4651
  · decide +kernel

private theorem prime194203 : Nat.Prime 194203 := by
  apply check_sound (c := ⟨194203, 2, [2, 3, 3, 10789]⟩) (verified := [2, 3, 10789])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime10789
  · decide +kernel

private theorem prime195203 : Nat.Prime 195203 := by
  apply check_sound (c := ⟨195203, 2, [2, 7, 73, 191]⟩) (verified := [2, 7, 73, 191])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime73
    · exact prime191
  · decide +kernel

private theorem prime196459 : Nat.Prime 196459 := by
  apply check_sound (c := ⟨196459, 2, [2, 3, 137, 239]⟩) (verified := [2, 3, 137, 239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime137
    · exact prime239
  · decide +kernel

private theorem prime217561 : Nat.Prime 217561 := by
  apply check_sound (c := ⟨217561, 29, [2, 2, 2, 3, 5, 7, 7, 37]⟩) (verified := [2, 3, 5, 7, 37])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime37
  · decide +kernel

private theorem prime218627 : Nat.Prime 218627 := by
  apply check_sound (c := ⟨218627, 2, [2, 109313]⟩) (verified := [2, 109313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime109313
  · decide +kernel

private theorem prime219031 : Nat.Prime 219031 := by
  apply check_sound (c := ⟨219031, 6, [2, 3, 5, 7, 7, 149]⟩) (verified := [2, 3, 5, 7, 149])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime149
  · decide +kernel

private theorem prime222823 : Nat.Prime 222823 := by
  apply check_sound (c := ⟨222823, 3, [2, 3, 3, 12379]⟩) (verified := [2, 3, 12379])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime12379
  · decide +kernel

private theorem prime241049 : Nat.Prime 241049 := by
  apply check_sound (c := ⟨241049, 3, [2, 2, 2, 29, 1039]⟩) (verified := [2, 29, 1039])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime29
    · exact prime1039
  · decide +kernel

private theorem prime249187 : Nat.Prime 249187 := by
  apply check_sound (c := ⟨249187, 3, [2, 3, 7, 17, 349]⟩) (verified := [2, 3, 7, 17, 349])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime17
    · exact prime349
  · decide +kernel

private theorem prime256349 : Nat.Prime 256349 := by
  apply check_sound (c := ⟨256349, 2, [2, 2, 19, 3373]⟩) (verified := [2, 19, 3373])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime3373
  · decide +kernel

private theorem prime258787 : Nat.Prime 258787 := by
  apply check_sound (c := ⟨258787, 3, [2, 3, 3, 11, 1307]⟩) (verified := [2, 3, 11, 1307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime1307
  · decide +kernel

private theorem prime262007 : Nat.Prime 262007 := by
  apply check_sound (c := ⟨262007, 5, [2, 269, 487]⟩) (verified := [2, 269, 487])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime269
    · exact prime487
  · decide +kernel

private theorem prime280771 : Nat.Prime 280771 := by
  apply check_sound (c := ⟨280771, 3, [2, 3, 5, 7, 7, 191]⟩) (verified := [2, 3, 5, 7, 191])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime191
  · decide +kernel

private theorem prime281653 : Nat.Prime 281653 := by
  apply check_sound (c := ⟨281653, 2, [2, 2, 3, 7, 7, 479]⟩) (verified := [2, 3, 7, 479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime479
  · decide +kernel

private theorem prime292921 : Nat.Prime 292921 := by
  apply check_sound (c := ⟨292921, 11, [2, 2, 2, 3, 5, 2441]⟩) (verified := [2, 3, 5, 2441])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime2441
  · decide +kernel

private theorem prime294799 : Nat.Prime 294799 := by
  apply check_sound (c := ⟨294799, 6, [2, 3, 7, 7019]⟩) (verified := [2, 3, 7, 7019])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime7019
  · decide +kernel

private theorem prime304523 : Nat.Prime 304523 := by
  apply check_sound (c := ⟨304523, 2, [2, 107, 1423]⟩) (verified := [2, 107, 1423])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime107
    · exact prime1423
  · decide +kernel

private theorem prime307163 : Nat.Prime 307163 := by
  apply check_sound (c := ⟨307163, 2, [2, 109, 1409]⟩) (verified := [2, 109, 1409])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime109
    · exact prime1409
  · decide +kernel

private theorem prime331391 : Nat.Prime 331391 := by
  apply check_sound (c := ⟨331391, 11, [2, 5, 31, 1069]⟩) (verified := [2, 5, 31, 1069])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime31
    · exact prime1069
  · decide +kernel

private theorem prime353777 : Nat.Prime 353777 := by
  apply check_sound (c := ⟨353777, 3, [2, 2, 2, 2, 22111]⟩) (verified := [2, 22111])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime22111
  · decide +kernel

private theorem prime356261 : Nat.Prime 356261 := by
  apply check_sound (c := ⟨356261, 2, [2, 2, 5, 47, 379]⟩) (verified := [2, 5, 47, 379])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime47
    · exact prime379
  · decide +kernel

private theorem prime361217 : Nat.Prime 361217 := by
  apply check_sound (c := ⟨361217, 5, [2, 2, 2, 2, 2, 2, 2, 2, 17, 83]⟩) (verified := [2, 17, 83])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime83
  · decide +kernel

private theorem prime373327 : Nat.Prime 373327 := by
  apply check_sound (c := ⟨373327, 3, [2, 3, 43, 1447]⟩) (verified := [2, 3, 43, 1447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime1447
  · decide +kernel

private theorem prime382649 : Nat.Prime 382649 := by
  apply check_sound (c := ⟨382649, 6, [2, 2, 2, 7, 6833]⟩) (verified := [2, 7, 6833])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime6833
  · decide +kernel

private theorem prime395677 : Nat.Prime 395677 := by
  apply check_sound (c := ⟨395677, 2, [2, 2, 3, 3, 29, 379]⟩) (verified := [2, 3, 29, 379])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime379
  · decide +kernel

private theorem prime408677 : Nat.Prime 408677 := by
  apply check_sound (c := ⟨408677, 2, [2, 2, 71, 1439]⟩) (verified := [2, 71, 1439])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime71
    · exact prime1439
  · decide +kernel

private theorem prime431251 : Nat.Prime 431251 := by
  apply check_sound (c := ⟨431251, 2, [2, 3, 5, 5, 5, 5, 5, 23]⟩) (verified := [2, 3, 5, 23])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime23
  · decide +kernel

private theorem prime515813 : Nat.Prime 515813 := by
  apply check_sound (c := ⟨515813, 2, [2, 2, 11, 19, 617]⟩) (verified := [2, 11, 19, 617])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime19
    · exact prime617
  · decide +kernel

private theorem prime689879 : Nat.Prime 689879 := by
  apply check_sound (c := ⟨689879, 7, [2, 7, 49277]⟩) (verified := [2, 7, 49277])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime49277
  · decide +kernel

private theorem prime702199 : Nat.Prime 702199 := by
  apply check_sound (c := ⟨702199, 6, [2, 3, 3, 7, 5573]⟩) (verified := [2, 3, 7, 5573])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime5573
  · decide +kernel

private theorem prime705533 : Nat.Prime 705533 := by
  apply check_sound (c := ⟨705533, 2, [2, 2, 176383]⟩) (verified := [2, 176383])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime176383
  · decide +kernel

private theorem prime711929 : Nat.Prime 711929 := by
  apply check_sound (c := ⟨711929, 3, [2, 2, 2, 7, 12713]⟩) (verified := [2, 7, 12713])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime12713
  · decide +kernel

private theorem prime864673 : Nat.Prime 864673 := by
  apply check_sound (c := ⟨864673, 5, [2, 2, 2, 2, 2, 3, 9007]⟩) (verified := [2, 3, 9007])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime9007
  · decide +kernel

private theorem prime870773 : Nat.Prime 870773 := by
  apply check_sound (c := ⟨870773, 2, [2, 2, 7, 137, 227]⟩) (verified := [2, 7, 137, 227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime137
    · exact prime227
  · decide +kernel

private theorem prime1010167 : Nat.Prime 1010167 := by
  apply check_sound (c := ⟨1010167, 5, [2, 3, 31, 5431]⟩) (verified := [2, 3, 31, 5431])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime5431
  · decide +kernel

private theorem prime1013641 : Nat.Prime 1013641 := by
  apply check_sound (c := ⟨1013641, 11, [2, 2, 2, 3, 5, 8447]⟩) (verified := [2, 3, 5, 8447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8447
  · decide +kernel

private theorem prime1024721 : Nat.Prime 1024721 := by
  apply check_sound (c := ⟨1024721, 3, [2, 2, 2, 2, 5, 12809]⟩) (verified := [2, 5, 12809])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime12809
  · decide +kernel

private theorem prime1134787 : Nat.Prime 1134787 := by
  apply check_sound (c := ⟨1134787, 2, [2, 3, 31, 6101]⟩) (verified := [2, 3, 31, 6101])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime6101
  · decide +kernel

private theorem prime1193081 : Nat.Prime 1193081 := by
  apply check_sound (c := ⟨1193081, 3, [2, 2, 2, 5, 7, 4261]⟩) (verified := [2, 5, 7, 4261])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime4261
  · decide +kernel

private theorem prime1241483 : Nat.Prime 1241483 := by
  apply check_sound (c := ⟨1241483, 2, [2, 11, 56431]⟩) (verified := [2, 11, 56431])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime56431
  · decide +kernel

private theorem prime1285057 : Nat.Prime 1285057 := by
  apply check_sound (c := ⟨1285057, 10, [2, 2, 2, 2, 2, 2, 3, 3, 23, 97]⟩) (verified := [2, 3, 23, 97])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime97
  · decide +kernel

private theorem prime1289779 : Nat.Prime 1289779 := by
  apply check_sound (c := ⟨1289779, 2, [2, 3, 7, 7, 41, 107]⟩) (verified := [2, 3, 7, 41, 107])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime41
    · exact prime107
  · decide +kernel

private theorem prime1543181 : Nat.Prime 1543181 := by
  apply check_sound (c := ⟨1543181, 2, [2, 2, 5, 19, 31, 131]⟩) (verified := [2, 5, 19, 31, 131])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime19
    · exact prime31
    · exact prime131
  · decide +kernel

private theorem prime1564421 : Nat.Prime 1564421 := by
  apply check_sound (c := ⟨1564421, 2, [2, 2, 5, 11, 13, 547]⟩) (verified := [2, 5, 11, 13, 547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime13
    · exact prime547
  · decide +kernel

private theorem prime1573207 : Nat.Prime 1573207 := by
  apply check_sound (c := ⟨1573207, 5, [2, 3, 79, 3319]⟩) (verified := [2, 3, 79, 3319])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime79
    · exact prime3319
  · decide +kernel

private theorem prime1741547 : Nat.Prime 1741547 := by
  apply check_sound (c := ⟨1741547, 2, [2, 870773]⟩) (verified := [2, 870773])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime870773
  · decide +kernel

private theorem prime1778239 : Nat.Prime 1778239 := by
  apply check_sound (c := ⟨1778239, 6, [2, 3, 3, 7, 11, 1283]⟩) (verified := [2, 3, 7, 11, 1283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime11
    · exact prime1283
  · decide +kernel

private theorem prime1804529 : Nat.Prime 1804529 := by
  apply check_sound (c := ⟨1804529, 3, [2, 2, 2, 2, 11, 10253]⟩) (verified := [2, 11, 10253])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime10253
  · decide +kernel

private theorem prime1898983 : Nat.Prime 1898983 := by
  apply check_sound (c := ⟨1898983, 3, [2, 3, 3, 105499]⟩) (verified := [2, 3, 105499])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime105499
  · decide +kernel

private theorem prime1954423 : Nat.Prime 1954423 := by
  apply check_sound (c := ⟨1954423, 3, [2, 3, 3, 3, 17, 2129]⟩) (verified := [2, 3, 17, 2129])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime2129
  · decide +kernel

private theorem prime2154071 : Nat.Prime 2154071 := by
  apply check_sound (c := ⟨2154071, 23, [2, 5, 17, 12671]⟩) (verified := [2, 5, 17, 12671])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime17
    · exact prime12671
  · decide +kernel

private theorem prime2482967 : Nat.Prime 2482967 := by
  apply check_sound (c := ⟨2482967, 5, [2, 1241483]⟩) (verified := [2, 1241483])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1241483
  · decide +kernel

private theorem prime2786527 : Nat.Prime 2786527 := by
  apply check_sound (c := ⟨2786527, 3, [2, 3, 3, 154807]⟩) (verified := [2, 3, 154807])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime154807
  · decide +kernel

private theorem prime2999483 : Nat.Prime 2999483 := by
  apply check_sound (c := ⟨2999483, 2, [2, 53, 28297]⟩) (verified := [2, 53, 28297])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime53
    · exact prime28297
  · decide +kernel

private theorem prime3290459 : Nat.Prime 3290459 := by
  apply check_sound (c := ⟨3290459, 2, [2, 19, 131, 661]⟩) (verified := [2, 19, 131, 661])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime131
    · exact prime661
  · decide +kernel

private theorem prime3571103 : Nat.Prime 3571103 := by
  apply check_sound (c := ⟨3571103, 5, [2, 373, 4787]⟩) (verified := [2, 373, 4787])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime373
    · exact prime4787
  · decide +kernel

private theorem prime3609059 : Nat.Prime 3609059 := by
  apply check_sound (c := ⟨3609059, 2, [2, 1804529]⟩) (verified := [2, 1804529])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1804529
  · decide +kernel

private theorem prime3611287 : Nat.Prime 3611287 := by
  apply check_sound (c := ⟨3611287, 3, [2, 3, 3, 7, 28661]⟩) (verified := [2, 3, 7, 28661])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime28661
  · decide +kernel

private theorem prime4040669 : Nat.Prime 4040669 := by
  apply check_sound (c := ⟨4040669, 2, [2, 2, 1010167]⟩) (verified := [2, 1010167])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1010167
  · decide +kernel

private theorem prime4172561 : Nat.Prime 4172561 := by
  apply check_sound (c := ⟨4172561, 3, [2, 2, 2, 2, 5, 7, 7451]⟩) (verified := [2, 5, 7, 7451])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime7451
  · decide +kernel

private theorem prime4233199 : Nat.Prime 4233199 := by
  apply check_sound (c := ⟨4233199, 3, [2, 3, 705533]⟩) (verified := [2, 3, 705533])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime705533
  · decide +kernel

private theorem prime4300717 : Nat.Prime 4300717 := by
  apply check_sound (c := ⟨4300717, 2, [2, 2, 3, 7, 51199]⟩) (verified := [2, 3, 7, 51199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime51199
  · decide +kernel

private theorem prime4672273 : Nat.Prime 4672273 := by
  apply check_sound (c := ⟨4672273, 17, [2, 2, 2, 2, 3, 11, 8849]⟩) (verified := [2, 3, 11, 8849])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime8849
  · decide +kernel

private theorem prime4720481 : Nat.Prime 4720481 := by
  apply check_sound (c := ⟨4720481, 3, [2, 2, 2, 2, 2, 5, 163, 181]⟩) (verified := [2, 5, 163, 181])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime163
    · exact prime181
  · decide +kernel

private theorem prime5159117 : Nat.Prime 5159117 := by
  apply check_sound (c := ⟨5159117, 2, [2, 2, 1289779]⟩) (verified := [2, 1289779])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1289779
  · decide +kernel

private theorem prime5565737 : Nat.Prime 5565737 := by
  apply check_sound (c := ⟨5565737, 3, [2, 2, 2, 11, 63247]⟩) (verified := [2, 11, 63247])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime63247
  · decide +kernel

private theorem prime5580349 : Nat.Prime 5580349 := by
  apply check_sound (c := ⟨5580349, 2, [2, 2, 3, 149, 3121]⟩) (verified := [2, 3, 149, 3121])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime149
    · exact prime3121
  · decide +kernel

private theorem prime6308321 : Nat.Prime 6308321 := by
  apply check_sound (c := ⟨6308321, 3, [2, 2, 2, 2, 2, 5, 89, 443]⟩) (verified := [2, 5, 89, 443])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime89
    · exact prime443
  · decide +kernel

private theorem prime6394967 : Nat.Prime 6394967 := by
  apply check_sound (c := ⟨6394967, 5, [2, 23, 139021]⟩) (verified := [2, 23, 139021])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime139021
  · decide +kernel

private theorem prime6667049 : Nat.Prime 6667049 := by
  apply check_sound (c := ⟨6667049, 3, [2, 2, 2, 853, 977]⟩) (verified := [2, 853, 977])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime853
    · exact prime977
  · decide +kernel

private theorem prime7002781 : Nat.Prime 7002781 := by
  apply check_sound (c := ⟨7002781, 2, [2, 2, 3, 5, 127, 919]⟩) (verified := [2, 3, 5, 127, 919])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime127
    · exact prime919
  · decide +kernel

private theorem prime7122187 : Nat.Prime 7122187 := by
  apply check_sound (c := ⟨7122187, 2, [2, 3, 3, 395677]⟩) (verified := [2, 3, 395677])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime395677
  · decide +kernel

private theorem prime7251011 : Nat.Prime 7251011 := by
  apply check_sound (c := ⟨7251011, 10, [2, 5, 13, 17, 17, 193]⟩) (verified := [2, 5, 13, 17, 193])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime17
    · exact prime193
  · decide +kernel

private theorem prime8376811 : Nat.Prime 8376811 := by
  apply check_sound (c := ⟨8376811, 11, [2, 3, 5, 13, 47, 457]⟩) (verified := [2, 3, 5, 13, 47, 457])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
    · exact prime47
    · exact prime457
  · decide +kernel

private theorem prime8527817 : Nat.Prime 8527817 := by
  apply check_sound (c := ⟨8527817, 3, [2, 2, 2, 11, 96907]⟩) (verified := [2, 11, 96907])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime96907
  · decide +kernel

private theorem prime8768251 : Nat.Prime 8768251 := by
  apply check_sound (c := ⟨8768251, 2, [2, 3, 3, 3, 3, 5, 5, 5, 433]⟩) (verified := [2, 3, 5, 433])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime433
  · decide +kernel

private theorem prime8883283 : Nat.Prime 8883283 := by
  apply check_sound (c := ⟨8883283, 2, [2, 3, 17, 17, 47, 109]⟩) (verified := [2, 3, 17, 47, 109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime47
    · exact prime109
  · decide +kernel

private theorem prime9613633 : Nat.Prime 9613633 := by
  apply check_sound (c := ⟨9613633, 5, [2, 2, 2, 2, 2, 2, 3, 7, 23, 311]⟩) (verified := [2, 3, 7, 23, 311])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime23
    · exact prime311
  · decide +kernel

private theorem prime9967481 : Nat.Prime 9967481 := by
  apply check_sound (c := ⟨9967481, 6, [2, 2, 2, 5, 249187]⟩) (verified := [2, 5, 249187])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime249187
  · decide +kernel

private theorem prime10081679 : Nat.Prime 10081679 := by
  apply check_sound (c := ⟨10081679, 11, [2, 83, 60733]⟩) (verified := [2, 83, 60733])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime83
    · exact prime60733
  · decide +kernel

private theorem prime11773919 : Nat.Prime 11773919 := by
  apply check_sound (c := ⟨11773919, 11, [2, 13, 37, 12239]⟩) (verified := [2, 13, 37, 12239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime37
    · exact prime12239
  · decide +kernel

private theorem prime12515369 : Nat.Prime 12515369 := by
  apply check_sound (c := ⟨12515369, 3, [2, 2, 2, 1564421]⟩) (verified := [2, 1564421])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime1564421
  · decide +kernel

private theorem prime12850571 : Nat.Prime 12850571 := by
  apply check_sound (c := ⟨12850571, 6, [2, 5, 1285057]⟩) (verified := [2, 5, 1285057])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1285057
  · decide +kernel

private theorem prime13334099 : Nat.Prime 13334099 := by
  apply check_sound (c := ⟨13334099, 2, [2, 6667049]⟩) (verified := [2, 6667049])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime6667049
  · decide +kernel

private theorem prime14047307 : Nat.Prime 14047307 := by
  apply check_sound (c := ⟨14047307, 6, [2, 7, 13, 79, 977]⟩) (verified := [2, 7, 13, 79, 977])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime79
    · exact prime977
  · decide +kernel

private theorem prime17016091 : Nat.Prime 17016091 := by
  apply check_sound (c := ⟨17016091, 2, [2, 3, 5, 7, 13, 23, 271]⟩) (verified := [2, 3, 5, 7, 13, 23, 271])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime13
    · exact prime23
    · exact prime271
  · decide +kernel

private theorem prime17100529 : Nat.Prime 17100529 := by
  apply check_sound (c := ⟨17100529, 11, [2, 2, 2, 2, 3, 356261]⟩) (verified := [2, 3, 356261])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime356261
  · decide +kernel

private theorem prime20143381 : Nat.Prime 20143381 := by
  apply check_sound (c := ⟨20143381, 2, [2, 2, 3, 5, 113, 2971]⟩) (verified := [2, 3, 5, 113, 2971])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime113
    · exact prime2971
  · decide +kernel

private theorem prime24221429 : Nat.Prime 24221429 := by
  apply check_sound (c := ⟨24221429, 2, [2, 2, 7, 11, 19, 4139]⟩) (verified := [2, 7, 11, 19, 4139])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime11
    · exact prime19
    · exact prime4139
  · decide +kernel

private theorem prime24723071 : Nat.Prime 24723071 := by
  apply check_sound (c := ⟨24723071, 7, [2, 5, 1279, 1933]⟩) (verified := [2, 5, 1279, 1933])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1279
    · exact prime1933
  · decide +kernel

private theorem prime25288793 : Nat.Prime 25288793 := by
  apply check_sound (c := ⟨25288793, 3, [2, 2, 2, 17, 185947]⟩) (verified := [2, 17, 185947])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime185947
  · decide +kernel

private theorem prime25791707 : Nat.Prime 25791707 := by
  apply check_sound (c := ⟨25791707, 2, [2, 41, 151, 2083]⟩) (verified := [2, 41, 151, 2083])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime151
    · exact prime2083
  · decide +kernel

private theorem prime28996351 : Nat.Prime 28996351 := by
  apply check_sound (c := ⟨28996351, 6, [2, 3, 5, 5, 61, 3169]⟩) (verified := [2, 3, 5, 61, 3169])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime61
    · exact prime3169
  · decide +kernel

private theorem prime29614877 : Nat.Prime 29614877 := by
  apply check_sound (c := ⟨29614877, 2, [2, 2, 97, 127, 601]⟩) (verified := [2, 97, 127, 601])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime97
    · exact prime127
    · exact prime601
  · decide +kernel

private theorem prime29846623 : Nat.Prime 29846623 := by
  apply check_sound (c := ⟨29846623, 5, [2, 3, 13, 382649]⟩) (verified := [2, 3, 13, 382649])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime382649
  · decide +kernel

private theorem prime40429703 : Nat.Prime 40429703 := by
  apply check_sound (c := ⟨40429703, 5, [2, 61, 331391]⟩) (verified := [2, 61, 331391])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime61
    · exact prime331391
  · decide +kernel

private theorem prime42715741 : Nat.Prime 42715741 := by
  apply check_sound (c := ⟨42715741, 7, [2, 2, 3, 5, 711929]⟩) (verified := [2, 3, 5, 711929])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime711929
  · decide +kernel

private theorem prime44128979 : Nat.Prime 44128979 := by
  apply check_sound (c := ⟨44128979, 2, [2, 3167, 6967]⟩) (verified := [2, 3167, 6967])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3167
    · exact prime6967
  · decide +kernel

private theorem prime44146667 : Nat.Prime 44146667 := by
  apply check_sound (c := ⟨44146667, 2, [2, 31, 269, 2647]⟩) (verified := [2, 31, 269, 2647])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime31
    · exact prime269
    · exact prime2647
  · decide +kernel

private theorem prime46692343 : Nat.Prime 46692343 := by
  apply check_sound (c := ⟨46692343, 5, [2, 3, 3, 3, 864673]⟩) (verified := [2, 3, 864673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime864673
  · decide +kernel

private theorem prime49120717 : Nat.Prime 49120717 := by
  apply check_sound (c := ⟨49120717, 2, [2, 2, 3, 557, 7349]⟩) (verified := [2, 3, 557, 7349])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime557
    · exact prime7349
  · decide +kernel

private theorem prime51159737 : Nat.Prime 51159737 := by
  apply check_sound (c := ⟨51159737, 3, [2, 2, 2, 6394967]⟩) (verified := [2, 6394967])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime6394967
  · decide +kernel

private theorem prime51904781 : Nat.Prime 51904781 := by
  apply check_sound (c := ⟨51904781, 7, [2, 2, 5, 29, 89491]⟩) (verified := [2, 5, 29, 89491])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime29
    · exact prime89491
  · decide +kernel

private theorem prime56627509 : Nat.Prime 56627509 := by
  apply check_sound (c := ⟨56627509, 2, [2, 2, 3, 7, 389, 1733]⟩) (verified := [2, 3, 7, 389, 1733])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime389
    · exact prime1733
  · decide +kernel

private theorem prime60494591 : Nat.Prime 60494591 := by
  apply check_sound (c := ⟨60494591, 11, [2, 5, 13, 107, 4349]⟩) (verified := [2, 5, 13, 107, 4349])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime107
    · exact prime4349
  · decide +kernel

private theorem prime63734261 : Nat.Prime 63734261 := by
  apply check_sound (c := ⟨63734261, 2, [2, 2, 5, 113, 28201]⟩) (verified := [2, 5, 113, 28201])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime113
    · exact prime28201
  · decide +kernel

private theorem prime82437697 : Nat.Prime 82437697 := by
  apply check_sound (c := ⟨82437697, 7, [2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 4337]⟩) (verified := [2, 3, 11, 4337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime4337
  · decide +kernel

private theorem prime88257959 : Nat.Prime 88257959 := by
  apply check_sound (c := ⟨88257959, 11, [2, 44128979]⟩) (verified := [2, 44128979])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime44128979
  · decide +kernel

private theorem prime112002383 : Nat.Prime 112002383 := by
  apply check_sound (c := ⟨112002383, 5, [2, 3517, 15923]⟩) (verified := [2, 3517, 15923])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3517
    · exact prime15923
  · decide +kernel

private theorem prime113879309 : Nat.Prime 113879309 := by
  apply check_sound (c := ⟨113879309, 3, [2, 2, 43, 47, 14087]⟩) (verified := [2, 43, 47, 14087])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime43
    · exact prime47
    · exact prime14087
  · decide +kernel

private theorem prime149871017 : Nat.Prime 149871017 := by
  apply check_sound (c := ⟨149871017, 3, [2, 2, 2, 37, 89, 5689]⟩) (verified := [2, 37, 89, 5689])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime37
    · exact prime89
    · exact prime5689
  · decide +kernel

private theorem prime154810153 : Nat.Prime 154810153 := by
  apply check_sound (c := ⟨154810153, 5, [2, 2, 2, 3, 3, 7, 307163]⟩) (verified := [2, 3, 7, 307163])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime307163
  · decide +kernel

private theorem prime166562203 : Nat.Prime 166562203 := by
  apply check_sound (c := ⟨166562203, 2, [2, 3, 73, 163, 2333]⟩) (verified := [2, 3, 73, 163, 2333])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime73
    · exact prime163
    · exact prime2333
  · decide +kernel

private theorem prime177794359 : Nat.Prime 177794359 := by
  apply check_sound (c := ⟨177794359, 3, [2, 3, 7, 4233199]⟩) (verified := [2, 3, 7, 4233199])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime4233199
  · decide +kernel

private theorem prime182631863 : Nat.Prime 182631863 := by
  apply check_sound (c := ⟨182631863, 5, [2, 7, 541, 24113]⟩) (verified := [2, 7, 541, 24113])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime541
    · exact prime24113
  · decide +kernel

private theorem prime209996879 : Nat.Prime 209996879 := by
  apply check_sound (c := ⟨209996879, 7, [2, 7, 13, 197, 5857]⟩) (verified := [2, 7, 13, 197, 5857])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime13
    · exact prime197
    · exact prime5857
  · decide +kernel

private theorem prime218895377 : Nat.Prime 218895377 := by
  apply check_sound (c := ⟨218895377, 5, [2, 2, 2, 2, 7, 1954423]⟩) (verified := [2, 7, 1954423])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime1954423
  · decide +kernel

private theorem prime225276643 : Nat.Prime 225276643 := by
  apply check_sound (c := ⟨225276643, 5, [2, 3, 3, 12515369]⟩) (verified := [2, 3, 12515369])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime12515369
  · decide +kernel

private theorem prime242958197 : Nat.Prime 242958197 := by
  apply check_sound (c := ⟨242958197, 2, [2, 2, 13, 4672273]⟩) (verified := [2, 13, 4672273])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime4672273
  · decide +kernel

private theorem prime252735313 : Nat.Prime 252735313 := by
  apply check_sound (c := ⟨252735313, 5, [2, 2, 2, 2, 3, 31, 31, 5479]⟩) (verified := [2, 3, 31, 5479])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime5479
  · decide +kernel

private theorem prime254857303 : Nat.Prime 254857303 := by
  apply check_sound (c := ⟨254857303, 10, [2, 3, 3, 7, 17, 43, 2767]⟩) (verified := [2, 3, 7, 17, 43, 2767])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime17
    · exact prime43
    · exact prime2767
  · decide +kernel

private theorem prime261036397 : Nat.Prime 261036397 := by
  apply check_sound (c := ⟨261036397, 2, [2, 2, 3, 3, 7251011]⟩) (verified := [2, 3, 7251011])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7251011
  · decide +kernel

private theorem prime263157929 : Nat.Prime 263157929 := by
  apply check_sound (c := ⟨263157929, 3, [2, 2, 2, 11, 1091, 2741]⟩) (verified := [2, 11, 1091, 2741])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime1091
    · exact prime2741
  · decide +kernel

private theorem prime287603443 : Nat.Prime 287603443 := by
  apply check_sound (c := ⟨287603443, 7, [2, 3, 3, 7, 7, 7, 37, 1259]⟩) (verified := [2, 3, 7, 37, 1259])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime37
    · exact prime1259
  · decide +kernel

private theorem prime288889417 : Nat.Prime 288889417 := by
  apply check_sound (c := ⟨288889417, 5, [2, 2, 2, 3, 3, 3, 3, 29, 15373]⟩) (verified := [2, 3, 29, 15373])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime15373
  · decide +kernel

private theorem prime297355561 : Nat.Prime 297355561 := by
  apply check_sound (c := ⟨297355561, 19, [2, 2, 2, 3, 5, 29, 85447]⟩) (verified := [2, 3, 5, 29, 85447])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime85447
  · decide +kernel

private theorem prime304439617 : Nat.Prime 304439617 := by
  apply check_sound (c := ⟨304439617, 7, [2, 2, 2, 2, 2, 2, 3, 3, 13, 109, 373]⟩) (verified := [2, 3, 13, 109, 373])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime109
    · exact prime373
  · decide +kernel

private theorem prime348940819 : Nat.Prime 348940819 := by
  apply check_sound (c := ⟨348940819, 19, [2, 3, 3, 3, 29, 222823]⟩) (verified := [2, 3, 29, 222823])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime222823
  · decide +kernel

private theorem prime354043103 : Nat.Prime 354043103 := by
  apply check_sound (c := ⟨354043103, 5, [2, 7, 25288793]⟩) (verified := [2, 7, 25288793])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime25288793
  · decide +kernel

private theorem prime426691169 : Nat.Prime 426691169 := by
  apply check_sound (c := ⟨426691169, 3, [2, 2, 2, 2, 2, 13334099]⟩) (verified := [2, 13334099])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime13334099
  · decide +kernel

private theorem prime469056377 : Nat.Prime 469056377 := by
  apply check_sound (c := ⟨469056377, 3, [2, 2, 2, 211, 269, 1033]⟩) (verified := [2, 211, 269, 1033])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime211
    · exact prime269
    · exact prime1033
  · decide +kernel

private theorem prime538213331 : Nat.Prime 538213331 := by
  apply check_sound (c := ⟨538213331, 2, [2, 5, 149, 361217]⟩) (verified := [2, 5, 149, 361217])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime149
    · exact prime361217
  · decide +kernel

private theorem prime711177437 : Nat.Prime 711177437 := by
  apply check_sound (c := ⟨711177437, 2, [2, 2, 177794359]⟩) (verified := [2, 177794359])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime177794359
  · decide +kernel

private theorem prime848938423 : Nat.Prime 848938423 := by
  apply check_sound (c := ⟨848938423, 5, [2, 3, 43, 3290459]⟩) (verified := [2, 3, 43, 3290459])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime3290459
  · decide +kernel

private theorem prime889776841 : Nat.Prime 889776841 := by
  apply check_sound (c := ⟨889776841, 22, [2, 2, 2, 3, 5, 19, 29, 13457]⟩) (verified := [2, 3, 5, 19, 29, 13457])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
    · exact prime29
    · exact prime13457
  · decide +kernel

private theorem prime1225391039 : Nat.Prime 1225391039 := by
  apply check_sound (c := ⟨1225391039, 11, [2, 43, 401, 35533]⟩) (verified := [2, 43, 401, 35533])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime43
    · exact prime401
    · exact prime35533
  · decide +kernel

private theorem prime1245053039 : Nat.Prime 1245053039 := by
  apply check_sound (c := ⟨1245053039, 19, [2, 17, 17, 2154071]⟩) (verified := [2, 17, 2154071])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime2154071
  · decide +kernel

private theorem prime1255902607 : Nat.Prime 1255902607 := by
  apply check_sound (c := ⟨1255902607, 3, [2, 3, 3, 7, 9967481]⟩) (verified := [2, 3, 7, 9967481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime9967481
  · decide +kernel

private theorem prime1383305983 : Nat.Prime 1383305983 := by
  apply check_sound (c := ⟨1383305983, 3, [2, 3, 19, 857, 14159]⟩) (verified := [2, 3, 19, 857, 14159])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime857
    · exact prime14159
  · decide +kernel

private theorem prime1647057173 : Nat.Prime 1647057173 := by
  apply check_sound (c := ⟨1647057173, 2, [2, 2, 17, 24221429]⟩) (verified := [2, 17, 24221429])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime24221429
  · decide +kernel

private theorem prime1784133367 : Nat.Prime 1784133367 := by
  apply check_sound (c := ⟨1784133367, 6, [2, 3, 297355561]⟩) (verified := [2, 3, 297355561])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime297355561
  · decide +kernel

private theorem prime2034698821 : Nat.Prime 2034698821 := by
  apply check_sound (c := ⟨2034698821, 14, [2, 2, 3, 5, 7, 11, 37, 11903]⟩) (verified := [2, 3, 5, 7, 11, 37, 11903])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime11
    · exact prime37
    · exact prime11903
  · decide +kernel

private theorem prime2081511139 : Nat.Prime 2081511139 := by
  apply check_sound (c := ⟨2081511139, 7, [2, 3, 7, 103, 131, 3673]⟩) (verified := [2, 3, 7, 103, 131, 3673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime103
    · exact prime131
    · exact prime3673
  · decide +kernel

private theorem prime2377700783 : Nat.Prime 2377700783 := by
  apply check_sound (c := ⟨2377700783, 5, [2, 41, 28996351]⟩) (verified := [2, 41, 28996351])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime28996351
  · decide +kernel

private theorem prime2610363971 : Nat.Prime 2610363971 := by
  apply check_sound (c := ⟨2610363971, 2, [2, 5, 261036397]⟩) (verified := [2, 5, 261036397])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime261036397
  · decide +kernel

private theorem prime2939956307 : Nat.Prime 2939956307 := by
  apply check_sound (c := ⟨2939956307, 2, [2, 7, 209996879]⟩) (verified := [2, 7, 209996879])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime209996879
  · decide +kernel

private theorem prime3137245889 : Nat.Prime 3137245889 := by
  apply check_sound (c := ⟨3137245889, 6, [2, 2, 2, 2, 2, 2, 7, 7002781]⟩) (verified := [2, 7, 7002781])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime7002781
  · decide +kernel

private theorem prime3683715521 : Nat.Prime 3683715521 := by
  apply check_sound (c := ⟨3683715521, 7, [2, 2, 2, 2, 2, 2, 5, 41, 280771]⟩) (verified := [2, 5, 41, 280771])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime41
    · exact prime280771
  · decide +kernel

private theorem prime5338661047 : Nat.Prime 5338661047 := by
  apply check_sound (c := ⟨5338661047, 3, [2, 3, 889776841]⟩) (verified := [2, 3, 889776841])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime889776841
  · decide +kernel

private theorem prime5916779419 : Nat.Prime 5916779419 := by
  apply check_sound (c := ⟨5916779419, 2, [2, 3, 11, 79, 1134787]⟩) (verified := [2, 3, 11, 79, 1134787])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime79
    · exact prime1134787
  · decide +kernel

private theorem prime6050066629 : Nat.Prime 6050066629 := by
  apply check_sound (c := ⟨6050066629, 2, [2, 2, 3, 10831, 46549]⟩) (verified := [2, 3, 10831, 46549])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime10831
    · exact prime46549
  · decide +kernel

private theorem prime6919632761 : Nat.Prime 6919632761 := by
  apply check_sound (c := ⟨6919632761, 6, [2, 2, 2, 5, 31, 5580349]⟩) (verified := [2, 5, 31, 5580349])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime31
    · exact prime5580349
  · decide +kernel

private theorem prime7187482909 : Nat.Prime 7187482909 := by
  apply check_sound (c := ⟨7187482909, 2, [2, 2, 3, 3, 2309, 86467]⟩) (verified := [2, 3, 2309, 86467])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2309
    · exact prime86467
  · decide +kernel

private theorem prime7676698019 : Nat.Prime 7676698019 := by
  apply check_sound (c := ⟨7676698019, 2, [2, 11, 348940819]⟩) (verified := [2, 11, 348940819])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime348940819
  · decide +kernel

private theorem prime8383574257 : Nat.Prime 8383574257 := by
  apply check_sound (c := ⟨8383574257, 10, [2, 2, 2, 2, 3, 37, 4720481]⟩) (verified := [2, 3, 37, 4720481])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime37
    · exact prime4720481
  · decide +kernel

private theorem prime12694432547 : Nat.Prime 12694432547 := by
  apply check_sound (c := ⟨12694432547, 2, [2, 41, 154810153]⟩) (verified := [2, 41, 154810153])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime41
    · exact prime154810153
  · decide +kernel

private theorem prime13338412621 : Nat.Prime 13338412621 := by
  apply check_sound (c := ⟨13338412621, 6, [2, 2, 3, 5, 13, 17100529]⟩) (verified := [2, 3, 5, 13, 17100529])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
    · exact prime17100529
  · decide +kernel

private theorem prime13849533097 : Nat.Prime 13849533097 := by
  apply check_sound (c := ⟨13849533097, 15, [2, 2, 2, 3, 7, 82437697]⟩) (verified := [2, 3, 7, 82437697])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime82437697
  · decide +kernel

private theorem prime14223548741 : Nat.Prime 14223548741 := by
  apply check_sound (c := ⟨14223548741, 2, [2, 2, 5, 711177437]⟩) (verified := [2, 5, 711177437])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime711177437
  · decide +kernel

private theorem prime18035203073 : Nat.Prime 18035203073 := by
  apply check_sound (c := ⟨18035203073, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 23, 59, 12979]⟩) (verified := [2, 23, 59, 12979])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime23
    · exact prime59
    · exact prime12979
  · decide +kernel

private theorem prime18054552553 : Nat.Prime 18054552553 := by
  apply check_sound (c := ⟨18054552553, 10, [2, 2, 2, 3, 19, 47, 107, 7873]⟩) (verified := [2, 3, 19, 47, 107, 7873])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime47
    · exact prime107
    · exact prime7873
  · decide +kernel

private theorem prime20335513193 : Nat.Prime 20335513193 := by
  apply check_sound (c := ⟨20335513193, 3, [2, 2, 2, 19, 827, 161773]⟩) (verified := [2, 19, 827, 161773])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime827
    · exact prime161773
  · decide +kernel

private theorem prime22685425519 : Nat.Prime 22685425519 := by
  apply check_sound (c := ⟨22685425519, 3, [2, 3, 7, 5987, 90217]⟩) (verified := [2, 3, 7, 5987, 90217])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime5987
    · exact prime90217
  · decide +kernel

private theorem prime28024674941 : Nat.Prime 28024674941 := by
  apply check_sound (c := ⟨28024674941, 2, [2, 2, 5, 25247, 55501]⟩) (verified := [2, 5, 25247, 55501])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime25247
    · exact prime55501
  · decide +kernel

private theorem prime30466844339 : Nat.Prime 30466844339 := by
  apply check_sound (c := ⟨30466844339, 6, [2, 7, 17, 23, 5565737]⟩) (verified := [2, 7, 17, 23, 5565737])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime17
    · exact prime23
    · exact prime5565737
  · decide +kernel

private theorem prime33810375857 : Nat.Prime 33810375857 := by
  apply check_sound (c := ⟨33810375857, 3, [2, 2, 2, 2, 241, 8768251]⟩) (verified := [2, 241, 8768251])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime241
    · exact prime8768251
  · decide +kernel

private theorem prime38795418047 : Nat.Prime 38795418047 := by
  apply check_sound (c := ⟨38795418047, 5, [2, 7, 11, 1427, 176537]⟩) (verified := [2, 7, 11, 1427, 176537])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime11
    · exact prime1427
    · exact prime176537
  · decide +kernel

private theorem prime50776179761 : Nat.Prime 50776179761 := by
  apply check_sound (c := ⟨50776179761, 6, [2, 2, 2, 2, 5, 2153, 294799]⟩) (verified := [2, 5, 2153, 294799])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime2153
    · exact prime294799
  · decide +kernel

private theorem prime51627642917 : Nat.Prime 51627642917 := by
  apply check_sound (c := ⟨51627642917, 2, [2, 2, 19, 31, 3833, 5717]⟩) (verified := [2, 19, 31, 3833, 5717])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime31
    · exact prime3833
    · exact prime5717
  · decide +kernel

private theorem prime54181213549 : Nat.Prime 54181213549 := by
  apply check_sound (c := ⟨54181213549, 2, [2, 2, 3, 7, 7, 11, 8376811]⟩) (verified := [2, 3, 7, 11, 8376811])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime11
    · exact prime8376811
  · decide +kernel

private theorem prime86265746023 : Nat.Prime 86265746023 := by
  apply check_sound (c := ⟨86265746023, 3, [2, 3, 277, 51904781]⟩) (verified := [2, 3, 277, 51904781])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime277
    · exact prime51904781
  · decide +kernel

private theorem prime101462178437 : Nat.Prime 101462178437 := by
  apply check_sound (c := ⟨101462178437, 2, [2, 2, 7103, 3571103]⟩) (verified := [2, 7103, 3571103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime7103
    · exact prime3571103
  · decide +kernel

private theorem prime115709686789 : Nat.Prime 115709686789 := by
  apply check_sound (c := ⟨115709686789, 2, [2, 2, 3, 17, 59, 9613633]⟩) (verified := [2, 3, 17, 59, 9613633])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime59
    · exact prime9613633
  · decide +kernel

private theorem prime136827825653 : Nat.Prime 136827825653 := by
  apply check_sound (c := ⟨136827825653, 5, [2, 2, 7, 19, 6373, 40357]⟩) (verified := [2, 7, 19, 6373, 40357])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime19
    · exact prime6373
    · exact prime40357
  · decide +kernel

private theorem prime209613811987 : Nat.Prime 209613811987 := by
  apply check_sound (c := ⟨209613811987, 5, [2, 3, 3, 3, 19, 67, 73, 41771]⟩) (verified := [2, 3, 19, 67, 73, 41771])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime67
    · exact prime73
    · exact prime41771
  · decide +kernel

private theorem prime251940616069 : Nat.Prime 251940616069 := by
  apply check_sound (c := ⟨251940616069, 2, [2, 2, 3, 73, 287603443]⟩) (verified := [2, 3, 73, 287603443])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime73
    · exact prime287603443
  · decide +kernel

private theorem prime536592214387 : Nat.Prime 536592214387 := by
  apply check_sound (c := ⟨536592214387, 3, [2, 3, 3, 3, 19, 19, 5059, 5441]⟩) (verified := [2, 3, 19, 5059, 5441])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime5059
    · exact prime5441
  · decide +kernel

private theorem prime560552923867 : Nat.Prime 560552923867 := by
  apply check_sound (c := ⟨560552923867, 2, [2, 3, 13, 809, 8883283]⟩) (verified := [2, 3, 13, 809, 8883283])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime809
    · exact prime8883283
  · decide +kernel

private theorem prime1114961055959 : Nat.Prime 1114961055959 := by
  apply check_sound (c := ⟨1114961055959, 7, [2, 22549, 24723071]⟩) (verified := [2, 22549, 24723071])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime22549
    · exact prime24723071
  · decide +kernel

private theorem prime1140632268473 : Nat.Prime 1140632268473 := by
  apply check_sound (c := ⟨1140632268473, 3, [2, 2, 2, 19, 67, 112002383]⟩) (verified := [2, 19, 67, 112002383])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime19
    · exact prime67
    · exact prime112002383
  · decide +kernel

private theorem prime1395157226863 : Nat.Prime 1395157226863 := by
  apply check_sound (c := ⟨1395157226863, 3, [2, 3, 7, 32771, 1013641]⟩) (verified := [2, 3, 7, 32771, 1013641])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime32771
    · exact prime1013641
  · decide +kernel

private theorem prime2167881241627 : Nat.Prime 2167881241627 := by
  apply check_sound (c := ⟨2167881241627, 2, [2, 3, 3, 3, 3, 3, 3, 3, 17, 463, 62969]⟩) (verified := [2, 3, 17, 463, 62969])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime463
    · exact prime62969
  · decide +kernel

private theorem prime2635785745303 : Nat.Prime 2635785745303 := by
  apply check_sound (c := ⟨2635785745303, 3, [2, 3, 43, 61, 1877, 89227]⟩) (verified := [2, 3, 43, 61, 1877, 89227])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime61
    · exact prime1877
    · exact prime89227
  · decide +kernel

private theorem prime3033110973337 : Nat.Prime 3033110973337 := by
  apply check_sound (c := ⟨3033110973337, 10, [2, 2, 2, 3, 183191, 689879]⟩) (verified := [2, 3, 183191, 689879])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime183191
    · exact prime689879
  · decide +kernel

private theorem prime4026956147527 : Nat.Prime 4026956147527 := by
  apply check_sound (c := ⟨4026956147527, 6, [2, 3, 13, 51627642917]⟩) (verified := [2, 3, 13, 51627642917])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime51627642917
  · decide +kernel

private theorem prime4352877643867 : Nat.Prime 4352877643867 := by
  apply check_sound (c := ⟨4352877643867, 3, [2, 3, 2383, 304439617]⟩) (verified := [2, 3, 2383, 304439617])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2383
    · exact prime304439617
  · decide +kernel

private theorem prime5296043157917 : Nat.Prime 5296043157917 := by
  apply check_sound (c := ⟨5296043157917, 2, [2, 2, 7, 63059, 2999483]⟩) (verified := [2, 7, 63059, 2999483])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime63059
    · exact prime2999483
  · decide +kernel

private theorem prime6434502828521 : Nat.Prime 6434502828521 := by
  apply check_sound (c := ⟨6434502828521, 3, [2, 2, 2, 5, 13, 29, 426691169]⟩) (verified := [2, 5, 13, 29, 426691169])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime13
    · exact prime29
    · exact prime426691169
  · decide +kernel

private theorem prime7180315019117 : Nat.Prime 7180315019117 := by
  apply check_sound (c := ⟨7180315019117, 2, [2, 2, 43, 89, 469056377]⟩) (verified := [2, 43, 89, 469056377])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime43
    · exact prime89
    · exact prime469056377
  · decide +kernel

private theorem prime7418437157221 : Nat.Prime 7418437157221 := by
  apply check_sound (c := ⟨7418437157221, 2, [2, 2, 3, 5, 827, 6211, 24071]⟩) (verified := [2, 3, 5, 827, 6211, 24071])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime827
    · exact prime6211
    · exact prime24071
  · decide +kernel

private theorem prime7760284338619 : Nat.Prime 7760284338619 := by
  apply check_sound (c := ⟨7760284338619, 3, [2, 3, 3, 7, 19, 55229, 58693]⟩) (verified := [2, 3, 7, 19, 55229, 58693])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime55229
    · exact prime58693
  · decide +kernel

private theorem prime9645877472989 : Nat.Prime 9645877472989 := by
  apply check_sound (c := ⟨9645877472989, 2, [2, 2, 3, 97, 487, 17016091]⟩) (verified := [2, 3, 97, 487, 17016091])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime97
    · exact prime487
    · exact prime17016091
  · decide +kernel

private theorem prime11106200594473 : Nat.Prime 11106200594473 := by
  apply check_sound (c := ⟨11106200594473, 5, [2, 2, 2, 3, 1831, 252735313]⟩) (verified := [2, 3, 1831, 252735313])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime1831
    · exact prime252735313
  · decide +kernel

private theorem prime15288638477383 : Nat.Prime 15288638477383 := by
  apply check_sound (c := ⟨15288638477383, 3, [2, 3, 3, 61, 521, 3967, 6737]⟩) (verified := [2, 3, 61, 521, 3967, 6737])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime61
    · exact prime521
    · exact prime3967
    · exact prime6737
  · decide +kernel

private theorem prime19685947431673 : Nat.Prime 19685947431673 := by
  apply check_sound (c := ⟨19685947431673, 10, [2, 2, 2, 3, 3, 3, 31, 2939956307]⟩) (verified := [2, 3, 31, 2939956307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime2939956307
  · decide +kernel

private theorem prime23157200745733 : Nat.Prime 23157200745733 := by
  apply check_sound (c := ⟨23157200745733, 5, [2, 2, 3, 107, 18035203073]⟩) (verified := [2, 3, 107, 18035203073])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime107
    · exact prime18035203073
  · decide +kernel

private theorem prime24792111501049 : Nat.Prime 24792111501049 := by
  apply check_sound (c := ⟨24792111501049, 11, [2, 2, 2, 3, 3, 281, 1225391039]⟩) (verified := [2, 3, 281, 1225391039])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime281
    · exact prime1225391039
  · decide +kernel

private theorem prime24808246454557 : Nat.Prime 24808246454557 := by
  apply check_sound (c := ⟨24808246454557, 2, [2, 2, 3, 3, 47, 8419, 1741547]⟩) (verified := [2, 3, 47, 8419, 1741547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime8419
    · exact prime1741547
  · decide +kernel

private theorem prime27190156144819 : Nat.Prime 27190156144819 := by
  apply check_sound (c := ⟨27190156144819, 2, [2, 3, 251, 18054552553]⟩) (verified := [2, 3, 251, 18054552553])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime251
    · exact prime18054552553
  · decide +kernel

private theorem prime33724524590681 : Nat.Prime 33724524590681 := by
  apply check_sound (c := ⟨33724524590681, 3, [2, 2, 2, 5, 7, 11, 181, 60494591]⟩) (verified := [2, 5, 7, 11, 181, 60494591])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime11
    · exact prime181
    · exact prime60494591
  · decide +kernel

private theorem prime48438004912807 : Nat.Prime 48438004912807 := by
  apply check_sound (c := ⟨48438004912807, 5, [2, 3, 149, 54181213549]⟩) (verified := [2, 3, 149, 54181213549])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime149
    · exact prime54181213549
  · decide +kernel

private theorem prime50314782783709 : Nat.Prime 50314782783709 := by
  apply check_sound (c := ⟨50314782783709, 2, [2, 2, 3, 3, 17, 1607, 51159737]⟩) (verified := [2, 3, 17, 1607, 51159737])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime1607
    · exact prime51159737
  · decide +kernel

private theorem prime72056497921907 : Nat.Prime 72056497921907 := by
  apply check_sound (c := ⟨72056497921907, 2, [2, 17, 149, 14223548741]⟩) (verified := [2, 17, 149, 14223548741])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime149
    · exact prime14223548741
  · decide +kernel

private theorem prime74184371572211 : Nat.Prime 74184371572211 := by
  apply check_sound (c := ⟨74184371572211, 2, [2, 5, 7418437157221]⟩) (verified := [2, 5, 7418437157221])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7418437157221
  · decide +kernel

private theorem prime125495773971109 : Nat.Prime 125495773971109 := by
  apply check_sound (c := ⟨125495773971109, 6, [2, 2, 3, 461, 22685425519]⟩) (verified := [2, 3, 461, 22685425519])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime461
    · exact prime22685425519
  · decide +kernel

private theorem prime126004937461523 : Nat.Prime 126004937461523 := by
  apply check_sound (c := ⟨126004937461523, 2, [2, 7, 709, 12694432547]⟩) (verified := [2, 7, 709, 12694432547])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime709
    · exact prime12694432547
  · decide +kernel

private theorem prime146775034151657 : Nat.Prime 146775034151657 := by
  apply check_sound (c := ⟨146775034151657, 3, [2, 2, 2, 71, 127, 2034698821]⟩) (verified := [2, 71, 127, 2034698821])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime71
    · exact prime127
    · exact prime2034698821
  · decide +kernel

private theorem prime168690287699393 : Nat.Prime 168690287699393 := by
  apply check_sound (c := ⟨168690287699393, 3, [2, 2, 2, 2, 2, 2, 2635785745303]⟩) (verified := [2, 2635785745303])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime2635785745303
  · decide +kernel

private theorem prime183463661728597 : Nat.Prime 183463661728597 := by
  apply check_sound (c := ⟨183463661728597, 2, [2, 2, 3, 15288638477383]⟩) (verified := [2, 3, 15288638477383])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime15288638477383
  · decide +kernel

private theorem prime216090430524373 : Nat.Prime 216090430524373 := by
  apply check_sound (c := ⟨216090430524373, 2, [2, 2, 3, 43, 408677, 1024721]⟩) (verified := [2, 3, 43, 408677, 1024721])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime408677
    · exact prime1024721
  · decide +kernel

private theorem prime304045252775053 : Nat.Prime 304045252775053 := by
  apply check_sound (c := ⟨304045252775053, 2, [2, 2, 3, 515813, 49120717]⟩) (verified := [2, 3, 515813, 49120717])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime515813
    · exact prime49120717
  · decide +kernel

private theorem prime378398338073887 : Nat.Prime 378398338073887 := by
  apply check_sound (c := ⟨378398338073887, 5, [2, 3, 13, 103, 739, 63734261]⟩) (verified := [2, 3, 13, 103, 739, 63734261])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime103
    · exact prime739
    · exact prime63734261
  · decide +kernel

private theorem prime381316681137979 : Nat.Prime 381316681137979 := by
  apply check_sound (c := ⟨381316681137979, 3, [2, 3, 3, 19, 1114961055959]⟩) (verified := [2, 3, 19, 1114961055959])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime19
    · exact prime1114961055959
  · decide +kernel

private theorem prime418745181953041 : Nat.Prime 418745181953041 := by
  apply check_sound (c := ⟨418745181953041, 7, [2, 2, 2, 2, 3, 5, 53, 373, 88257959]⟩) (verified := [2, 3, 5, 53, 373, 88257959])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime53
    · exact prime373
    · exact prime88257959
  · decide +kernel

private theorem prime582564747370871 : Nat.Prime 582564747370871 := by
  apply check_sound (c := ⟨582564747370871, 13, [2, 5, 11, 5296043157917]⟩) (verified := [2, 5, 11, 5296043157917])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime11
    · exact prime5296043157917
  · decide +kernel

private theorem prime685210128105697 : Nat.Prime 685210128105697 := by
  apply check_sound (c := ⟨685210128105697, 5, [2, 2, 2, 2, 2, 3, 43, 12917, 12850571]⟩) (verified := [2, 3, 43, 12917, 12850571])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime12917
    · exact prime12850571
  · decide +kernel

private theorem prime984637691108857 : Nat.Prime 984637691108857 := by
  apply check_sound (c := ⟨984637691108857, 5, [2, 2, 2, 3, 3, 10889, 1255902607]⟩) (verified := [2, 3, 10889, 1255902607])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime10889
    · exact prime1255902607
  · decide +kernel

private theorem prime1859837357818129 : Nat.Prime 1859837357818129 := by
  apply check_sound (c := ⟨1859837357818129, 11, [2, 2, 2, 2, 3, 13, 509, 72031, 81293]⟩) (verified := [2, 3, 13, 509, 72031, 81293])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime509
    · exact prime72031
    · exact prime81293
  · decide +kernel

private theorem prime2716618614266213 : Nat.Prime 2716618614266213 := by
  apply check_sound (c := ⟨2716618614266213, 2, [2, 2, 17, 431, 262007, 353777]⟩) (verified := [2, 17, 431, 262007, 353777])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime431
    · exact prime262007
    · exact prime353777
  · decide +kernel

private theorem prime3167902648743559 : Nat.Prime 3167902648743559 := by
  apply check_sound (c := ⟨3167902648743559, 3, [2, 3, 11, 17, 41, 19081, 3609059]⟩) (verified := [2, 3, 11, 17, 41, 19081, 3609059])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime17
    · exact prime41
    · exact prime19081
    · exact prime3609059
  · decide +kernel

private theorem prime3283933243473271 : Nat.Prime 3283933243473271 := by
  apply check_sound (c := ⟨3283933243473271, 3, [2, 3, 3, 5, 43, 304523, 2786527]⟩) (verified := [2, 3, 5, 43, 304523, 2786527])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime43
    · exact prime304523
    · exact prime2786527
  · decide +kernel

private theorem prime3706273629228097 : Nat.Prime 3706273629228097 := by
  apply check_sound (c := ⟨3706273629228097, 5, [2, 2, 2, 2, 2, 2, 3, 3, 6434502828521]⟩) (verified := [2, 3, 6434502828521])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime6434502828521
  · decide +kernel

private theorem prime4118168911456463 : Nat.Prime 4118168911456463 := by
  apply check_sound (c := ⟨4118168911456463, 5, [2, 83, 24808246454557]⟩) (verified := [2, 83, 24808246454557])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime83
    · exact prime24808246454557
  · decide +kernel

private theorem prime5133199370532469 : Nat.Prime 5133199370532469 := by
  apply check_sound (c := ⟨5133199370532469, 2, [2, 2, 3, 136351, 3137245889]⟩) (verified := [2, 3, 136351, 3137245889])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime136351
    · exact prime3137245889
  · decide +kernel

private theorem prime5648571525588883 : Nat.Prime 5648571525588883 := by
  apply check_sound (c := ⟨5648571525588883, 2, [2, 3, 11, 37, 196459, 11773919]⟩) (verified := [2, 3, 11, 37, 196459, 11773919])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime37
    · exact prime196459
    · exact prime11773919
  · decide +kernel

private theorem prime6054373409182193 : Nat.Prime 6054373409182193 := by
  apply check_sound (c := ⟨6054373409182193, 3, [2, 2, 2, 2, 378398338073887]⟩) (verified := [2, 378398338073887])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime378398338073887
  · decide +kernel

private theorem prime6126972177246589 : Nat.Prime 6126972177246589 := by
  apply check_sound (c := ⟨6126972177246589, 2, [2, 2, 3, 3, 31, 61, 163, 4271, 129281]⟩) (verified := [2, 3, 31, 61, 163, 4271, 129281])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime61
    · exact prime163
    · exact prime4271
    · exact prime129281
  · decide +kernel

private theorem prime6300246873076151 : Nat.Prime 6300246873076151 := by
  apply check_sound (c := ⟨6300246873076151, 7, [2, 5, 5, 126004937461523]⟩) (verified := [2, 5, 126004937461523])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime126004937461523
  · decide +kernel

private theorem prime8800125004044947 : Nat.Prime 8800125004044947 := by
  apply check_sound (c := ⟨8800125004044947, 2, [2, 11, 13, 79, 219031, 1778239]⟩) (verified := [2, 11, 13, 79, 219031, 1778239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime13
    · exact prime79
    · exact prime219031
    · exact prime1778239
  · decide +kernel

private theorem prime11668883248316143 : Nat.Prime 11668883248316143 := by
  apply check_sound (c := ⟨11668883248316143, 5, [2, 3, 3, 3, 216090430524373]⟩) (verified := [2, 3, 216090430524373])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime216090430524373
  · decide +kernel

private theorem prime29174574093739387 : Nat.Prime 29174574093739387 := by
  apply check_sound (c := ⟨29174574093739387, 2, [2, 3, 13, 19, 19685947431673]⟩) (verified := [2, 3, 13, 19, 19685947431673])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime19
    · exact prime19685947431673
  · decide +kernel

private theorem prime31707725172597443 : Nat.Prime 31707725172597443 := by
  apply check_sound (c := ⟨31707725172597443, 2, [2, 20183, 92111, 8527817]⟩) (verified := [2, 20183, 92111, 8527817])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime20183
    · exact prime92111
    · exact prime8527817
  · decide +kernel

private theorem prime33718700176944407 : Nat.Prime 33718700176944407 := by
  apply check_sound (c := ⟨33718700176944407, 5, [2, 13, 38317, 174281, 194203]⟩) (verified := [2, 13, 38317, 174281, 194203])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime13
    · exact prime38317
    · exact prime174281
    · exact prime194203
  · decide +kernel

private theorem prime44787064229133661 : Nat.Prime 44787064229133661 := by
  apply check_sound (c := ⟨44787064229133661, 2, [2, 2, 3, 3, 3, 5, 7, 29, 229, 1784133367]⟩) (verified := [2, 3, 5, 7, 29, 229, 1784133367])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime29
    · exact prime229
    · exact prime1784133367
  · decide +kernel

private theorem prime47103007092675827 : Nat.Prime 47103007092675827 := by
  apply check_sound (c := ⟨47103007092675827, 2, [2, 17, 107, 523, 1229, 20143381]⟩) (verified := [2, 17, 107, 523, 1229, 20143381])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime107
    · exact prime523
    · exact prime1229
    · exact prime20143381
  · decide +kernel

private theorem prime60894873716716183 : Nat.Prime 60894873716716183 := by
  apply check_sound (c := ⟨60894873716716183, 3, [2, 3, 11, 13, 19, 37, 167, 197, 1291, 2377]⟩) (verified := [2, 3, 11, 13, 19, 37, 167, 197, 1291, 2377])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime13
    · exact prime19
    · exact prime37
    · exact prime167
    · exact prime197
    · exact prime1291
    · exact prime2377
  · decide +kernel

private theorem prime63347525142275951 : Nat.Prime 63347525142275951 := by
  apply check_sound (c := ⟨63347525142275951, 11, [2, 5, 5, 197, 1063, 6050066629]⟩) (verified := [2, 5, 197, 1063, 6050066629])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime197
    · exact prime1063
    · exact prime6050066629
  · decide +kernel

private theorem prime115554280689735871 : Nat.Prime 115554280689735871 := by
  apply check_sound (c := ⟨115554280689735871, 3, [2, 3, 5, 73, 241049, 218895377]⟩) (verified := [2, 3, 5, 73, 241049, 218895377])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime73
    · exact prime241049
    · exact prime218895377
  · decide +kernel

private theorem prime117968387018202139 : Nat.Prime 117968387018202139 := by
  apply check_sound (c := ⟨117968387018202139, 2, [2, 3, 11, 53, 33724524590681]⟩) (verified := [2, 3, 11, 53, 33724524590681])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime53
    · exact prime33724524590681
  · decide +kernel

private theorem prime138261469309314277 : Nat.Prime 138261469309314277 := by
  apply check_sound (c := ⟨138261469309314277, 5, [2, 2, 3, 71, 44053, 3683715521]⟩) (verified := [2, 3, 71, 44053, 3683715521])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime71
    · exact prime44053
    · exact prime3683715521
  · decide +kernel

private theorem prime142841689860184957 : Nat.Prime 142841689860184957 := by
  apply check_sound (c := ⟨142841689860184957, 7, [2, 2, 3, 3, 3, 3, 3, 67, 217561, 10081679]⟩) (verified := [2, 3, 67, 217561, 10081679])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime67
    · exact prime217561
    · exact prime10081679
  · decide +kernel

private theorem prime145034530374086953 : Nat.Prime 145034530374086953 := by
  apply check_sound (c := ⟨145034530374086953, 5, [2, 2, 2, 3, 1459, 11699, 354043103]⟩) (verified := [2, 3, 1459, 11699, 354043103])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime1459
    · exact prime11699
    · exact prime354043103
  · decide +kernel

private theorem prime263882901217173677 : Nat.Prime 263882901217173677 := by
  apply check_sound (c := ⟨263882901217173677, 2, [2, 2, 67, 984637691108857]⟩) (verified := [2, 67, 984637691108857])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime67
    · exact prime984637691108857
  · decide +kernel

private theorem prime264088262156762437 : Nat.Prime 264088262156762437 := by
  apply check_sound (c := ⟨264088262156762437, 2, [2, 2, 3, 101, 1193081, 182631863]⟩) (verified := [2, 3, 101, 1193081, 182631863])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime101
    · exact prime1193081
    · exact prime182631863
  · decide +kernel

private theorem prime319245481559237309 : Nat.Prime 319245481559237309 := by
  apply check_sound (c := ⟨319245481559237309, 2, [2, 2, 137, 582564747370871]⟩) (verified := [2, 137, 582564747370871])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime137
    · exact prime582564747370871
  · decide +kernel

private theorem prime542262866456532769 : Nat.Prime 542262866456532769 := by
  apply check_sound (c := ⟨542262866456532769, 19, [2, 2, 2, 2, 2, 3, 5648571525588883]⟩) (verified := [2, 3, 5648571525588883])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5648571525588883
  · decide +kernel

private theorem prime654354888125228569 : Nat.Prime 654354888125228569 := by
  apply check_sound (c := ⟨654354888125228569, 7, [2, 2, 2, 3, 3, 16937, 536592214387]⟩) (verified := [2, 3, 16937, 536592214387])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime16937
    · exact prime536592214387
  · decide +kernel

private theorem prime1213748025095886139 : Nat.Prime 1213748025095886139 := by
  apply check_sound (c := ⟨1213748025095886139, 13, [2, 3, 3, 3, 3, 3, 3, 229, 258787, 14047307]⟩) (verified := [2, 3, 229, 258787, 14047307])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime229
    · exact prime258787
    · exact prime14047307
  · decide +kernel

private theorem prime1700635779268162487 : Nat.Prime 1700635779268162487 := by
  apply check_sound (c := ⟨1700635779268162487, 5, [2, 173, 193, 251, 101462178437]⟩) (verified := [2, 173, 193, 251, 101462178437])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime173
    · exact prime193
    · exact prime251
    · exact prime101462178437
  · decide +kernel

private theorem prime2015053772955455963 : Nat.Prime 2015053772955455963 := by
  apply check_sound (c := ⟨2015053772955455963, 2, [2, 79, 44146667, 288889417]⟩) (verified := [2, 79, 44146667, 288889417])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime79
    · exact prime44146667
    · exact prime288889417
  · decide +kernel

private theorem prime2182629523071925391 : Nat.Prime 2182629523071925391 := by
  apply check_sound (c := ⟨2182629523071925391, 7, [2, 5, 53, 4118168911456463]⟩) (verified := [2, 5, 53, 4118168911456463])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime53
    · exact prime4118168911456463
  · decide +kernel

private theorem prime2947895730581350411 : Nat.Prime 2947895730581350411 := by
  apply check_sound (c := ⟨2947895730581350411, 2, [2, 3, 3, 3, 3, 5, 29, 125495773971109]⟩) (verified := [2, 3, 5, 29, 125495773971109])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime125495773971109
  · decide +kernel

private theorem prime3033210517243016017 : Nat.Prime 3033210517243016017 := by
  apply check_sound (c := ⟨3033210517243016017, 5, [2, 2, 2, 2, 3, 40583, 218627, 7122187]⟩) (verified := [2, 3, 40583, 218627, 7122187])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime40583
    · exact prime218627
    · exact prime7122187
  · decide +kernel

private theorem prime3696415945874121857 : Nat.Prime 3696415945874121857 := by
  apply check_sound (c := ⟨3696415945874121857, 3, [2, 2, 2, 2, 2, 2, 2, 9521, 3033110973337]⟩) (verified := [2, 9521, 3033110973337])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime9521
    · exact prime3033110973337
  · decide +kernel

private theorem prime3876035101876958057 : Nat.Prime 3876035101876958057 := by
  apply check_sound (c := ⟨3876035101876958057, 3, [2, 2, 2, 3301, 146775034151657]⟩) (verified := [2, 3301, 146775034151657])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3301
    · exact prime146775034151657
  · decide +kernel

private theorem prime6089487371671618301 : Nat.Prime 6089487371671618301 := by
  apply check_sound (c := ⟨6089487371671618301, 2, [2, 2, 5, 5, 60894873716716183]⟩) (verified := [2, 5, 60894873716716183])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime60894873716716183
  · decide +kernel

private theorem prime7580869300719676807 : Nat.Prime 7580869300719676807 := by
  apply check_sound (c := ⟨7580869300719676807, 3, [2, 3, 13, 46692343, 2081511139]⟩) (verified := [2, 3, 13, 46692343, 2081511139])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime46692343
    · exact prime2081511139
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime26455093067595743699 : Nat.Prime 26455093067595743699 :=
  Hex.ECPP.compact_sound 26455093067595743699 26455093067544075824 12007829643414792326 21800748757614337247 136827825653 prime136827825653 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime59142655144590581747 : Nat.Prime 59142655144590581747 :=
  Hex.ECPP.compact_sound 59142655144590581747 59142655144538913872 15878798124500664757 53633649318559918429 3696415945874121857 prime3696415945874121857 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime181786082892053206717 : Nat.Prime 181786082892053206717 :=
  Hex.ECPP.compact_sound 181786082892053206717 0 110247987177818617144 23512844480011911485 1859837357818129 prime1859837357818129 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime209471246695159863151 : Nat.Prime 209471246695159863151 :=
  Hex.ECPP.compact_sound 209471246695159863151 0 170997558099421215635 198901077073732679116 209613811987 prime209613811987 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime329344413714411726833 : Nat.Prime 329344413714411726833 :=
  Hex.ECPP.compact_sound 329344413714411726833 329344413714261198833 307212518278651567735 310960471692695524837 1140632268473 prime1140632268473 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime438163037094490469623 : Nat.Prime 438163037094490469623 :=
  Hex.ECPP.compact_sound 438163037094490469623 0 291503525559506179426 38545797617653042872 1213748025095886139 prime1213748025095886139 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime812116263549757761643 : Nat.Prime 812116263549757761643 :=
  Hex.ECPP.compact_sound 812116263549757761643 0 86988423238554824776 716854874080202733342 2167881241627 prime2167881241627 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime852109012631597382061 : Nat.Prime 852109012631597382061 :=
  Hex.ECPP.compact_sound 852109012631597382061 0 78543254182990657313 248364356491794894651 24792111501049 prime24792111501049 (by decide +kernel)

private theorem prime1080068822304124396169 : Nat.Prime 1080068822304124396169 := by
  apply check_sound (c := ⟨1080068822304124396169, 3, [2, 2, 2, 67, 2015053772955455963]⟩) (verified := [2, 67, 2015053772955455963])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime67
    · exact prime2015053772955455963
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1633383738614629821097 : Nat.Prime 1633383738614629821097 :=
  Hex.ECPP.compact_sound 1633383738614629821097 0 642878657504963885361 1271086324397467639731 1395157226863 prime1395157226863 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2199733580463026450701 : Nat.Prime 2199733580463026450701 :=
  Hex.ECPP.compact_sound 2199733580463026450701 0 15484920076678553810 692123098737828889790 27190156144819 prime27190156144819 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime7183782797610904306121 : Nat.Prime 7183782797610904306121 :=
  Hex.ECPP.compact_sound 7183782797610904306121 1 1035334527915173441970 6795842652683399235796 2716618614266213 prime2716618614266213 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime7242870353165174655799 : Nat.Prime 7242870353165174655799 :=
  Hex.ECPP.compact_sound 7242870353165174655799 0 1077606818951008044612 3751050298319636796238 183463661728597 prime183463661728597 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime9800302431885658130147 : Nat.Prime 9800302431885658130147 :=
  Hex.ECPP.compact_sound 9800302431885658130147 9800302431885507602147 3710427637716888260324 3827134122181399731913 1633383738614629821097 prime1633383738614629821097 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime12189790236925636819637 : Nat.Prime 12189790236925636819637 :=
  Hex.ECPP.compact_sound 12189790236925636819637 10965112682638586010900 8120739135054587289643 4823265022603639142950 9645877472989 prime9645877472989 (by decide +kernel)

private theorem prime19441238801474239131043 : Nat.Prime 19441238801474239131043 := by
  apply check_sound (c := ⟨19441238801474239131043, 2, [2, 3, 3, 1080068822304124396169]⟩) (verified := [2, 3, 1080068822304124396169])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime1080068822304124396169
  · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime27475741886618913742879 : Nat.Prime 27475741886618913742879 :=
  Hex.ECPP.compact_sound 27475741886618913742879 0 20186132385290849440434 27074137576900724226387 142841689860184957 prime142841689860184957 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime28814684620471912562863 : Nat.Prime 28814684620471912562863 :=
  Hex.ECPP.compact_sound 28814684620471912562863 0 23398226982923959463538 1713135554989490395514 381316681137979 prime381316681137979 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime58801814591719197237923 : Nat.Prime 58801814591719197237923 :=
  Hex.ECPP.compact_sound 58801814591719197237923 58801814591719046709923 5409128086191335086052 32259953354804593949371 9800302431885658130147 prime9800302431885658130147 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime73269928044004523636377 : Nat.Prime 73269928044004523636377 :=
  Hex.ECPP.compact_sound 73269928044004523636377 0 28335152660097682760348 69452780620272058473916 4026956147527 prime4026956147527 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime107235240740441492002547 : Nat.Prime 107235240740441492002547 :=
  Hex.ECPP.compact_sound 107235240740441492002547 107235240740441341474547 85162438112931141698160 39957462120410890306802 11106200594473 prime11106200594473 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime640338651246184485706609 : Nat.Prime 640338651246184485706609 :=
  Hex.ECPP.compact_sound 640338651246184485706609 0 469833705594281403743477 122064032647836024355325 23157200745733 prime23157200745733 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime656646858677902417158641 : Nat.Prime 656646858677902417158641 :=
  Hex.ECPP.compact_sound 656646858677902417158641 495271626520788573546469 409882836734127433173994 446504168399879108990505 3876035101876958057 prime3876035101876958057 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime843401652559423281056659 : Nat.Prime 843401652559423281056659 :=
  Hex.ECPP.compact_sound 843401652559423281056659 0 779671433123037839747999 122155102428343080920728 117968387018202139 prime117968387018202139 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime959986557812956911285871 : Nat.Prime 959986557812956911285871 :=
  Hex.ECPP.compact_sound 959986557812956911285871 959986557812956859617996 743190893370799239982630 503327711743758777071382 72056497921907 prime72056497921907 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1029347687259810673861199 : Nat.Prime 1029347687259810673861199 :=
  Hex.ECPP.compact_sound 1029347687259810673861199 1029347687259810622193324 462829269313470130393722 400828082956684289815530 852109012631597382061 prime852109012631597382061 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime3572610776863486430590621 : Nat.Prime 3572610776863486430590621 :=
  Hex.ECPP.compact_sound 3572610776863486430590621 0 3457757080177997571134804 2052843371635789394533770 29174574093739387 prime29174574093739387 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime4418577251977077200469449 : Nat.Prime 4418577251977077200469449 :=
  Hex.ECPP.compact_sound 4418577251977077200469449 1 2327494062050525052300202 1622918631543869260248037 7180315019117 prime7180315019117 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime5918488798700529154990673 : Nat.Prime 5918488798700529154990673 :=
  Hex.ECPP.compact_sound 5918488798700529154990673 4711399189465037986876699 2967120591380020702821183 192169129020510519166599 3706273629228097 prime3706273629228097 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime6376904188147366561736593 : Nat.Prime 6376904188147366561736593 :=
  Hex.ECPP.compact_sound 6376904188147366561736593 0 3229783091550283045328026 1788036669718186975667502 418745181953041 prime418745181953041 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime19008477027007246031193169 : Nat.Prime 19008477027007246031193169 :=
  Hex.ECPP.compact_sound 19008477027007246031193169 0 8570449848532186227349962 18221598003011944484394649 44787064229133661 prime44787064229133661 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime75472580452587719939117119 : Nat.Prime 75472580452587719939117119 :=
  Hex.ECPP.compact_sound 75472580452587719939117119 0 67542567649331412647036394 28660020633309991681938511 48438004912807 prime48438004912807 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime237018281366805645081658433 : Nat.Prime 237018281366805645081658433 :=
  Hex.ECPP.compact_sound 237018281366805645081658433 67480595885713470678688187 171462362016732068997153040 122777708636717507286168062 12189790236925636819637 prime12189790236925636819637 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime275106939371365899553935973 : Nat.Prime 275106939371365899553935973 :=
  Hex.ECPP.compact_sound 275106939371365899553935973 0 122787510809340955209195062 9956602055284811289531099 685210128105697 prime685210128105697 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime621405505828246895415923761 : Nat.Prime 621405505828246895415923761 :=
  Hex.ECPP.compact_sound 621405505828246895415923761 0 109733584301115062831637666 226311243463753887209663235 115554280689735871 prime115554280689735871 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime650415772039896672001633247 : Nat.Prime 650415772039896672001633247 :=
  Hex.ECPP.compact_sound 650415772039896672001633247 650415772039896671949965372 167563614820679877421161678 384085937218892351231742840 6300246873076151 prime6300246873076151 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime6897471494463917936330707163 : Nat.Prime 6897471494463917936330707163 :=
  Hex.ECPP.compact_sound 6897471494463917936330707163 6897471494463917936180179163 4198942402581595478417288876 5233721859428165896015403612 26455093067595743699 prime26455093067595743699 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime6998443573674483177623107177 : Nat.Prime 6998443573674483177623107177 :=
  Hex.ECPP.compact_sound 6998443573674483177623107177 0 2462146140046502890731047191 735707108807695537346442005 812116263549757761643 prime812116263549757761643 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime7504482397742826563034861679 : Nat.Prime 7504482397742826563034861679 :=
  Hex.ECPP.compact_sound 7504482397742826563034861679 0 3149194145943745635053724555 308101023160791885314815895 145034530374086953 prime145034530374086953 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime27205656141600686246555808649 : Nat.Prime 27205656141600686246555808649 :=
  Hex.ECPP.compact_sound 27205656141600686246555808649 0 14892592326071329080478772719 25446179875530463349355049373 138261469309314277 prime138261469309314277 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime107847040513397827873840118687 : Nat.Prime 107847040513397827873840118687 :=
  Hex.ECPP.compact_sound 107847040513397827873840118687 107847040513397827870449023903 54532462671791591344073165097 74327891918470517230889788451 33718700176944407 prime33718700176944407 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime109284066078503773478806552213 : Nat.Prime 109284066078503773478806552213 :=
  Hex.ECPP.compact_sound 109284066078503773478806552213 0 60838698967378358661314618573 43759447529933395261316122584 209471246695159863151 prime209471246695159863151 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime211675895195655416970796506619 : Nat.Prime 211675895195655416970796506619 :=
  Hex.ECPP.compact_sound 211675895195655416970796506619 0 151311914304924109916122949077 101693996596957629320207035157 6126972177246589 prime6126972177246589 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime780485315320278637904114962709 : Nat.Prime 780485315320278637904114962709 :=
  Hex.ECPP.compact_sound 780485315320278637904114962709 780485315320278637904114962708 529873125754753414108134962777 359488338128402836877579273182 621405505828246895415923761 prime621405505828246895415923761 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime850377567200679155367842350813 : Nat.Prime 850377567200679155367842350813 :=
  Hex.ECPP.compact_sound 850377567200679155367842350813 0 100073057992874500045358548059 46704301685889979348276503614 5133199370532469 prime5133199370532469 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1244251161169920035204527600657 : Nat.Prime 1244251161169920035204527600657 :=
  Hex.ECPP.compact_sound 1244251161169920035204527600657 0 417169623560474757781734163731 215599742704460157916109455338 28814684620471912562863 prime28814684620471912562863 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2186428162052857659851442754843 : Nat.Prime 2186428162052857659851442754843 :=
  Hex.ECPP.compact_sound 2186428162052857659851442754843 0 1332364184350424747111463950211 1470579739085983136601108604595 542262866456532769 prime542262866456532769 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2973264372054488224176039083941 : Nat.Prime 2973264372054488224176039083941 :=
  Hex.ECPP.compact_sound 2973264372054488224176039083941 0 348499694612694662739898575919 51486162179942525791552101279 73269928044004523636377 prime73269928044004523636377 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime4937751241929875560616797137401 : Nat.Prime 4937751241929875560616797137401 :=
  Hex.ECPP.compact_sound 4937751241929875560616797137401 2794783479572443360060327291672 3482212588419073337727200027581 4284023461684516903199299620764 4418577251977077200469449 prime4418577251977077200469449 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime5077971450480780985942998193747 : Nat.Prime 5077971450480780985942998193747 :=
  Hex.ECPP.compact_sound 5077971450480780985942998193747 0 1230952778948683266586381072754 4664934940191522627516066750539 7242870353165174655799 prime7242870353165174655799 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime13928319330210684415266832876513 : Nat.Prime 13928319330210684415266832876513 :=
  Hex.ECPP.compact_sound 13928319330210684415266832876513 11602331310946679873891058467741 924531119014899398190313042539 9222107104715269045104226783819 7504482397742826563034861679 prime7504482397742826563034861679 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime40115745158539472555058285496351 : Nat.Prime 40115745158539472555058285496351 :=
  Hex.ECPP.compact_sound 40115745158539472555058285496351 0 31744628506692652577878846861362 22183733384983419009303286894064 27475741886618913742879 prime27475741886618913742879 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime124626405237012902075659352963953 : Nat.Prime 124626405237012902075659352963953 :=
  Hex.ECPP.compact_sound 124626405237012902075659352963953 0 55809641822980012808257337726533 36489511558799795849423271395835 2186428162052857659851442754843 prime2186428162052857659851442754843 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime131861027760693392672787247381567 : Nat.Prime 131861027760693392672787247381567 :=
  Hex.ECPP.compact_sound 131861027760693392672787247381567 0 125951998865155771836853701672724 966296143618207475177951995195 2199733580463026450701 prime2199733580463026450701 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime242015610908714650422309632509153 : Nat.Prime 242015610908714650422309632509153 :=
  Hex.ECPP.compact_sound 242015610908714650422309632509153 0 213735048684214511714057999486992 52061107509856082557779673200806 19441238801474239131043 prime19441238801474239131043 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime511875569171332978698421438093561 : Nat.Prime 511875569171332978698421438093561 :=
  Hex.ECPP.compact_sound 511875569171332978698421438093561 0 216448796466845247945970572179461 89194863861510883006469019891975 75472580452587719939117119 prime75472580452587719939117119 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime889177985724431406826891477659793 : Nat.Prime 889177985724431406826891477659793 :=
  Hex.ECPP.compact_sound 889177985724431406826891477659793 0 553173135951851188359621791397300 538673363008747896423257093736777 438163037094490469623 prime438163037094490469623 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2718191603671621758577090828868383 : Nat.Prime 2718191603671621758577090828868383 :=
  Hex.ECPP.compact_sound 2718191603671621758577090828868383 0 897490282941581301745617130124720 2692462684055028941151322998525541 7580869300719676807 prime7580869300719676807 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime4010270405580864546908785543925041 : Nat.Prime 4010270405580864546908785543925041 :=
  Hex.ECPP.compact_sound 4010270405580864546908785543925041 0 3092731209674417696308384730970036 1101842148297039651135554560146076 19008477027007246031193169 prime19008477027007246031193169 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime9690288952062407859370823822027419 : Nat.Prime 9690288952062407859370823822027419 :=
  Hex.ECPP.compact_sound 9690288952062407859370823822027419 0 7649027658186195731963823648198077 6848062963557001626476415890028478 3033210517243016017 prime3033210517243016017 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime23692071180688373939232189485236267 : Nat.Prime 23692071180688373939232189485236267 :=
  Hex.ECPP.compact_sound 23692071180688373939232189485236267 0 84327973331386473258728662443027 18812381978151268699783943392265950 13928319330210684415266832876513 prime13928319330210684415266832876513 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime33765719636755241926083932801181871 : Nat.Prime 33765719636755241926083932801181871 :=
  Hex.ECPP.compact_sound 33765719636755241926083932801181871 0 22845588874985372807440796874665417 28659680721455018651981029250067102 6998443573674483177623107177 prime6998443573674483177623107177 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime45551689442786670123795542692691953 : Nat.Prime 45551689442786670123795542692691953 :=
  Hex.ECPP.compact_sound 45551689442786670123795542692691953 0 8810720536824832192219251105325437 15400434159874004219699232724797607 3572610776863486430590621 prime3572610776863486430590621 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime111178406963293077457937426709633209 : Nat.Prime 111178406963293077457937426709633209 :=
  Hex.ECPP.compact_sound 111178406963293077457937426709633209 63331684879393219654684856365324275 35001102956561952523013443678496941 63395805567406446284048876511565836 4937751241929875560616797137401 prime4937751241929875560616797137401 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime228328094708416227577187470593721663 : Nat.Prime 228328094708416227577187470593721663 :=
  Hex.ECPP.compact_sound 228328094708416227577187470593721663 0 79679579010676448134191619153402859 166368546567268548216840249028985811 2718191603671621758577090828868383 prime2718191603671621758577090828868383 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime625927549516942991776853024682856619 : Nat.Prime 625927549516942991776853024682856619 :=
  Hex.ECPP.compact_sound 625927549516942991776853024682856619 625927549516942991776853024631188744 13957379955028524824368831471144919 311754146667009148992095206831689331 6897471494463917936330707163 prime6897471494463917936330707163 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1531302115384932369563616261806935303 : Nat.Prime 1531302115384932369563616261806935303 :=
  Hex.ECPP.compact_sound 1531302115384932369563616261806935303 0 1509743920875466602198805209658675613 593573837095083530382337062567239111 131861027760693392672787247381567 prime131861027760693392672787247381567 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1074491754244505577061333389453928193321 : Nat.Prime 1074491754244505577061333389453928193321 :=
  Hex.ECPP.compact_sound 1074491754244505577061333389453928193321 930265620491250260052419074486511207585 578004978059157358962199664253614772807 831883404714239159564892771666717886779 5918488798700529154990673 prime5918488798700529154990673 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime4543703942606690323228835502520627443157 : Nat.Prime 4543703942606690323228835502520627443157 :=
  Hex.ECPP.compact_sound 4543703942606690323228835502520627443157 0 1436527867259713537140725152955705512499 1319306374114321256503397951169656019390 275106939371365899553935973 prime275106939371365899553935973 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime6446950525467033462280948783625515888691 : Nat.Prime 6446950525467033462280948783625515888691 :=
  Hex.ECPP.compact_sound 6446950525467033462280948783625515888691 6446950525467033462280948783625365360691 2444336295317867645721119044579951649094 372356369754472980132974774796195689112 1074491754244505577061333389453928193321 prime1074491754244505577061333389453928193321 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime8647754125939534437445118137650230472397 : Nat.Prime 8647754125939534437445118137650230472397 :=
  Hex.ECPP.compact_sound 8647754125939534437445118137650230472397 0 162130480577339481112993351428329876049 7936597276870077990795968580787272546540 2973264372054488224176039083941 prime2973264372054488224176039083941 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime37044371013484175916845363162457223872767 : Nat.Prime 37044371013484175916845363162457223872767 :=
  Hex.ECPP.compact_sound 37044371013484175916845363162457223872767 37044371013484175916845363162453832777983 9335291227546834935037555087027064175690 35780957763199081603113406198025985556772 33765719636755241926083932801181871 prime33765719636755241926083932801181871 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime44471546746880017341152129576909334960619 : Nat.Prime 44471546746880017341152129576909334960619 :=
  Hex.ECPP.compact_sound 44471546746880017341152129576909334960619 0 21943444559317066052379731126973862690032 1950104105461930975865969501059140107303 511875569171332978698421438093561 prime511875569171332978698421438093561 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime82533420688875784490010245742544118828353 : Nat.Prime 82533420688875784490010245742544118828353 :=
  Hex.ECPP.compact_sound 82533420688875784490010245742544118828353 0 49158623945628080108804294720450153878611 64524500608759935419401492564520644420174 45551689442786670123795542692691953 prime45551689442786670123795542692691953 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime256338718045344770380380171544433145605413 : Nat.Prime 256338718045344770380380171544433145605413 :=
  Hex.ECPP.compact_sound 256338718045344770380380171544433145605413 0 137800599738842942504702004633402943439227 123086383755411095524814443454667111495708 4010270405580864546908785543925041 prime4010270405580864546908785543925041 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime568507320852031207440546394000792990452569 : Nat.Prime 568507320852031207440546394000792990452569 :=
  Hex.ECPP.compact_sound 568507320852031207440546394000792990452569 325132386185608182540546773564108771791533 27991278851786502820061570903555109745921 470323928301217678037854683981581841257356 780485315320278637904114962709 prime780485315320278637904114962709 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2195147900823376570839438667769502273182071 : Nat.Prime 2195147900823376570839438667769502273182071 :=
  Hex.ECPP.compact_sound 2195147900823376570839438667769502273182071 0 700968741076472712459573452865449698569513 2140943962820015855150008385037212354454995 228328094708416227577187470593721663 prime228328094708416227577187470593721663 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2650642616574202538537464418739357657598519 : Nat.Prime 2650642616574202538537464418739357657598519 :=
  Hex.ECPP.compact_sound 2650642616574202538537464418739357657598519 0 2021233945305513529250888995555578834455227 89319386456007640035595724581353757019501 1531302115384932369563616261806935303 prime1531302115384932369563616261806935303 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime3171505351939469845613713816728722245169549 : Nat.Prime 3171505351939469845613713816728722245169549 :=
  Hex.ECPP.compact_sound 3171505351939469845613713816728722245169549 2853439594261345890886758477194523395380868 1533210603325451408124449422693869350724557 2216421075805307874613411524257014560688064 4543703942606690323228835502520627443157 prime4543703942606690323228835502520627443157 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime505918977366451462492744295575683419544842867 : Nat.Prime 505918977366451462492744295575683419544842867 :=
  Hex.ECPP.compact_sound 505918977366451462492744295575683419544842867 505918977366451462492744295575683419394314867 268938347912406226898970984317767243435868117 158379522254006495303607765065914720159958775 5077971450480780985942998193747 prime5077971450480780985942998193747 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2319143826288668340250006706894570884457052943 : Nat.Prime 2319143826288668340250006706894570884457052943 :=
  Hex.ECPP.compact_sound 2319143826288668340250006706894570884457052943 0 2191739568871772867865769204707706145743544048 1180959621157054561308369554213980672949573154 211675895195655416970796506619 prime211675895195655416970796506619 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime4454926289397049024872309223031432300806983173 : Nat.Prime 4454926289397049024872309223031432300806983173 :=
  Hex.ECPP.compact_sound 4454926289397049024872309223031432300806983173 4454926289397049024872309223031432300755315298 2563055485723218421001626898419787581294640151 696708917709538923010755047059987090991748576 959986557812956911285871 prime959986557812956911285871 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime12214283576142632963854936522397719486499376667 : Nat.Prime 12214283576142632963854936522397719486499376667 :=
  Hex.ECPP.compact_sound 12214283576142632963854936522397719486499376667 0 2807113872761003921461438955815381294636897937 11779698456679107267900378350204616312960561546 256338718045344770380380171544433145605413 prime256338718045344770380380171544433145605413 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime146571402913711595566259131588994239744667821409 : Nat.Prime 146571402913711595566259131588994239744667821409 :=
  Hex.ECPP.compact_sound 146571402913711595566259131588994239744667821409 131217086911095878232697704798536343294152546016 91537853848493600058405234121354077330809662647 27574571962446652759545927630257972756893625394 12214283576142632963854936522397719486499376667 prime12214283576142632963854936522397719486499376667 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime308314027259115268481572841132097178763223640891 : Nat.Prime 308314027259115268481572841132097178763223640891 :=
  Hex.ECPP.compact_sound 308314027259115268481572841132097178763223640891 308314027259115268481572841132097178763073112891 30652618942033967451089701590607064102926826039 7678809247553321290597294716197017848162055888 568507320852031207440546394000792990452569 prime568507320852031207440546394000792990452569 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime782891312766082783850331347467185321234930326713 : Nat.Prime 782891312766082783850331347467185321234930326713 :=
  Hex.ECPP.compact_sound 782891312766082783850331347467185321234930326713 0 173477558053417374216545463280107429060718244719 467764169551286276757422312656322912757219232555 82533420688875784490010245742544118828353 prime82533420688875784490010245742544118828353 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime361819425699428011967711733859955529932286402929371 : Nat.Prime 361819425699428011967711733859955529932286402929371 :=
  Hex.ECPP.compact_sound 361819425699428011967711733859955529932286402929371 361819425699428011967711733859955529932286252401371 298116419862411672512240791755254623385803908332937 233301434802163992708550517001468034508824962885446 111178406963293077457937426709633209 prime111178406963293077457937426709633209 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime10040245575465705269315718052691125142746353346599139 : Nat.Prime 10040245575465705269315718052691125142746353346599139 :=
  Hex.ECPP.compact_sound 10040245575465705269315718052691125142746353346599139 10040245575465705269315718052691125142744000486758627 8271739567014916060582021857918550098414414968880178 6364171417335492522680035311341746701148012990527512 4454926289397049024872309223031432300806983173 prime4454926289397049024872309223031432300806983173 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime20684387382328777367176294153827210434370744156284563 : Nat.Prime 20684387382328777367176294153827210434370744156284563 :=
  Hex.ECPP.compact_sound 20684387382328777367176294153827210434370744156284563 0 2190937376821854520047413849465045025975677922642896 12592611633170356161884617678476363076838532786618823 2650642616574202538537464418739357657598519 prime2650642616574202538537464418739357657598519 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime31481625468949720904189523789975908712150630248539183 : Nat.Prime 31481625468949720904189523789975908712150630248539183 :=
  Hex.ECPP.compact_sound 31481625468949720904189523789975908712150630248539183 0 13470433351251388869981812588055043504117567841324993 5128204032512392591030511162651152096673648937591582 782891312766082783850331347467185321234930326713 prime782891312766082783850331347467185321234930326713 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime98048485378807542106167387625086891759028276068943853 : Nat.Prime 98048485378807542106167387625086891759028276068943853 :=
  Hex.ECPP.compact_sound 98048485378807542106167387625086891759028276068943853 3391094784 8541897343930369912891040297109231399227208136519745 54939801093963960563635763854732818826867661497939814 308314027259115268481572841132097178763223640891 prime308314027259115268481572841132097178763223640891 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime344230704879197915529443249600641921869238544502178019 : Nat.Prime 344230704879197915529443249600641921869238544502178019 :=
  Hex.ECPP.compact_sound 344230704879197915529443249600641921869238544502178019 344230704879197915529443249600641921869238544450510144 91334257763790204455095921350890795903768316969299650 260949698980365698412258739228433819439779512536905467 625927549516942991776853024682856619 prime625927549516942991776853024682856619 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime596365423076672600279442790289870762825581167624485833 : Nat.Prime 596365423076672600279442790289870762825581167624485833 :=
  Hex.ECPP.compact_sound 596365423076672600279442790289870762825581167624485833 0 175616204937847477141337791313643562742370126516320269 587753146948647164174408978538905075693128927357712334 2195147900823376570839438667769502273182071 prime2195147900823376570839438667769502273182071 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1168242304886483117808687953985547287987325847863909189 : Nat.Prime 1168242304886483117808687953985547287987325847863909189 :=
  Hex.ECPP.compact_sound 1168242304886483117808687953985547287987325847863909189 0 480035427449587766049168271142698796301169146654983281 122336061141218226946518738625607954634836863372105715 23692071180688373939232189485236267 prime23692071180688373939232189485236267 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime4125826911250577620467816900728173228211610053681192329 : Nat.Prime 4125826911250577620467816900728173228211610053681192329 :=
  Hex.ECPP.compact_sound 4125826911250577620467816900728173228211610053681192329 0 1871481717784236800578128000351197445143312921253197286 3102793694963004611805383523590253766190115040346362648 361819425699428011967711733859955529932286402929371 prime361819425699428011967711733859955529932286402929371 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime18119165450529799017537011977433034700715259598803140941 : Nat.Prime 18119165450529799017537011977433034700715259598803140941 :=
  Hex.ECPP.compact_sound 18119165450529799017537011977433034700715259598803140941 0 1386614178040645967352416695722257596189581515023889394 11158430160310516225579436062438050167771561767118120808 2319143826288668340250006706894570884457052943 prime2319143826288668340250006706894570884457052943 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime20663702994946448589809117866716937029772645736876944873 : Nat.Prime 20663702994946448589809117866716937029772645736876944873 :=
  Hex.ECPP.compact_sound 20663702994946448589809117866716937029772645736876944873 0 1667940567886939964322298257964524136209832690744269524 3457137139496777412322106110772064603138669824240661494 20684387382328777367176294153827210434370744156284563 prime20684387382328777367176294153827210434370744156284563 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime23854616923066904011177711620437126636835243119410815149 : Nat.Prime 23854616923066904011177711620437126636835243119410815149 :=
  Hex.ECPP.compact_sound 23854616923066904011177711620437126636835243119410815149 23854616923066904011177711620437126636835243119410815148 17267336519697613207035871461695996912745563299571970076 23240301835554083930694395830649545399166154769274141548 596365423076672600279442790289870762825581167624485833 prime596365423076672600279442790289870762825581167624485833 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime542064429467328166663231210689443949954016013652642207103 : Nat.Prime 542064429467328166663231210689443949954016013652642207103 :=
  Hex.ECPP.compact_sound 542064429467328166663231210689443949954016013652642207103 542064429467328166663231210689443949954016013652590539228 346999420784691955816762996181497204964114218708656785060 23962416822294601952720968009797611298399581725859045626 1168242304886483117808687953985547287987325847863909189 prime1168242304886483117808687953985547287987325847863909189 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1823615494772755308246775070138782296344509264076357638013 : Nat.Prime 1823615494772755308246775070138782296344509264076357638013 :=
  Hex.ECPP.compact_sound 1823615494772755308246775070138782296344509264076357638013 50117671960421054931450878248295638292576765468370422562 749880370206036259280746428391149977577896578953509453231 256935061754270640572413164820263275855946270879014191659 4125826911250577620467816900728173228211610053681192329 prime4125826911250577620467816900728173228211610053681192329 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime34843639255127641909720323249112845656523850046923292501017 : Nat.Prime 34843639255127641909720323249112845656523850046923292501017 :=
  Hex.ECPP.compact_sound 34843639255127641909720323249112845656523850046923292501017 0 18003616818035271668918195939413632111786201149584793544185 7538276704762460586219446752705239336245531505927294023232 44471546746880017341152129576909334960619 prime44471546746880017341152129576909334960619 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime691046705434689344839688809655968028026512564959467339576853 : Nat.Prime 691046705434689344839688809655968028026512564959467339576853 :=
  Hex.ECPP.compact_sound 691046705434689344839688809655968028026512564959467339576853 400993176614080470459948614333367941303040572719634860174832 175438986770656537293747813231028314658204162383704508986868 24196152911376723535187986552848804480979969393416238878076 98048485378807542106167387625086891759028276068943853 prime98048485378807542106167387625086891759028276068943853 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1023411218230712759307476180583972266820631260911456979498269 : Nat.Prime 1023411218230712759307476180583972266820631260911456979498269 :=
  Hex.ECPP.compact_sound 1023411218230712759307476180583972266820631260911456979498269 3391094784 451992126498330846308302010963948077877026715438804028155213 578641311423109395398913501033344002951037532142400852776930 20663702994946448589809117866716937029772645736876944873 prime20663702994946448589809117866716937029772645736876944873 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime2980075090972306831915242688769016746569661542549584006544309 : Nat.Prime 2980075090972306831915242688769016746569661542549584006544309 :=
  Hex.ECPP.compact_sound 2980075090972306831915242688769016746569661542549584006544309 2980075090972306831915242688769016746569659194271628447120309 480743627922141951971666908207092441778598778693036359785470 761331622727934783183871274664855846849529884103762991360177 344230704879197915529443249600641921869238544502178019 prime344230704879197915529443249600641921869238544502178019 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime12973013168425095552887271219047722526991256500942400402762186289 : Nat.Prime 12973013168425095552887271219047722526991256500942400402762186289 :=
  Hex.ECPP.compact_sound 12973013168425095552887271219047722526991256500942400402762186289 3755730623051341924614165574587452644459556748689382950029757149 3271023838249852858851843242597993336417364777475972079770651275 12286612268058161109056111826503419493817042115972924434263844142 18119165450529799017537011977433034700715259598803140941 prime18119165450529799017537011977433034700715259598803140941 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime36445680188751411805622102421734617473266182045616283436000400648659 : Nat.Prime 36445680188751411805622102421734617473266182045616283436000400648659 :=
  Hex.ECPP.compact_sound 36445680188751411805622102421734617473266182045616283436000400648659 0 14511812048230381910382081400361705306116924018561274375037964645901 14408406604634046707904915052953510624072804324256895666084699231190 542064429467328166663231210689443949954016013652642207103 prime542064429467328166663231210689443949954016013652642207103 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime37517954083085376338949988365486025095896304034769627343880305594947 : Nat.Prime 37517954083085376338949988365486025095896304034769627343880305594947 :=
  Hex.ECPP.compact_sound 37517954083085376338949988365486025095896304034769627343880305594947 2702871115098965538640298062223135965547930475487005280266011609321 16198716363646938658857790772239665814963409089011396771331532488740 23478144006662023229573778025137559928337419094123709480469427505855 12973013168425095552887271219047722526991256500942400402762186289 prime12973013168425095552887271219047722526991256500942400402762186289 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime59476213512093337225921695475717971822942587312605588747538994848241007 : Nat.Prime 59476213512093337225921695475717971822942587312605588747538994848241007 :=
  Hex.ECPP.compact_sound 59476213512093337225921695475717971822942587312605588747538994848241007 59476213512093337225921695475717971822942587312605588747538991457146223 29384462623316539749718169266841291631525803819620623189713873793837212 33337991079829212234489802555248636469726446655496614930583037803131204 1023411218230712759307476180583972266820631260911456979498269 prime1023411218230712759307476180583972266820631260911456979498269 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime103396394695487755292549904570461110394292861158825769113240674915633199 : Nat.Prime 103396394695487755292549904570461110394292861158825769113240674915633199 :=
  Hex.ECPP.compact_sound 103396394695487755292549904570461110394292861158825769113240674915633199 103396394695487755292549904570461110394292861158760767401258617820465199 34579990869804313966203003201194006332916133162358097949274805132845323 69286992514385571155124386265700045538384557471674464790242007724123417 36445680188751411805622102421734617473266182045616283436000400648659 prime36445680188751411805622102421734617473266182045616283436000400648659 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime110029422801618022275388725938785770860984505361423267890134695829115143347 : Nat.Prime 110029422801618022275388725938785770860984505361423267890134695829115143347 :=
  Hex.ECPP.compact_sound 110029422801618022275388725938785770860984505361423267890134695829115143347 110029422801618022275388725938785770860984505361423267890134695825724048563 12413622135749270575162219603869165115150218289355303603164186762279772228 81156562849448309266807375535523394290474448275115341163193337689232139674 2980075090972306831915242688769016746569661542549584006544309 prime2980075090972306831915242688769016746569661542549584006544309 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime19062661716547523420942936695226891431254607499648585085728842431295075229137 : Nat.Prime 19062661716547523420942936695226891431254607499648585085728842431295075229137 :=
  Hex.ECPP.compact_sound 19062661716547523420942936695226891431254607499648585085728842431295075229137 0 12753394191096046414657165792146277212135911440194525538871653734219056653256 14936887732042928167435473011616197672304442382774940946079014447585918882781 59476213512093337225921695475717971822942587312605588747538994848241007 prime59476213512093337225921695475717971822942587312605588747538994848241007 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime24534247304752688831346312455743671330578587040399531599203592694736777990917 : Nat.Prime 24534247304752688831346312455743671330578587040399531599203592694736777990917 :=
  Hex.ECPP.compact_sound 24534247304752688831346312455743671330578587040399531599203592694736777990917 1 21744780340466151971589581516490032743842670377020090103879528046264313955111 19311248047601008401787646865020801188687331184803461424370015183614626539848 691046705434689344839688809655968028026512564959467339576853 prime691046705434689344839688809655968028026512564959467339576853 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime5204106648617473893917421717796941360728747228096568562868186100756704929094323 : Nat.Prime 5204106648617473893917421717796941360728747228096568562868186100756704929094323 :=
  Hex.ECPP.compact_sound 5204106648617473893917421717796941360728747228096568562868186100756704929094323 0 757045445149594495360914530001670636078842049630601700028665704130697459049092 278654653020717030108760751858028426979282614369090985112473381526651748270217 19062661716547523420942936695226891431254607499648585085728842431295075229137 prime19062661716547523420942936695226891431254607499648585085728842431295075229137 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime5951166566239809506337055440230127886944083377334270781122810227539759046096630269169 : Nat.Prime 5951166566239809506337055440230127886944083377334270781122810227539759046096630269169 :=
  Hex.ECPP.compact_sound 5951166566239809506337055440230127886944083377334270781122810227539759046096630269169 0 2890195052155956858081473545506509315444380413799687317825005983043864838962062292438 3605728969755574635172278634994619494270801410294261207714237463807954080960612577743 5204106648617473893917421717796941360728747228096568562868186100756704929094323 prime5204106648617473893917421717796941360728747228096568562868186100756704929094323 (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem prime1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 : Nat.Prime 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 :=
  Hex.ECPP.compact_sound 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 508794194550289199333427371131976842364329263769692076328032189914086742925273462297868919 982676574531184781708876651070417212348418295659380568462656505851981137573367793667146613 843368398427655226704625247280786689832274901372434801480253413297228197023592413934656596 5951166566239809506337055440230127886944083377334270781122810227539759046096630269169 prime5951166566239809506337055440230127886944083377334270781122810227539759046096630269169 (by decide +kernel)

open OMA.S_oeis_a084318

private def factorValue (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map (fun pe => pe.1 ^ pe.2)).prod

private theorem verifiedFactors (fs : List (ℕ × ℕ))
    (h : ∀ pe ∈ fs, pe.1.Prime ∧ pe.2 ≠ 0) :
    factorValue fs ≠ 0 ∧ (factorValue fs).primeFactors = (fs.map Prod.fst).toFinset := by
  induction fs with
  | nil => simp [factorValue]
  | cons pe rest ih =>
    obtain ⟨hp, he⟩ := h pe (by simp)
    obtain ⟨hne, hfac⟩ := ih (fun q hq => h q (by simp [hq]))
    have hprod : factorValue (pe :: rest) = pe.1 ^ pe.2 * factorValue rest := rfl
    rw [hprod, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hne,
      Nat.primeFactors_prime_pow he hp, hfac]
    exact ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hne, by simp⟩

private theorem certifiedStep (n m : ℕ) (fs : List (ℕ × ℕ))
    (h : ∀ pe ∈ fs, pe.1.Prime ∧ pe.2 ≠ 0) (hv : factorValue fs = n)
    (hnodup : (fs.map Prod.fst).Nodup) (hsorted : (fs.map Prod.fst).Pairwise (· ≤ ·))
    (hc : concat (fs.map Prod.fst) = m) : f n = m := by
  rw [f, ← hv, (verifiedFactors fs h).2, (List.toFinset_sort (· ≤ ·) hnodup).mpr hsorted]
  exact hc

private theorem reachStep {n m k : ℕ} (h : f n = m)
    (hf : f (f^[k] m) = f^[k] m) : f (f^[k+1] n) = f^[k+1] n := by
  simpa only [Function.iterate_succ_apply, h] using hf

private theorem step0 : f 0 = 0 := by simp [f, concat]

private theorem step1 : f 1 = 0 := by simp [f, concat]

private theorem step2 : f 2 = 2 := by
  refine certifiedStep 2 2 [(2, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2, by decide⟩

private theorem step3 : f 3 = 3 := by
  refine certifiedStep 3 3 [(3, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3, by decide⟩

private theorem step4 : f 4 = 2 := by
  refine certifiedStep 4 2 [(2, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2, by decide⟩

private theorem step5 : f 5 = 5 := by
  refine certifiedStep 5 5 [(5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime5, by decide⟩

private theorem step6 : f 6 = 23 := by
  refine certifiedStep 6 23 [(2, 1), (3, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step7 : f 7 = 7 := by
  refine certifiedStep 7 7 [(7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime7, by decide⟩

private theorem step8 : f 8 = 2 := by
  refine certifiedStep 8 2 [(2, 3)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2, by decide⟩

private theorem step9 : f 9 = 3 := by
  refine certifiedStep 9 3 [(3, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3, by decide⟩

private theorem step10 : f 10 = 25 := by
  refine certifiedStep 10 25 [(2, 1), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step11 : f 11 = 11 := by
  refine certifiedStep 11 11 [(11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime11, by decide⟩

private theorem step12 : f 12 = 23 := by
  refine certifiedStep 12 23 [(2, 2), (3, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step13 : f 13 = 13 := by
  refine certifiedStep 13 13 [(13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime13, by decide⟩

private theorem step14 : f 14 = 27 := by
  refine certifiedStep 14 27 [(2, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step15 : f 15 = 35 := by
  refine certifiedStep 15 35 [(3, 1), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step16 : f 16 = 2 := by
  refine certifiedStep 16 2 [(2, 4)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2, by decide⟩

private theorem step17 : f 17 = 17 := by
  refine certifiedStep 17 17 [(17, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime17, by decide⟩

private theorem step18 : f 18 = 23 := by
  refine certifiedStep 18 23 [(2, 1), (3, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step19 : f 19 = 19 := by
  refine certifiedStep 19 19 [(19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime19, by decide⟩

private theorem step20 : f 20 = 25 := by
  refine certifiedStep 20 25 [(2, 2), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step21 : f 21 = 37 := by
  refine certifiedStep 21 37 [(3, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step22 : f 22 = 211 := by
  refine certifiedStep 22 211 [(2, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step23 : f 23 = 23 := by
  refine certifiedStep 23 23 [(23, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime23, by decide⟩

private theorem step24 : f 24 = 23 := by
  refine certifiedStep 24 23 [(2, 3), (3, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step25 : f 25 = 5 := by
  refine certifiedStep 25 5 [(5, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime5, by decide⟩

private theorem step26 : f 26 = 213 := by
  refine certifiedStep 26 213 [(2, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime13, by decide⟩

private theorem step27 : f 27 = 3 := by
  refine certifiedStep 27 3 [(3, 3)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3, by decide⟩

private theorem step28 : f 28 = 27 := by
  refine certifiedStep 28 27 [(2, 2), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step29 : f 29 = 29 := by
  refine certifiedStep 29 29 [(29, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime29, by decide⟩

private theorem step30 : f 30 = 235 := by
  refine certifiedStep 30 235 [(2, 1), (3, 1), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step31 : f 31 = 31 := by
  refine certifiedStep 31 31 [(31, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime31, by decide⟩

private theorem step32 : f 32 = 2 := by
  refine certifiedStep 32 2 [(2, 5)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2, by decide⟩

private theorem step33 : f 33 = 311 := by
  refine certifiedStep 33 311 [(3, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step34 : f 34 = 217 := by
  refine certifiedStep 34 217 [(2, 1), (17, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime17, by decide⟩

private theorem step35 : f 35 = 57 := by
  refine certifiedStep 35 57 [(5, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step36 : f 36 = 23 := by
  refine certifiedStep 36 23 [(2, 2), (3, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step37 : f 37 = 37 := by
  refine certifiedStep 37 37 [(37, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime37, by decide⟩

private theorem step38 : f 38 = 219 := by
  refine certifiedStep 38 219 [(2, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step39 : f 39 = 313 := by
  refine certifiedStep 39 313 [(3, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime13, by decide⟩

private theorem step40 : f 40 = 25 := by
  refine certifiedStep 40 25 [(2, 3), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step41 : f 41 = 41 := by
  refine certifiedStep 41 41 [(41, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime41, by decide⟩

private theorem step42 : f 42 = 237 := by
  refine certifiedStep 42 237 [(2, 1), (3, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step43 : f 43 = 43 := by
  refine certifiedStep 43 43 [(43, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime43, by decide⟩

private theorem step44 : f 44 = 211 := by
  refine certifiedStep 44 211 [(2, 2), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step45 : f 45 = 35 := by
  refine certifiedStep 45 35 [(3, 2), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step46 : f 46 = 223 := by
  refine certifiedStep 46 223 [(2, 1), (23, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime23, by decide⟩

private theorem step47 : f 47 = 47 := by
  refine certifiedStep 47 47 [(47, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime47, by decide⟩

private theorem step48 : f 48 = 23 := by
  refine certifiedStep 48 23 [(2, 4), (3, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step49 : f 49 = 7 := by
  refine certifiedStep 49 7 [(7, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime7, by decide⟩

private theorem step50 : f 50 = 25 := by
  refine certifiedStep 50 25 [(2, 1), (5, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step51 : f 51 = 317 := by
  refine certifiedStep 51 317 [(3, 1), (17, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime17, by decide⟩

private theorem step52 : f 52 = 213 := by
  refine certifiedStep 52 213 [(2, 2), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime13, by decide⟩

private theorem step53 : f 53 = 53 := by
  refine certifiedStep 53 53 [(53, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime53, by decide⟩

private theorem step54 : f 54 = 23 := by
  refine certifiedStep 54 23 [(2, 1), (3, 3)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step55 : f 55 = 511 := by
  refine certifiedStep 55 511 [(5, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step56 : f 56 = 27 := by
  refine certifiedStep 56 27 [(2, 3), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step57 : f 57 = 319 := by
  refine certifiedStep 57 319 [(3, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step58 : f 58 = 229 := by
  refine certifiedStep 58 229 [(2, 1), (29, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime29, by decide⟩

private theorem step59 : f 59 = 59 := by
  refine certifiedStep 59 59 [(59, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime59, by decide⟩

private theorem step60 : f 60 = 235 := by
  refine certifiedStep 60 235 [(2, 2), (3, 1), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step61 : f 61 = 61 := by
  refine certifiedStep 61 61 [(61, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime61, by decide⟩

private theorem step62 : f 62 = 231 := by
  refine certifiedStep 62 231 [(2, 1), (31, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime31, by decide⟩

private theorem step63 : f 63 = 37 := by
  refine certifiedStep 63 37 [(3, 2), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step64 : f 64 = 2 := by
  refine certifiedStep 64 2 [(2, 6)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2, by decide⟩

private theorem step65 : f 65 = 513 := by
  refine certifiedStep 65 513 [(5, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime13, by decide⟩

private theorem step66 : f 66 = 2311 := by
  refine certifiedStep 66 2311 [(2, 1), (3, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step67 : f 67 = 67 := by
  refine certifiedStep 67 67 [(67, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime67, by decide⟩

private theorem step68 : f 68 = 217 := by
  refine certifiedStep 68 217 [(2, 2), (17, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime17, by decide⟩

private theorem step69 : f 69 = 323 := by
  refine certifiedStep 69 323 [(3, 1), (23, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime23, by decide⟩

private theorem step70 : f 70 = 257 := by
  refine certifiedStep 70 257 [(2, 1), (5, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step71 : f 71 = 71 := by
  refine certifiedStep 71 71 [(71, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime71, by decide⟩

private theorem step72 : f 72 = 23 := by
  refine certifiedStep 72 23 [(2, 3), (3, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step73 : f 73 = 73 := by
  refine certifiedStep 73 73 [(73, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime73, by decide⟩

private theorem step74 : f 74 = 237 := by
  refine certifiedStep 74 237 [(2, 1), (37, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime37, by decide⟩

private theorem step75 : f 75 = 35 := by
  refine certifiedStep 75 35 [(3, 1), (5, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step76 : f 76 = 219 := by
  refine certifiedStep 76 219 [(2, 2), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step77 : f 77 = 711 := by
  refine certifiedStep 77 711 [(7, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step78 : f 78 = 2313 := by
  refine certifiedStep 78 2313 [(2, 1), (3, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime13, by decide⟩

private theorem step79 : f 79 = 79 := by
  refine certifiedStep 79 79 [(79, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime79, by decide⟩

private theorem step80 : f 80 = 25 := by
  refine certifiedStep 80 25 [(2, 4), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step81 : f 81 = 3 := by
  refine certifiedStep 81 3 [(3, 4)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3, by decide⟩

private theorem step82 : f 82 = 241 := by
  refine certifiedStep 82 241 [(2, 1), (41, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime41, by decide⟩

private theorem step83 : f 83 = 83 := by
  refine certifiedStep 83 83 [(83, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime83, by decide⟩

private theorem step84 : f 84 = 237 := by
  refine certifiedStep 84 237 [(2, 2), (3, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step85 : f 85 = 517 := by
  refine certifiedStep 85 517 [(5, 1), (17, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime17, by decide⟩

private theorem step86 : f 86 = 243 := by
  refine certifiedStep 86 243 [(2, 1), (43, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime43, by decide⟩

private theorem step87 : f 87 = 329 := by
  refine certifiedStep 87 329 [(3, 1), (29, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime29, by decide⟩

private theorem step88 : f 88 = 211 := by
  refine certifiedStep 88 211 [(2, 3), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step89 : f 89 = 89 := by
  refine certifiedStep 89 89 [(89, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime89, by decide⟩

private theorem step90 : f 90 = 235 := by
  refine certifiedStep 90 235 [(2, 1), (3, 2), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step91 : f 91 = 713 := by
  refine certifiedStep 91 713 [(7, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime13, by decide⟩

private theorem step92 : f 92 = 223 := by
  refine certifiedStep 92 223 [(2, 2), (23, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime23, by decide⟩

private theorem step93 : f 93 = 331 := by
  refine certifiedStep 93 331 [(3, 1), (31, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime31, by decide⟩

private theorem step94 : f 94 = 247 := by
  refine certifiedStep 94 247 [(2, 1), (47, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime47, by decide⟩

private theorem step95 : f 95 = 519 := by
  refine certifiedStep 95 519 [(5, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step96 : f 96 = 23 := by
  refine certifiedStep 96 23 [(2, 5), (3, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime3, by decide⟩

private theorem step97 : f 97 = 97 := by
  refine certifiedStep 97 97 [(97, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime97, by decide⟩

private theorem step98 : f 98 = 27 := by
  refine certifiedStep 98 27 [(2, 1), (7, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime7, by decide⟩

private theorem step99 : f 99 = 311 := by
  refine certifiedStep 99 311 [(3, 2), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step100 : f 100 = 25 := by
  refine certifiedStep 100 25 [(2, 2), (5, 2)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime2, by decide⟩
  · exact ⟨prime5, by decide⟩

private theorem step211 : f 211 = 211 := by
  refine certifiedStep 211 211 [(211, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime211, by decide⟩

private theorem step213 : f 213 = 371 := by
  refine certifiedStep 213 371 [(3, 1), (71, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime71, by decide⟩

private theorem step217 : f 217 = 731 := by
  refine certifiedStep 217 731 [(7, 1), (31, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime31, by decide⟩

private theorem step219 : f 219 = 373 := by
  refine certifiedStep 219 373 [(3, 1), (73, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime73, by decide⟩

private theorem step223 : f 223 = 223 := by
  refine certifiedStep 223 223 [(223, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime223, by decide⟩

private theorem step229 : f 229 = 229 := by
  refine certifiedStep 229 229 [(229, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime229, by decide⟩

private theorem step231 : f 231 = 3711 := by
  refine certifiedStep 231 3711 [(3, 1), (7, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime11, by decide⟩

private theorem step235 : f 235 = 547 := by
  refine certifiedStep 235 547 [(5, 1), (47, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime5, by decide⟩
  · exact ⟨prime47, by decide⟩

private theorem step237 : f 237 = 379 := by
  refine certifiedStep 237 379 [(3, 1), (79, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime79, by decide⟩

private theorem step241 : f 241 = 241 := by
  refine certifiedStep 241 241 [(241, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime241, by decide⟩

private theorem step243 : f 243 = 3 := by
  refine certifiedStep 243 3 [(3, 5)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3, by decide⟩

private theorem step247 : f 247 = 1319 := by
  refine certifiedStep 247 1319 [(13, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step257 : f 257 = 257 := by
  refine certifiedStep 257 257 [(257, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime257, by decide⟩

private theorem step311 : f 311 = 311 := by
  refine certifiedStep 311 311 [(311, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime311, by decide⟩

private theorem step313 : f 313 = 313 := by
  refine certifiedStep 313 313 [(313, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime313, by decide⟩

private theorem step317 : f 317 = 317 := by
  refine certifiedStep 317 317 [(317, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime317, by decide⟩

private theorem step319 : f 319 = 1129 := by
  refine certifiedStep 319 1129 [(11, 1), (29, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime29, by decide⟩

private theorem step323 : f 323 = 1719 := by
  refine certifiedStep 323 1719 [(17, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime17, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step329 : f 329 = 747 := by
  refine certifiedStep 329 747 [(7, 1), (47, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime47, by decide⟩

private theorem step331 : f 331 = 331 := by
  refine certifiedStep 331 331 [(331, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime331, by decide⟩

private theorem step371 : f 371 = 753 := by
  refine certifiedStep 371 753 [(7, 1), (53, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime53, by decide⟩

private theorem step373 : f 373 = 373 := by
  refine certifiedStep 373 373 [(373, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime373, by decide⟩

private theorem step379 : f 379 = 379 := by
  refine certifiedStep 379 379 [(379, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime379, by decide⟩

private theorem step383 : f 383 = 383 := by
  refine certifiedStep 383 383 [(383, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime383, by decide⟩

private theorem step511 : f 511 = 773 := by
  refine certifiedStep 511 773 [(7, 1), (73, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime73, by decide⟩

private theorem step513 : f 513 = 319 := by
  refine certifiedStep 513 319 [(3, 3), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime19, by decide⟩

private theorem step517 : f 517 = 1147 := by
  refine certifiedStep 517 1147 [(11, 1), (47, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime47, by decide⟩

private theorem step519 : f 519 = 3173 := by
  refine certifiedStep 519 3173 [(3, 1), (173, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime173, by decide⟩

private theorem step547 : f 547 = 547 := by
  refine certifiedStep 547 547 [(547, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime547, by decide⟩

private theorem step711 : f 711 = 379 := by
  refine certifiedStep 711 379 [(3, 2), (79, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime79, by decide⟩

private theorem step713 : f 713 = 2331 := by
  refine certifiedStep 713 2331 [(23, 1), (31, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime23, by decide⟩
  · exact ⟨prime31, by decide⟩

private theorem step731 : f 731 = 1743 := by
  refine certifiedStep 731 1743 [(17, 1), (43, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime17, by decide⟩
  · exact ⟨prime43, by decide⟩

private theorem step747 : f 747 = 383 := by
  refine certifiedStep 747 383 [(3, 2), (83, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime83, by decide⟩

private theorem step753 : f 753 = 3251 := by
  refine certifiedStep 753 3251 [(3, 1), (251, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime251, by decide⟩

private theorem step773 : f 773 = 773 := by
  refine certifiedStep 773 773 [(773, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime773, by decide⟩

private theorem step1129 : f 1129 = 1129 := by
  refine certifiedStep 1129 1129 [(1129, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime1129, by decide⟩

private theorem step1147 : f 1147 = 3137 := by
  refine certifiedStep 1147 3137 [(31, 1), (37, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime31, by decide⟩
  · exact ⟨prime37, by decide⟩

private theorem step1319 : f 1319 = 1319 := by
  refine certifiedStep 1319 1319 [(1319, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime1319, by decide⟩

private theorem step1719 : f 1719 = 3191 := by
  refine certifiedStep 1719 3191 [(3, 2), (191, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime191, by decide⟩

private theorem step1743 : f 1743 = 3783 := by
  refine certifiedStep 1743 3783 [(3, 1), (7, 1), (83, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime83, by decide⟩

private theorem step2311 : f 2311 = 2311 := by
  refine certifiedStep 2311 2311 [(2311, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime2311, by decide⟩

private theorem step2313 : f 2313 = 3257 := by
  refine certifiedStep 2313 3257 [(3, 2), (257, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime257, by decide⟩

private theorem step2331 : f 2331 = 3737 := by
  refine certifiedStep 2331 3737 [(3, 2), (7, 1), (37, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime37, by decide⟩

private theorem step3137 : f 3137 = 3137 := by
  refine certifiedStep 3137 3137 [(3137, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3137, by decide⟩

private theorem step3173 : f 3173 = 19167 := by
  refine certifiedStep 3173 19167 [(19, 1), (167, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime19, by decide⟩
  · exact ⟨prime167, by decide⟩

private theorem step3191 : f 3191 = 3191 := by
  refine certifiedStep 3191 3191 [(3191, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3191, by decide⟩

private theorem step3251 : f 3251 = 3251 := by
  refine certifiedStep 3251 3251 [(3251, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3251, by decide⟩

private theorem step3257 : f 3257 = 3257 := by
  refine certifiedStep 3257 3257 [(3257, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime3257, by decide⟩

private theorem step3711 : f 3711 = 31237 := by
  refine certifiedStep 3711 31237 [(3, 1), (1237, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime1237, by decide⟩

private theorem step3737 : f 3737 = 37101 := by
  refine certifiedStep 3737 37101 [(37, 1), (101, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime37, by decide⟩
  · exact ⟨prime101, by decide⟩

private theorem step3783 : f 3783 = 31397 := by
  refine certifiedStep 3783 31397 [(3, 1), (13, 1), (97, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime97, by decide⟩

private theorem step19167 : f 19167 = 36389 := by
  refine certifiedStep 19167 36389 [(3, 1), (6389, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime6389, by decide⟩

private theorem step31237 : f 31237 = 31237 := by
  refine certifiedStep 31237 31237 [(31237, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime31237, by decide⟩

private theorem step31397 : f 31397 = 31397 := by
  refine certifiedStep 31397 31397 [(31397, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime31397, by decide⟩

private theorem step36389 : f 36389 = 36389 := by
  refine certifiedStep 36389 36389 [(36389, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime36389, by decide⟩

private theorem step37101 : f 37101 = 383149 := by
  refine certifiedStep 37101 383149 [(3, 1), (83, 1), (149, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime83, by decide⟩
  · exact ⟨prime149, by decide⟩

private theorem step383149 : f 383149 = 1329473 := by
  refine certifiedStep 383149 1329473 [(13, 1), (29473, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime29473, by decide⟩

private theorem step1329473 : f 1329473 = 10912197 := by
  refine certifiedStep 1329473 10912197 [(109, 1), (12197, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime109, by decide⟩
  · exact ⟨prime12197, by decide⟩

private theorem step10912197 : f 10912197 = 328312853 := by
  refine certifiedStep 10912197 328312853 [(3, 1), (283, 1), (12853, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime283, by decide⟩
  · exact ⟨prime12853, by decide⟩

private theorem step328312853 : f 328312853 = 1129846623 := by
  refine certifiedStep 328312853 1129846623 [(11, 1), (29846623, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime29846623, by decide⟩

private theorem step1129846623 : f 1129846623 = 3735159117 := by
  refine certifiedStep 1129846623 3735159117 [(3, 1), (73, 1), (5159117, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime73, by decide⟩
  · exact ⟨prime5159117, by decide⟩

private theorem step3735159117 : f 3735159117 = 31245053039 := by
  refine certifiedStep 3735159117 31245053039 [(3, 1), (1245053039, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime1245053039, by decide⟩

private theorem step31245053039 : f 31245053039 = 173977184859 := by
  refine certifiedStep 31245053039 173977184859 [(173, 1), (977, 1), (184859, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime173, by decide⟩
  · exact ⟨prime977, by decide⟩
  · exact ⟨prime184859, by decide⟩

private theorem step173977184859 : f 173977184859 = 3293176308321 := by
  refine certifiedStep 173977184859 3293176308321 [(3, 1), (29, 1), (317, 1), (6308321, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime29, by decide⟩
  · exact ⟨prime317, by decide⟩
  · exact ⟨prime6308321, by decide⟩

private theorem step3293176308321 : f 3293176308321 = 319269241788861 := by
  refine certifiedStep 3293176308321 319269241788861 [(3, 1), (19, 1), (269, 1), (2417, 1), (88861, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime19, by decide⟩
  · exact ⟨prime269, by decide⟩
  · exact ⟨prime2417, by decide⟩
  · exact ⟨prime88861, by decide⟩

private theorem step319269241788861 : f 319269241788861 = 371325123869195203 := by
  refine certifiedStep 319269241788861 371325123869195203 [(3, 1), (7, 1), (13, 1), (251, 1), (23869, 1), (195203, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime251, by decide⟩
  · exact ⟨prime23869, by decide⟩
  · exact ⟨prime195203, by decide⟩

private theorem step371325123869195203 : f 371325123869195203 = 1278647733810375857 := by
  refine certifiedStep 371325123869195203 1278647733810375857 [(127, 1), (86477, 1), (33810375857, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime127, by decide⟩
  · exact ⟨prime86477, by decide⟩
  · exact ⟨prime33810375857, by decide⟩

private theorem step1278647733810375857 : f 1278647733810375857 = 1665622037676698019 := by
  refine certifiedStep 1278647733810375857 1665622037676698019 [(166562203, 1), (7676698019, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime166562203, by decide⟩
  · exact ⟨prime7676698019, by decide⟩

private theorem step1665622037676698019 : f 1665622037676698019 = 31742715741254857303 := by
  refine certifiedStep 1665622037676698019 31742715741254857303 [(3, 2), (17, 1), (42715741, 1), (254857303, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime17, by decide⟩
  · exact ⟨prime42715741, by decide⟩
  · exact ⟨prime254857303, by decide⟩

private theorem step31742715741254857303 : f 31742715741254857303 = 56627509560552923867 := by
  refine certifiedStep 31742715741254857303 56627509560552923867 [(56627509, 1), (560552923867, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime56627509, by decide⟩
  · exact ⟨prime560552923867, by decide⟩

private theorem step56627509560552923867 : f 56627509560552923867 = 7231669691730466844339 := by
  refine certifiedStep 56627509560552923867 7231669691730466844339 [(7, 1), (23, 1), (1669, 1), (6917, 1), (30466844339, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime23, by decide⟩
  · exact ⟨prime1669, by decide⟩
  · exact ⟨prime6917, by decide⟩
  · exact ⟨prime30466844339, by decide⟩

private theorem step7231669691730466844339 : f 7231669691730466844339 = 29292141725615916779419 := by
  refine certifiedStep 7231669691730466844339 29292141725615916779419 [(292921, 1), (4172561, 1), (5916779419, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime292921, by decide⟩
  · exact ⟨prime4172561, by decide⟩
  · exact ⟨prime5916779419, by decide⟩

private theorem step29292141725615916779419 : f 29292141725615916779419 = 137674933167902648743559 := by
  refine certifiedStep 29292141725615916779419 137674933167902648743559 [(137, 1), (67493, 1), (3167902648743559, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime137, by decide⟩
  · exact ⟨prime67493, by decide⟩
  · exact ⟨prime3167902648743559, by decide⟩

private theorem step137674933167902648743559 : f 137674933167902648743559 = 431251319245481559237309 := by
  refine certifiedStep 137674933167902648743559 431251319245481559237309 [(431251, 1), (319245481559237309, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime431251, by decide⟩
  · exact ⟨prime319245481559237309, by decide⟩

private theorem step431251319245481559237309 : f 431251319245481559237309 = 31343374626164921848938423 := by
  refine certifiedStep 431251319245481559237309 31343374626164921848938423 [(3, 1), (13, 1), (4337, 1), (46261, 1), (64921, 1), (848938423, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime4337, by decide⟩
  · exact ⟨prime46261, by decide⟩
  · exact ⟨prime64921, by decide⟩
  · exact ⟨prime848938423, by decide⟩

private theorem step31343374626164921848938423 : f 31343374626164921848938423 = 3134421181786082892053206717 := by
  refine certifiedStep 31343374626164921848938423 3134421181786082892053206717 [(3, 1), (13, 1), (4421, 1), (181786082892053206717, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime4421, by decide⟩
  · exact ⟨prime181786082892053206717, by decide⟩

private theorem step3134421181786082892053206717 : f 3134421181786082892053206717 = 75715199153821333128024674941 := by
  refine certifiedStep 3134421181786082892053206717 75715199153821333128024674941 [(7, 1), (571, 1), (51991, 1), (538213331, 1), (28024674941, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime571, by decide⟩
  · exact ⟨prime51991, by decide⟩
  · exact ⟨prime538213331, by decide⟩
  · exact ⟨prime28024674941, by decide⟩

private theorem step75715199153821333128024674941 : f 75715199153821333128024674941 = 115709686789654354888125228569 := by
  refine certifiedStep 75715199153821333128024674941 115709686789654354888125228569 [(115709686789, 1), (654354888125228569, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime115709686789, by decide⟩
  · exact ⟨prime654354888125228569, by decide⟩

private theorem step115709686789654354888125228569 : f 115709686789654354888125228569 = 315031478278370974184371572211 := by
  refine certifiedStep 115709686789654354888125228569 315031478278370974184371572211 [(31, 1), (50314782783709, 1), (74184371572211, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime31, by decide⟩
  · exact ⟨prime50314782783709, by decide⟩
  · exact ⟨prime74184371572211, by decide⟩

private theorem step315031478278370974184371572211 : f 315031478278370974184371572211 = 19797186041838357425713338412621 := by
  refine certifiedStep 315031478278370974184371572211 19797186041838357425713338412621 [(19, 1), (797, 1), (186041, 1), (8383574257, 1), (13338412621, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime19, by decide⟩
  · exact ⟨prime797, by decide⟩
  · exact ⟨prime186041, by decide⟩
  · exact ⟨prime8383574257, by decide⟩
  · exact ⟨prime13338412621, by decide⟩

private theorem step19797186041838357425713338412621 : f 19797186041838357425713338412621 = 798313833059832182629523071925391 := by
  refine certifiedStep 19797186041838357425713338412621 798313833059832182629523071925391 [(79, 1), (83, 1), (1383305983, 1), (2182629523071925391, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime79, by decide⟩
  · exact ⟨prime83, by decide⟩
  · exact ⟨prime1383305983, by decide⟩
  · exact ⟨prime2182629523071925391, by decide⟩

private theorem step798313833059832182629523071925391 : f 798313833059832182629523071925391 = 323193203355131932947895730581350411 := by
  refine certifiedStep 798313833059832182629523071925391 323193203355131932947895730581350411 [(3, 1), (23, 1), (193, 1), (20335513193, 1), (2947895730581350411, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime23, by decide⟩
  · exact ⟨prime193, by decide⟩
  · exact ⟨prime20335513193, by decide⟩
  · exact ⟨prime2947895730581350411, by decide⟩

private theorem step323193203355131932947895730581350411 : f 323193203355131932947895730581350411 = 3633475251422759511700635779268162487 := by
  refine certifiedStep 323193203355131932947895730581350411 3633475251422759511700635779268162487 [(3, 1), (63347525142275951, 1), (1700635779268162487, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime63347525142275951, by decide⟩
  · exact ⟨prime1700635779268162487, by decide⟩

private theorem step3633475251422759511700635779268162487 : f 3633475251422759511700635779268162487 = 715732072579170750776179761251940616069 := by
  refine certifiedStep 3633475251422759511700635779268162487 715732072579170750776179761251940616069 [(7, 1), (1573207, 1), (25791707, 1), (50776179761, 1), (251940616069, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime1573207, by decide⟩
  · exact ⟨prime25791707, by decide⟩
  · exact ⟨prime50776179761, by decide⟩
  · exact ⟨prime251940616069, by decide⟩

private theorem step715732072579170750776179761251940616069 : f 715732072579170750776179761251940616069 = 111133113040452527750536089487371671618301 := by
  refine certifiedStep 715732072579170750776179761251940616069 111133113040452527750536089487371671618301 [(11, 1), (113, 1), (311, 1), (304045252775053, 1), (6089487371671618301, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime113, by decide⟩
  · exact ⟨prime311, by decide⟩
  · exact ⟨prime304045252775053, by decide⟩
  · exact ⟨prime6089487371671618301, by decide⟩

private theorem step111133113040452527750536089487371671618301 : f 111133113040452527750536089487371671618301 = 337044371013484175916845363162457223872767 := by
  refine certifiedStep 111133113040452527750536089487371671618301 337044371013484175916845363162457223872767 [(3, 1), (37044371013484175916845363162457223872767, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime37044371013484175916845363162457223872767, by decide⟩

private theorem step337044371013484175916845363162457223872767 : f 337044371013484175916845363162457223872767 = 600786265746023650415772039896672001633247 := by
  refine certifiedStep 337044371013484175916845363162457223872767 600786265746023650415772039896672001633247 [(6007, 1), (86265746023, 1), (650415772039896672001633247, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime6007, by decide⟩
  · exact ⟨prime86265746023, by decide⟩
  · exact ⟨prime650415772039896672001633247, by decide⟩

private theorem step600786265746023650415772039896672001633247 : f 600786265746023650415772039896672001633247 = 41592968331707725172597443263882901217173677 := by
  refine certifiedStep 600786265746023650415772039896672001633247 41592968331707725172597443263882901217173677 [(41, 1), (59, 1), (29683, 1), (31707725172597443, 1), (263882901217173677, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime41, by decide⟩
  · exact ⟨prime59, by decide⟩
  · exact ⟨prime29683, by decide⟩
  · exact ⟨prime31707725172597443, by decide⟩
  · exact ⟨prime263882901217173677, by decide⟩

private theorem step41592968331707725172597443263882901217173677 : f 41592968331707725172597443263882901217173677 = 37191543181248296727205656141600686246555808649 := by
  refine certifiedStep 41592968331707725172597443263882901217173677 37191543181248296727205656141600686246555808649 [(3, 1), (7, 1), (19, 1), (1543181, 1), (2482967, 1), (27205656141600686246555808649, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime19, by decide⟩
  · exact ⟨prime1543181, by decide⟩
  · exact ⟨prime2482967, by decide⟩
  · exact ⟨prime27205656141600686246555808649, by decide⟩

private theorem step37191543181248296727205656141600686246555808649 : f 37191543181248296727205656141600686246555808649 = 43007178647754125939534437445118137650230472397 := by
  refine certifiedStep 37191543181248296727205656141600686246555808649 43007178647754125939534437445118137650230472397 [(4300717, 1), (8647754125939534437445118137650230472397, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime4300717, by decide⟩
  · exact ⟨prime8647754125939534437445118137650230472397, by decide⟩

private theorem step43007178647754125939534437445118137650230472397 : f 43007178647754125939534437445118137650230472397 = 2491713849533097124626405237012902075659352963953 := by
  refine certifiedStep 43007178647754125939534437445118137650230472397 2491713849533097124626405237012902075659352963953 [(24917, 1), (13849533097, 1), (124626405237012902075659352963953, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime24917, by decide⟩
  · exact ⟨prime13849533097, by decide⟩
  · exact ⟨prime124626405237012902075659352963953, by decide⟩

private theorem step2491713849533097124626405237012902075659352963953 : f 2491713849533097124626405237012902075659352963953 = 17146571402913711595566259131588994239744667821409 := by
  refine certifiedStep 2491713849533097124626405237012902075659352963953 17146571402913711595566259131588994239744667821409 [(17, 1), (146571402913711595566259131588994239744667821409, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime17, by decide⟩
  · exact ⟨prime146571402913711595566259131588994239744667821409, by decide⟩

private theorem step17146571402913711595566259131588994239744667821409 : f 17146571402913711595566259131588994239744667821409 = 281653591426551445905817471029347687259810673861199 := by
  refine certifiedStep 17146571402913711595566259131588994239744667821409 281653591426551445905817471029347687259810673861199 [(281653, 1), (59142655144590581747, 1), (1029347687259810673861199, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime281653, by decide⟩
  · exact ⟨prime59142655144590581747, by decide⟩
  · exact ⟨prime1029347687259810673861199, by decide⟩

private theorem step281653591426551445905817471029347687259810673861199 : f 281653591426551445905817471029347687259810673861199 = 111583361128722527664332839332434732716054373409182193 := by
  refine certifiedStep 281653591426551445905817471029347687259810673861199 111583361128722527664332839332434732716054373409182193 [(11, 1), (1583, 1), (3611287, 1), (225276643, 1), (3283933243473271, 1), (6054373409182193, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime1583, by decide⟩
  · exact ⟨prime3611287, by decide⟩
  · exact ⟨prime225276643, by decide⟩
  · exact ⟨prime3283933243473271, by decide⟩
  · exact ⟨prime6054373409182193, by decide⟩

private theorem step111583361128722527664332839332434732716054373409182193 : f 111583361128722527664332839332434732716054373409182193 = 326326970219924295819711668883248316143264088262156762437 := by
  refine certifiedStep 111583361128722527664332839332434732716054373409182193 326326970219924295819711668883248316143264088262156762437 [(3, 1), (263, 1), (269, 1), (702199, 1), (242958197, 1), (11668883248316143, 1), (264088262156762437, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime263, by decide⟩
  · exact ⟨prime269, by decide⟩
  · exact ⟨prime702199, by decide⟩
  · exact ⟨prime242958197, by decide⟩
  · exact ⟨prime11668883248316143, by decide⟩
  · exact ⟨prime264088262156762437, by decide⟩

private theorem step326326970219924295819711668883248316143264088262156762437 : f 326326970219924295819711668883248316143264088262156762437 = 313592753296148777187482909242015610908714650422309632509153 := by
  refine certifiedStep 326326970219924295819711668883248316143264088262156762437 313592753296148777187482909242015610908714650422309632509153 [(3, 1), (13, 1), (59, 1), (2753, 1), (29614877, 1), (7187482909, 1), (242015610908714650422309632509153, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime59, by decide⟩
  · exact ⟨prime2753, by decide⟩
  · exact ⟨prime29614877, by decide⟩
  · exact ⟨prime7187482909, by decide⟩
  · exact ⟨prime242015610908714650422309632509153, by decide⟩

private theorem step313592753296148777187482909242015610908714650422309632509153 : f 313592753296148777187482909242015610908714650422309632509153 = 334843639255127641909720323249112845656523850046923292501017 := by
  refine certifiedStep 313592753296148777187482909242015610908714650422309632509153 334843639255127641909720323249112845656523850046923292501017 [(3, 2), (34843639255127641909720323249112845656523850046923292501017, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime34843639255127641909720323249112845656523850046923292501017, by decide⟩

private theorem step334843639255127641909720323249112845656523850046923292501017 : f 334843639255127641909720323249112845656523850046923292501017 = 3744960165369196327618800125004044947843401652559423281056659 := by
  refine certifiedStep 334843639255127641909720323249112845656523850046923292501017 3744960165369196327618800125004044947843401652559423281056659 [(37, 1), (449, 1), (601, 1), (653, 1), (6919632761, 1), (8800125004044947, 1), (843401652559423281056659, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime37, by decide⟩
  · exact ⟨prime449, by decide⟩
  · exact ⟨prime601, by decide⟩
  · exact ⟨prime653, by decide⟩
  · exact ⟨prime6919632761, by decide⟩
  · exact ⟨prime8800125004044947, by decide⟩
  · exact ⟨prime843401652559423281056659, by decide⟩

private theorem step3744960165369196327618800125004044947843401652559423281056659 : f 3744960165369196327618800125004044947843401652559423281056659 = 37424323854616923066904011177711620437126636835243119410815149 := by
  refine certifiedStep 3744960165369196327618800125004044947843401652559423281056659 37424323854616923066904011177711620437126636835243119410815149 [(37, 1), (4243, 1), (23854616923066904011177711620437126636835243119410815149, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime37, by decide⟩
  · exact ⟨prime4243, by decide⟩
  · exact ⟨prime23854616923066904011177711620437126636835243119410815149, by decide⟩

private theorem step37424323854616923066904011177711620437126636835243119410815149 : f 37424323854616923066904011177711620437126636835243119410815149 = 1354716717331481625468949720904189523789975908712150630248539183 := by
  refine certifiedStep 37424323854616923066904011177711620437126636835243119410815149 1354716717331481625468949720904189523789975908712150630248539183 [(13, 1), (547, 1), (167173, 1), (31481625468949720904189523789975908712150630248539183, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime547, by decide⟩
  · exact ⟨prime167173, by decide⟩
  · exact ⟨prime31481625468949720904189523789975908712150630248539183, by decide⟩

private theorem step1354716717331481625468949720904189523789975908712150630248539183 : f 1354716717331481625468949720904189523789975908712150630248539183 = 472563491898983404297031647057173889177985724431406826891477659793 := by
  refine certifiedStep 1354716717331481625468949720904189523789975908712150630248539183 472563491898983404297031647057173889177985724431406826891477659793 [(47, 1), (256349, 1), (1898983, 1), (40429703, 1), (1647057173, 1), (889177985724431406826891477659793, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime47, by decide⟩
  · exact ⟨prime256349, by decide⟩
  · exact ⟨prime1898983, by decide⟩
  · exact ⟨prime40429703, by decide⟩
  · exact ⟨prime1647057173, by decide⟩
  · exact ⟨prime889177985724431406826891477659793, by decide⟩

private theorem step472563491898983404297031647057173889177985724431406826891477659793 : f 472563491898983404297031647057173889177985724431406826891477659793 = 72913926996403386512461844857066099690288952062407859370823822027419 := by
  refine certifiedStep 472563491898983404297031647057173889177985724431406826891477659793 72913926996403386512461844857066099690288952062407859370823822027419 [(7, 1), (29, 1), (139, 1), (2699, 1), (640338651246184485706609, 1), (9690288952062407859370823822027419, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime29, by decide⟩
  · exact ⟨prime139, by decide⟩
  · exact ⟨prime2699, by decide⟩
  · exact ⟨prime640338651246184485706609, by decide⟩
  · exact ⟨prime9690288952062407859370823822027419, by decide⟩

private theorem step72913926996403386512461844857066099690288952062407859370823822027419 : f 72913926996403386512461844857066099690288952062407859370823822027419 = 8931259261036397110040245575465705269315718052691125142746353346599139 := by
  refine certifiedStep 72913926996403386512461844857066099690288952062407859370823822027419 8931259261036397110040245575465705269315718052691125142746353346599139 [(89, 1), (31259, 1), (2610363971, 1), (10040245575465705269315718052691125142746353346599139, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime89, by decide⟩
  · exact ⟨prime31259, by decide⟩
  · exact ⟨prime2610363971, by decide⟩
  · exact ⟨prime10040245575465705269315718052691125142746353346599139, by decide⟩

private theorem step8931259261036397110040245575465705269315718052691125142746353346599139 : f 8931259261036397110040245575465705269315718052691125142746353346599139 = 113733272631579293879541804732934441371441172683358801814591719197237923 := by
  refine certifiedStep 8931259261036397110040245575465705269315718052691125142746353346599139 113733272631579293879541804732934441371441172683358801814591719197237923 [(11, 2), (373327, 1), (263157929, 1), (38795418047, 1), (329344413714411726833, 1), (58801814591719197237923, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime373327, by decide⟩
  · exact ⟨prime263157929, by decide⟩
  · exact ⟨prime38795418047, by decide⟩
  · exact ⟨prime329344413714411726833, by decide⟩
  · exact ⟨prime58801814591719197237923, by decide⟩

private theorem step113733272631579293879541804732934441371441172683358801814591719197237923 : f 113733272631579293879541804732934441371441172683358801814591719197237923 = 191667266473438111387930953386610476446950525467033462280948783625515888691 := by
  refine certifiedStep 113733272631579293879541804732934441371441172683358801814591719197237923 191667266473438111387930953386610476446950525467033462280948783625515888691 [(19, 1), (1667, 1), (26647, 1), (34381, 1), (113879309, 1), (5338661047, 1), (6446950525467033462280948783625515888691, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime19, by decide⟩
  · exact ⟨prime1667, by decide⟩
  · exact ⟨prime26647, by decide⟩
  · exact ⟨prime34381, by decide⟩
  · exact ⟨prime113879309, by decide⟩
  · exact ⟨prime5338661047, by decide⟩
  · exact ⟨prime6446950525467033462280948783625515888691, by decide⟩

private theorem step191667266473438111387930953386610476446950525467033462280948783625515888691 : f 191667266473438111387930953386610476446950525467033462280948783625515888691 = 11421435287764386723701828136680564508165843340115745158539472555058285496351 := by
  refine certifiedStep 191667266473438111387930953386610476446950525467033462280948783625515888691 11421435287764386723701828136680564508165843340115745158539472555058285496351 [(11, 1), (421, 1), (4352877643867, 1), (237018281366805645081658433, 1), (40115745158539472555058285496351, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime421, by decide⟩
  · exact ⟨prime4352877643867, by decide⟩
  · exact ⟨prime237018281366805645081658433, by decide⟩
  · exact ⟨prime40115745158539472555058285496351, by decide⟩

private theorem step11421435287764386723701828136680564508165843340115745158539472555058285496351 : f 11421435287764386723701828136680564508165843340115745158539472555058285496351 = 711493171837827976109043061216566468586779024171586416376904188147366561736593 := by
  refine certifiedStep 11421435287764386723701828136680564508165843340115745158539472555058285496351 711493171837827976109043061216566468586779024171586416376904188147366561736593 [(7, 1), (11, 1), (4931, 1), (7183782797610904306121, 1), (656646858677902417158641, 1), (6376904188147366561736593, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime4931, by decide⟩
  · exact ⟨prime7183782797610904306121, by decide⟩
  · exact ⟨prime656646858677902417158641, by decide⟩
  · exact ⟨prime6376904188147366561736593, by decide⟩

private theorem step711493171837827976109043061216566468586779024171586416376904188147366561736593 : f 711493171837827976109043061216566468586779024171586416376904188147366561736593 = 2924534247304752688831346312455743671330578587040399531599203592694736777990917 := by
  refine certifiedStep 711493171837827976109043061216566468586779024171586416376904188147366561736593 2924534247304752688831346312455743671330578587040399531599203592694736777990917 [(29, 1), (24534247304752688831346312455743671330578587040399531599203592694736777990917, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨prime29, by decide⟩
  · exact ⟨prime24534247304752688831346312455743671330578587040399531599203592694736777990917, by decide⟩

private theorem step2924534247304752688831346312455743671330578587040399531599203592694736777990917 : f 2924534247304752688831346312455743671330578587040399531599203592694736777990917 = 74040669103396394695487755292549904570461110394292861158825769113240674915633199 := by
  refine certifiedStep 2924534247304752688831346312455743671330578587040399531599203592694736777990917 74040669103396394695487755292549904570461110394292861158825769113240674915633199 [(7, 1), (4040669, 1), (103396394695487755292549904570461110394292861158825769113240674915633199, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime4040669, by decide⟩
  · exact ⟨prime103396394695487755292549904570461110394292861158825769113240674915633199, by decide⟩

private theorem step74040669103396394695487755292549904570461110394292861158825769113240674915633199 : f 74040669103396394695487755292549904570461110394292861158825769113240674915633199 = 731443110029422801618022275388725938785770860984505361423267890134695829115143347 := by
  refine certifiedStep 74040669103396394695487755292549904570461110394292861158825769113240674915633199 731443110029422801618022275388725938785770860984505361423267890134695829115143347 [(7, 2), (31, 1), (443, 1), (110029422801618022275388725938785770860984505361423267890134695829115143347, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime31, by decide⟩
  · exact ⟨prime443, by decide⟩
  · exact ⟨prime110029422801618022275388725938785770860984505361423267890134695829115143347, by decide⟩

private theorem step731443110029422801618022275388725938785770860984505361423267890134695829115143347 : f 731443110029422801618022275388725938785770860984505361423267890134695829115143347 = 23777007831686902876993931823615494772755308246775070138782296344509264076357638013 := by
  refine certifiedStep 731443110029422801618022275388725938785770860984505361423267890134695829115143347 23777007831686902876993931823615494772755308246775070138782296344509264076357638013 [(2377700783, 1), (168690287699393, 1), (1823615494772755308246775070138782296344509264076357638013, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime2377700783, by decide⟩
  · exact ⟨prime168690287699393, by decide⟩
  · exact ⟨prime1823615494772755308246775070138782296344509264076357638013, by decide⟩

private theorem step23777007831686902876993931823615494772755308246775070138782296344509264076357638013 : f 23777007831686902876993931823615494772755308246775070138782296344509264076357638013 = 37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 := by
  refine certifiedStep 23777007831686902876993931823615494772755308246775070138782296344509264076357638013 37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 [(3, 2), (7, 1), (11, 1), (13, 1), (7760284338619, 1), (107235240740441492002547, 1), (3171505351939469845613713816728722245169549, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime13, by decide⟩
  · exact ⟨prime7760284338619, by decide⟩
  · exact ⟨prime107235240740441492002547, by decide⟩
  · exact ⟨prime3171505351939469845613713816728722245169549, by decide⟩

private theorem step37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 : f 37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 = 374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 := by
  refine certifiedStep 37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 [(3, 1), (7, 1), (47103007092675827, 1), (37517954083085376338949988365486025095896304034769627343880305594947, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨prime3, by decide⟩
  · exact ⟨prime7, by decide⟩
  · exact ⟨prime47103007092675827, by decide⟩
  · exact ⟨prime37517954083085376338949988365486025095896304034769627343880305594947, by decide⟩

private theorem step374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 : f 374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 = 114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 := by
  refine certifiedStep 374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 [(11, 1), (4111, 1), (149871017, 1), (109284066078503773478806552213, 1), (505918977366451462492744295575683419544842867, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime11, by decide⟩
  · exact ⟨prime4111, by decide⟩
  · exact ⟨prime149871017, by decide⟩
  · exact ⟨prime109284066078503773478806552213, by decide⟩
  · exact ⟨prime505918977366451462492744295575683419544842867, by decide⟩

private theorem step114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 : f 114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 = 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 := by
  refine certifiedStep 114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 [(107847040513397827873840118687, 1), (850377567200679155367842350813, 1), (1244251161169920035204527600657, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨prime107847040513397827873840118687, by decide⟩
  · exact ⟨prime850377567200679155367842350813, by decide⟩
  · exact ⟨prime1244251161169920035204527600657, by decide⟩

private theorem step1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 : f 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 = 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 := by
  refine certifiedStep 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 [(1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657, 1)] ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact ⟨prime1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657, by decide⟩

private theorem reach1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 : f (f^[0] 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657) = f^[0] 1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657 := by simpa using step1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657

private theorem reach0 : f (f^[0] 0) = f^[0] 0 := by simpa using step0

private theorem reach2 : f (f^[0] 2) = f^[0] 2 := by simpa using step2

private theorem reach3 : f (f^[0] 3) = f^[0] 3 := by simpa using step3

private theorem reach5 : f (f^[0] 5) = f^[0] 5 := by simpa using step5

private theorem reach23 : f (f^[0] 23) = f^[0] 23 := by simpa using step23

private theorem reach7 : f (f^[0] 7) = f^[0] 7 := by simpa using step7

private theorem reach11 : f (f^[0] 11) = f^[0] 11 := by simpa using step11

private theorem reach13 : f (f^[0] 13) = f^[0] 13 := by simpa using step13

private theorem reach1129 : f (f^[0] 1129) = f^[0] 1129 := by simpa using step1129

private theorem reach17 : f (f^[0] 17) = f^[0] 17 := by simpa using step17

private theorem reach19 : f (f^[0] 19) = f^[0] 19 := by simpa using step19

private theorem reach37 : f (f^[0] 37) = f^[0] 37 := by simpa using step37

private theorem reach211 : f (f^[0] 211) = f^[0] 211 := by simpa using step211

private theorem reach3251 : f (f^[0] 3251) = f^[0] 3251 := by simpa using step3251

private theorem reach29 : f (f^[0] 29) = f^[0] 29 := by simpa using step29

private theorem reach547 : f (f^[0] 547) = f^[0] 547 := by simpa using step547

private theorem reach31 : f (f^[0] 31) = f^[0] 31 := by simpa using step31

private theorem reach311 : f (f^[0] 311) = f^[0] 311 := by simpa using step311

private theorem reach31397 : f (f^[0] 31397) = f^[0] 31397 := by simpa using step31397

private theorem reach373 : f (f^[0] 373) = f^[0] 373 := by simpa using step373

private theorem reach313 : f (f^[0] 313) = f^[0] 313 := by simpa using step313

private theorem reach41 : f (f^[0] 41) = f^[0] 41 := by simpa using step41

private theorem reach379 : f (f^[0] 379) = f^[0] 379 := by simpa using step379

private theorem reach43 : f (f^[0] 43) = f^[0] 43 := by simpa using step43

private theorem reach223 : f (f^[0] 223) = f^[0] 223 := by simpa using step223

private theorem reach47 : f (f^[0] 47) = f^[0] 47 := by simpa using step47

private theorem reach317 : f (f^[0] 317) = f^[0] 317 := by simpa using step317

private theorem reach53 : f (f^[0] 53) = f^[0] 53 := by simpa using step53

private theorem reach773 : f (f^[0] 773) = f^[0] 773 := by simpa using step773

private theorem reach229 : f (f^[0] 229) = f^[0] 229 := by simpa using step229

private theorem reach59 : f (f^[0] 59) = f^[0] 59 := by simpa using step59

private theorem reach61 : f (f^[0] 61) = f^[0] 61 := by simpa using step61

private theorem reach31237 : f (f^[0] 31237) = f^[0] 31237 := by simpa using step31237

private theorem reach2311 : f (f^[0] 2311) = f^[0] 2311 := by simpa using step2311

private theorem reach67 : f (f^[0] 67) = f^[0] 67 := by simpa using step67

private theorem reach3191 : f (f^[0] 3191) = f^[0] 3191 := by simpa using step3191

private theorem reach257 : f (f^[0] 257) = f^[0] 257 := by simpa using step257

private theorem reach71 : f (f^[0] 71) = f^[0] 71 := by simpa using step71

private theorem reach73 : f (f^[0] 73) = f^[0] 73 := by simpa using step73

private theorem reach3257 : f (f^[0] 3257) = f^[0] 3257 := by simpa using step3257

private theorem reach79 : f (f^[0] 79) = f^[0] 79 := by simpa using step79

private theorem reach241 : f (f^[0] 241) = f^[0] 241 := by simpa using step241

private theorem reach83 : f (f^[0] 83) = f^[0] 83 := by simpa using step83

private theorem reach3137 : f (f^[0] 3137) = f^[0] 3137 := by simpa using step3137

private theorem reach383 : f (f^[0] 383) = f^[0] 383 := by simpa using step383

private theorem reach89 : f (f^[0] 89) = f^[0] 89 := by simpa using step89

private theorem reach331 : f (f^[0] 331) = f^[0] 331 := by simpa using step331

private theorem reach1319 : f (f^[0] 1319) = f^[0] 1319 := by simpa using step1319

private theorem reach36389 : f (f^[0] 36389) = f^[0] 36389 := by simpa using step36389

private theorem reach97 : f (f^[0] 97) = f^[0] 97 := by simpa using step97

private theorem reach114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 : f (f^[1] 114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867) = f^[1] 114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 := reachStep step114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867 reach1078470405133978278738401186878503775672006791553678423508131244251161169920035204527600657

private theorem reach1 : f (f^[1] 1) = f^[1] 1 := reachStep step1 reach0

private theorem reach4 : f (f^[1] 4) = f^[1] 4 := reachStep step4 reach2

private theorem reach6 : f (f^[1] 6) = f^[1] 6 := reachStep step6 reach23

private theorem reach8 : f (f^[1] 8) = f^[1] 8 := reachStep step8 reach2

private theorem reach9 : f (f^[1] 9) = f^[1] 9 := reachStep step9 reach3

private theorem reach25 : f (f^[1] 25) = f^[1] 25 := reachStep step25 reach5

private theorem reach12 : f (f^[1] 12) = f^[1] 12 := reachStep step12 reach23

private theorem reach27 : f (f^[1] 27) = f^[1] 27 := reachStep step27 reach3

private theorem reach319 : f (f^[1] 319) = f^[1] 319 := reachStep step319 reach1129

private theorem reach16 : f (f^[1] 16) = f^[1] 16 := reachStep step16 reach2

private theorem reach18 : f (f^[1] 18) = f^[1] 18 := reachStep step18 reach23

private theorem reach21 : f (f^[1] 21) = f^[1] 21 := reachStep step21 reach37

private theorem reach22 : f (f^[1] 22) = f^[1] 22 := reachStep step22 reach211

private theorem reach24 : f (f^[1] 24) = f^[1] 24 := reachStep step24 reach23

private theorem reach753 : f (f^[1] 753) = f^[1] 753 := reachStep step753 reach3251

private theorem reach235 : f (f^[1] 235) = f^[1] 235 := reachStep step235 reach547

private theorem reach32 : f (f^[1] 32) = f^[1] 32 := reachStep step32 reach2

private theorem reach33 : f (f^[1] 33) = f^[1] 33 := reachStep step33 reach311

private theorem reach3783 : f (f^[1] 3783) = f^[1] 3783 := reachStep step3783 reach31397

private theorem reach36 : f (f^[1] 36) = f^[1] 36 := reachStep step36 reach23

private theorem reach219 : f (f^[1] 219) = f^[1] 219 := reachStep step219 reach373

private theorem reach39 : f (f^[1] 39) = f^[1] 39 := reachStep step39 reach313

private theorem reach237 : f (f^[1] 237) = f^[1] 237 := reachStep step237 reach379

private theorem reach44 : f (f^[1] 44) = f^[1] 44 := reachStep step44 reach211

private theorem reach46 : f (f^[1] 46) = f^[1] 46 := reachStep step46 reach223

private theorem reach48 : f (f^[1] 48) = f^[1] 48 := reachStep step48 reach23

private theorem reach49 : f (f^[1] 49) = f^[1] 49 := reachStep step49 reach7

private theorem reach51 : f (f^[1] 51) = f^[1] 51 := reachStep step51 reach317

private theorem reach54 : f (f^[1] 54) = f^[1] 54 := reachStep step54 reach23

private theorem reach511 : f (f^[1] 511) = f^[1] 511 := reachStep step511 reach773

private theorem reach58 : f (f^[1] 58) = f^[1] 58 := reachStep step58 reach229

private theorem reach3711 : f (f^[1] 3711) = f^[1] 3711 := reachStep step3711 reach31237

private theorem reach63 : f (f^[1] 63) = f^[1] 63 := reachStep step63 reach37

private theorem reach64 : f (f^[1] 64) = f^[1] 64 := reachStep step64 reach2

private theorem reach66 : f (f^[1] 66) = f^[1] 66 := reachStep step66 reach2311

private theorem reach1719 : f (f^[1] 1719) = f^[1] 1719 := reachStep step1719 reach3191

private theorem reach70 : f (f^[1] 70) = f^[1] 70 := reachStep step70 reach257

private theorem reach72 : f (f^[1] 72) = f^[1] 72 := reachStep step72 reach23

private theorem reach711 : f (f^[1] 711) = f^[1] 711 := reachStep step711 reach379

private theorem reach2313 : f (f^[1] 2313) = f^[1] 2313 := reachStep step2313 reach3257

private theorem reach81 : f (f^[1] 81) = f^[1] 81 := reachStep step81 reach3

private theorem reach82 : f (f^[1] 82) = f^[1] 82 := reachStep step82 reach241

private theorem reach1147 : f (f^[1] 1147) = f^[1] 1147 := reachStep step1147 reach3137

private theorem reach243 : f (f^[1] 243) = f^[1] 243 := reachStep step243 reach3

private theorem reach747 : f (f^[1] 747) = f^[1] 747 := reachStep step747 reach383

private theorem reach88 : f (f^[1] 88) = f^[1] 88 := reachStep step88 reach211

private theorem reach92 : f (f^[1] 92) = f^[1] 92 := reachStep step92 reach223

private theorem reach93 : f (f^[1] 93) = f^[1] 93 := reachStep step93 reach331

private theorem reach247 : f (f^[1] 247) = f^[1] 247 := reachStep step247 reach1319

private theorem reach19167 : f (f^[1] 19167) = f^[1] 19167 := reachStep step19167 reach36389

private theorem reach96 : f (f^[1] 96) = f^[1] 96 := reachStep step96 reach23

private theorem reach99 : f (f^[1] 99) = f^[1] 99 := reachStep step99 reach311

private theorem reach374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 : f (f^[2] 374710300709267582737517954083085376338949988365486025095896304034769627343880305594947) = f^[2] 374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 := reachStep step374710300709267582737517954083085376338949988365486025095896304034769627343880305594947 reach114111149871017109284066078503773478806552213505918977366451462492744295575683419544842867

private theorem reach10 : f (f^[2] 10) = f^[2] 10 := reachStep step10 reach25

private theorem reach14 : f (f^[2] 14) = f^[2] 14 := reachStep step14 reach27

private theorem reach57 : f (f^[2] 57) = f^[2] 57 := reachStep step57 reach319

private theorem reach20 : f (f^[2] 20) = f^[2] 20 := reachStep step20 reach25

private theorem reach371 : f (f^[2] 371) = f^[2] 371 := reachStep step371 reach753

private theorem reach28 : f (f^[2] 28) = f^[2] 28 := reachStep step28 reach27

private theorem reach30 : f (f^[2] 30) = f^[2] 30 := reachStep step30 reach235

private theorem reach1743 : f (f^[2] 1743) = f^[2] 1743 := reachStep step1743 reach3783

private theorem reach38 : f (f^[2] 38) = f^[2] 38 := reachStep step38 reach219

private theorem reach40 : f (f^[2] 40) = f^[2] 40 := reachStep step40 reach25

private theorem reach42 : f (f^[2] 42) = f^[2] 42 := reachStep step42 reach237

private theorem reach50 : f (f^[2] 50) = f^[2] 50 := reachStep step50 reach25

private theorem reach55 : f (f^[2] 55) = f^[2] 55 := reachStep step55 reach511

private theorem reach56 : f (f^[2] 56) = f^[2] 56 := reachStep step56 reach27

private theorem reach60 : f (f^[2] 60) = f^[2] 60 := reachStep step60 reach235

private theorem reach231 : f (f^[2] 231) = f^[2] 231 := reachStep step231 reach3711

private theorem reach513 : f (f^[2] 513) = f^[2] 513 := reachStep step513 reach319

private theorem reach323 : f (f^[2] 323) = f^[2] 323 := reachStep step323 reach1719

private theorem reach74 : f (f^[2] 74) = f^[2] 74 := reachStep step74 reach237

private theorem reach76 : f (f^[2] 76) = f^[2] 76 := reachStep step76 reach219

private theorem reach77 : f (f^[2] 77) = f^[2] 77 := reachStep step77 reach711

private theorem reach78 : f (f^[2] 78) = f^[2] 78 := reachStep step78 reach2313

private theorem reach80 : f (f^[2] 80) = f^[2] 80 := reachStep step80 reach25

private theorem reach84 : f (f^[2] 84) = f^[2] 84 := reachStep step84 reach237

private theorem reach517 : f (f^[2] 517) = f^[2] 517 := reachStep step517 reach1147

private theorem reach86 : f (f^[2] 86) = f^[2] 86 := reachStep step86 reach243

private theorem reach329 : f (f^[2] 329) = f^[2] 329 := reachStep step329 reach747

private theorem reach90 : f (f^[2] 90) = f^[2] 90 := reachStep step90 reach235

private theorem reach94 : f (f^[2] 94) = f^[2] 94 := reachStep step94 reach247

private theorem reach3173 : f (f^[2] 3173) = f^[2] 3173 := reachStep step3173 reach19167

private theorem reach98 : f (f^[2] 98) = f^[2] 98 := reachStep step98 reach27

private theorem reach100 : f (f^[2] 100) = f^[2] 100 := reachStep step100 reach25

private theorem reach37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 : f (f^[3] 37111377602843386191072352407404414920025473171505351939469845613713816728722245169549) = f^[3] 37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 := reachStep step37111377602843386191072352407404414920025473171505351939469845613713816728722245169549 reach374710300709267582737517954083085376338949988365486025095896304034769627343880305594947

private theorem reach35 : f (f^[3] 35) = f^[3] 35 := reachStep step35 reach57

private theorem reach213 : f (f^[3] 213) = f^[3] 213 := reachStep step213 reach371

private theorem reach731 : f (f^[3] 731) = f^[3] 731 := reachStep step731 reach1743

private theorem reach62 : f (f^[3] 62) = f^[3] 62 := reachStep step62 reach231

private theorem reach65 : f (f^[3] 65) = f^[3] 65 := reachStep step65 reach513

private theorem reach69 : f (f^[3] 69) = f^[3] 69 := reachStep step69 reach323

private theorem reach85 : f (f^[3] 85) = f^[3] 85 := reachStep step85 reach517

private theorem reach87 : f (f^[3] 87) = f^[3] 87 := reachStep step87 reach329

private theorem reach519 : f (f^[3] 519) = f^[3] 519 := reachStep step519 reach3173

private theorem reach23777007831686902876993931823615494772755308246775070138782296344509264076357638013 : f (f^[4] 23777007831686902876993931823615494772755308246775070138782296344509264076357638013) = f^[4] 23777007831686902876993931823615494772755308246775070138782296344509264076357638013 := reachStep step23777007831686902876993931823615494772755308246775070138782296344509264076357638013 reach37111377602843386191072352407404414920025473171505351939469845613713816728722245169549

private theorem reach15 : f (f^[4] 15) = f^[4] 15 := reachStep step15 reach35

private theorem reach26 : f (f^[4] 26) = f^[4] 26 := reachStep step26 reach213

private theorem reach217 : f (f^[4] 217) = f^[4] 217 := reachStep step217 reach731

private theorem reach45 : f (f^[4] 45) = f^[4] 45 := reachStep step45 reach35

private theorem reach52 : f (f^[4] 52) = f^[4] 52 := reachStep step52 reach213

private theorem reach75 : f (f^[4] 75) = f^[4] 75 := reachStep step75 reach35

private theorem reach95 : f (f^[4] 95) = f^[4] 95 := reachStep step95 reach519

private theorem reach731443110029422801618022275388725938785770860984505361423267890134695829115143347 : f (f^[5] 731443110029422801618022275388725938785770860984505361423267890134695829115143347) = f^[5] 731443110029422801618022275388725938785770860984505361423267890134695829115143347 := reachStep step731443110029422801618022275388725938785770860984505361423267890134695829115143347 reach23777007831686902876993931823615494772755308246775070138782296344509264076357638013

private theorem reach34 : f (f^[5] 34) = f^[5] 34 := reachStep step34 reach217

private theorem reach68 : f (f^[5] 68) = f^[5] 68 := reachStep step68 reach217

private theorem reach74040669103396394695487755292549904570461110394292861158825769113240674915633199 : f (f^[6] 74040669103396394695487755292549904570461110394292861158825769113240674915633199) = f^[6] 74040669103396394695487755292549904570461110394292861158825769113240674915633199 := reachStep step74040669103396394695487755292549904570461110394292861158825769113240674915633199 reach731443110029422801618022275388725938785770860984505361423267890134695829115143347

private theorem reach2924534247304752688831346312455743671330578587040399531599203592694736777990917 : f (f^[7] 2924534247304752688831346312455743671330578587040399531599203592694736777990917) = f^[7] 2924534247304752688831346312455743671330578587040399531599203592694736777990917 := reachStep step2924534247304752688831346312455743671330578587040399531599203592694736777990917 reach74040669103396394695487755292549904570461110394292861158825769113240674915633199

private theorem reach711493171837827976109043061216566468586779024171586416376904188147366561736593 : f (f^[8] 711493171837827976109043061216566468586779024171586416376904188147366561736593) = f^[8] 711493171837827976109043061216566468586779024171586416376904188147366561736593 := reachStep step711493171837827976109043061216566468586779024171586416376904188147366561736593 reach2924534247304752688831346312455743671330578587040399531599203592694736777990917

private theorem reach11421435287764386723701828136680564508165843340115745158539472555058285496351 : f (f^[9] 11421435287764386723701828136680564508165843340115745158539472555058285496351) = f^[9] 11421435287764386723701828136680564508165843340115745158539472555058285496351 := reachStep step11421435287764386723701828136680564508165843340115745158539472555058285496351 reach711493171837827976109043061216566468586779024171586416376904188147366561736593

private theorem reach191667266473438111387930953386610476446950525467033462280948783625515888691 : f (f^[10] 191667266473438111387930953386610476446950525467033462280948783625515888691) = f^[10] 191667266473438111387930953386610476446950525467033462280948783625515888691 := reachStep step191667266473438111387930953386610476446950525467033462280948783625515888691 reach11421435287764386723701828136680564508165843340115745158539472555058285496351

private theorem reach113733272631579293879541804732934441371441172683358801814591719197237923 : f (f^[11] 113733272631579293879541804732934441371441172683358801814591719197237923) = f^[11] 113733272631579293879541804732934441371441172683358801814591719197237923 := reachStep step113733272631579293879541804732934441371441172683358801814591719197237923 reach191667266473438111387930953386610476446950525467033462280948783625515888691

private theorem reach8931259261036397110040245575465705269315718052691125142746353346599139 : f (f^[12] 8931259261036397110040245575465705269315718052691125142746353346599139) = f^[12] 8931259261036397110040245575465705269315718052691125142746353346599139 := reachStep step8931259261036397110040245575465705269315718052691125142746353346599139 reach113733272631579293879541804732934441371441172683358801814591719197237923

private theorem reach72913926996403386512461844857066099690288952062407859370823822027419 : f (f^[13] 72913926996403386512461844857066099690288952062407859370823822027419) = f^[13] 72913926996403386512461844857066099690288952062407859370823822027419 := reachStep step72913926996403386512461844857066099690288952062407859370823822027419 reach8931259261036397110040245575465705269315718052691125142746353346599139

private theorem reach472563491898983404297031647057173889177985724431406826891477659793 : f (f^[14] 472563491898983404297031647057173889177985724431406826891477659793) = f^[14] 472563491898983404297031647057173889177985724431406826891477659793 := reachStep step472563491898983404297031647057173889177985724431406826891477659793 reach72913926996403386512461844857066099690288952062407859370823822027419

private theorem reach1354716717331481625468949720904189523789975908712150630248539183 : f (f^[15] 1354716717331481625468949720904189523789975908712150630248539183) = f^[15] 1354716717331481625468949720904189523789975908712150630248539183 := reachStep step1354716717331481625468949720904189523789975908712150630248539183 reach472563491898983404297031647057173889177985724431406826891477659793

private theorem reach37424323854616923066904011177711620437126636835243119410815149 : f (f^[16] 37424323854616923066904011177711620437126636835243119410815149) = f^[16] 37424323854616923066904011177711620437126636835243119410815149 := reachStep step37424323854616923066904011177711620437126636835243119410815149 reach1354716717331481625468949720904189523789975908712150630248539183

private theorem reach3744960165369196327618800125004044947843401652559423281056659 : f (f^[17] 3744960165369196327618800125004044947843401652559423281056659) = f^[17] 3744960165369196327618800125004044947843401652559423281056659 := reachStep step3744960165369196327618800125004044947843401652559423281056659 reach37424323854616923066904011177711620437126636835243119410815149

private theorem reach334843639255127641909720323249112845656523850046923292501017 : f (f^[18] 334843639255127641909720323249112845656523850046923292501017) = f^[18] 334843639255127641909720323249112845656523850046923292501017 := reachStep step334843639255127641909720323249112845656523850046923292501017 reach3744960165369196327618800125004044947843401652559423281056659

private theorem reach313592753296148777187482909242015610908714650422309632509153 : f (f^[19] 313592753296148777187482909242015610908714650422309632509153) = f^[19] 313592753296148777187482909242015610908714650422309632509153 := reachStep step313592753296148777187482909242015610908714650422309632509153 reach334843639255127641909720323249112845656523850046923292501017

private theorem reach326326970219924295819711668883248316143264088262156762437 : f (f^[20] 326326970219924295819711668883248316143264088262156762437) = f^[20] 326326970219924295819711668883248316143264088262156762437 := reachStep step326326970219924295819711668883248316143264088262156762437 reach313592753296148777187482909242015610908714650422309632509153

private theorem reach111583361128722527664332839332434732716054373409182193 : f (f^[21] 111583361128722527664332839332434732716054373409182193) = f^[21] 111583361128722527664332839332434732716054373409182193 := reachStep step111583361128722527664332839332434732716054373409182193 reach326326970219924295819711668883248316143264088262156762437

private theorem reach281653591426551445905817471029347687259810673861199 : f (f^[22] 281653591426551445905817471029347687259810673861199) = f^[22] 281653591426551445905817471029347687259810673861199 := reachStep step281653591426551445905817471029347687259810673861199 reach111583361128722527664332839332434732716054373409182193

private theorem reach17146571402913711595566259131588994239744667821409 : f (f^[23] 17146571402913711595566259131588994239744667821409) = f^[23] 17146571402913711595566259131588994239744667821409 := reachStep step17146571402913711595566259131588994239744667821409 reach281653591426551445905817471029347687259810673861199

private theorem reach2491713849533097124626405237012902075659352963953 : f (f^[24] 2491713849533097124626405237012902075659352963953) = f^[24] 2491713849533097124626405237012902075659352963953 := reachStep step2491713849533097124626405237012902075659352963953 reach17146571402913711595566259131588994239744667821409

private theorem reach43007178647754125939534437445118137650230472397 : f (f^[25] 43007178647754125939534437445118137650230472397) = f^[25] 43007178647754125939534437445118137650230472397 := reachStep step43007178647754125939534437445118137650230472397 reach2491713849533097124626405237012902075659352963953

private theorem reach37191543181248296727205656141600686246555808649 : f (f^[26] 37191543181248296727205656141600686246555808649) = f^[26] 37191543181248296727205656141600686246555808649 := reachStep step37191543181248296727205656141600686246555808649 reach43007178647754125939534437445118137650230472397

private theorem reach41592968331707725172597443263882901217173677 : f (f^[27] 41592968331707725172597443263882901217173677) = f^[27] 41592968331707725172597443263882901217173677 := reachStep step41592968331707725172597443263882901217173677 reach37191543181248296727205656141600686246555808649

private theorem reach600786265746023650415772039896672001633247 : f (f^[28] 600786265746023650415772039896672001633247) = f^[28] 600786265746023650415772039896672001633247 := reachStep step600786265746023650415772039896672001633247 reach41592968331707725172597443263882901217173677

private theorem reach337044371013484175916845363162457223872767 : f (f^[29] 337044371013484175916845363162457223872767) = f^[29] 337044371013484175916845363162457223872767 := reachStep step337044371013484175916845363162457223872767 reach600786265746023650415772039896672001633247

private theorem reach111133113040452527750536089487371671618301 : f (f^[30] 111133113040452527750536089487371671618301) = f^[30] 111133113040452527750536089487371671618301 := reachStep step111133113040452527750536089487371671618301 reach337044371013484175916845363162457223872767

private theorem reach715732072579170750776179761251940616069 : f (f^[31] 715732072579170750776179761251940616069) = f^[31] 715732072579170750776179761251940616069 := reachStep step715732072579170750776179761251940616069 reach111133113040452527750536089487371671618301

private theorem reach3633475251422759511700635779268162487 : f (f^[32] 3633475251422759511700635779268162487) = f^[32] 3633475251422759511700635779268162487 := reachStep step3633475251422759511700635779268162487 reach715732072579170750776179761251940616069

private theorem reach323193203355131932947895730581350411 : f (f^[33] 323193203355131932947895730581350411) = f^[33] 323193203355131932947895730581350411 := reachStep step323193203355131932947895730581350411 reach3633475251422759511700635779268162487

private theorem reach798313833059832182629523071925391 : f (f^[34] 798313833059832182629523071925391) = f^[34] 798313833059832182629523071925391 := reachStep step798313833059832182629523071925391 reach323193203355131932947895730581350411

private theorem reach19797186041838357425713338412621 : f (f^[35] 19797186041838357425713338412621) = f^[35] 19797186041838357425713338412621 := reachStep step19797186041838357425713338412621 reach798313833059832182629523071925391

private theorem reach315031478278370974184371572211 : f (f^[36] 315031478278370974184371572211) = f^[36] 315031478278370974184371572211 := reachStep step315031478278370974184371572211 reach19797186041838357425713338412621

private theorem reach115709686789654354888125228569 : f (f^[37] 115709686789654354888125228569) = f^[37] 115709686789654354888125228569 := reachStep step115709686789654354888125228569 reach315031478278370974184371572211

private theorem reach75715199153821333128024674941 : f (f^[38] 75715199153821333128024674941) = f^[38] 75715199153821333128024674941 := reachStep step75715199153821333128024674941 reach115709686789654354888125228569

private theorem reach3134421181786082892053206717 : f (f^[39] 3134421181786082892053206717) = f^[39] 3134421181786082892053206717 := reachStep step3134421181786082892053206717 reach75715199153821333128024674941

private theorem reach31343374626164921848938423 : f (f^[40] 31343374626164921848938423) = f^[40] 31343374626164921848938423 := reachStep step31343374626164921848938423 reach3134421181786082892053206717

private theorem reach431251319245481559237309 : f (f^[41] 431251319245481559237309) = f^[41] 431251319245481559237309 := reachStep step431251319245481559237309 reach31343374626164921848938423

private theorem reach137674933167902648743559 : f (f^[42] 137674933167902648743559) = f^[42] 137674933167902648743559 := reachStep step137674933167902648743559 reach431251319245481559237309

private theorem reach29292141725615916779419 : f (f^[43] 29292141725615916779419) = f^[43] 29292141725615916779419 := reachStep step29292141725615916779419 reach137674933167902648743559

private theorem reach7231669691730466844339 : f (f^[44] 7231669691730466844339) = f^[44] 7231669691730466844339 := reachStep step7231669691730466844339 reach29292141725615916779419

private theorem reach56627509560552923867 : f (f^[45] 56627509560552923867) = f^[45] 56627509560552923867 := reachStep step56627509560552923867 reach7231669691730466844339

private theorem reach31742715741254857303 : f (f^[46] 31742715741254857303) = f^[46] 31742715741254857303 := reachStep step31742715741254857303 reach56627509560552923867

private theorem reach1665622037676698019 : f (f^[47] 1665622037676698019) = f^[47] 1665622037676698019 := reachStep step1665622037676698019 reach31742715741254857303

private theorem reach1278647733810375857 : f (f^[48] 1278647733810375857) = f^[48] 1278647733810375857 := reachStep step1278647733810375857 reach1665622037676698019

private theorem reach371325123869195203 : f (f^[49] 371325123869195203) = f^[49] 371325123869195203 := reachStep step371325123869195203 reach1278647733810375857

private theorem reach319269241788861 : f (f^[50] 319269241788861) = f^[50] 319269241788861 := reachStep step319269241788861 reach371325123869195203

private theorem reach3293176308321 : f (f^[51] 3293176308321) = f^[51] 3293176308321 := reachStep step3293176308321 reach319269241788861

private theorem reach173977184859 : f (f^[52] 173977184859) = f^[52] 173977184859 := reachStep step173977184859 reach3293176308321

private theorem reach31245053039 : f (f^[53] 31245053039) = f^[53] 31245053039 := reachStep step31245053039 reach173977184859

private theorem reach3735159117 : f (f^[54] 3735159117) = f^[54] 3735159117 := reachStep step3735159117 reach31245053039

private theorem reach1129846623 : f (f^[55] 1129846623) = f^[55] 1129846623 := reachStep step1129846623 reach3735159117

private theorem reach328312853 : f (f^[56] 328312853) = f^[56] 328312853 := reachStep step328312853 reach1129846623

private theorem reach10912197 : f (f^[57] 10912197) = f^[57] 10912197 := reachStep step10912197 reach328312853

private theorem reach1329473 : f (f^[58] 1329473) = f^[58] 1329473 := reachStep step1329473 reach10912197

private theorem reach383149 : f (f^[59] 383149) = f^[59] 383149 := reachStep step383149 reach1329473

private theorem reach37101 : f (f^[60] 37101) = f^[60] 37101 := reachStep step37101 reach383149

private theorem reach3737 : f (f^[61] 3737) = f^[61] 3737 := reachStep step3737 reach37101

private theorem reach2331 : f (f^[62] 2331) = f^[62] 2331 := reachStep step2331 reach3737

private theorem reach713 : f (f^[63] 713) = f^[63] 713 := reachStep step713 reach2331

private theorem reach91 : f (f^[64] 91) = f^[64] 91 := reachStep step91 reach713

set_option maxHeartbeats 5000000 in
theorem bounded : OMA.R_oeis_a084318_R1.H1 := by
  intro n hn hn0
  interval_cases n
  · exact ⟨1, reach1⟩
  · exact ⟨0, reach2⟩
  · exact ⟨0, reach3⟩
  · exact ⟨1, reach4⟩
  · exact ⟨0, reach5⟩
  · exact ⟨1, reach6⟩
  · exact ⟨0, reach7⟩
  · exact ⟨1, reach8⟩
  · exact ⟨1, reach9⟩
  · exact ⟨2, reach10⟩
  · exact ⟨0, reach11⟩
  · exact ⟨1, reach12⟩
  · exact ⟨0, reach13⟩
  · exact ⟨2, reach14⟩
  · exact ⟨4, reach15⟩
  · exact ⟨1, reach16⟩
  · exact ⟨0, reach17⟩
  · exact ⟨1, reach18⟩
  · exact ⟨0, reach19⟩
  · exact ⟨2, reach20⟩
  · exact ⟨1, reach21⟩
  · exact ⟨1, reach22⟩
  · exact ⟨0, reach23⟩
  · exact ⟨1, reach24⟩
  · exact ⟨1, reach25⟩
  · exact ⟨4, reach26⟩
  · exact ⟨1, reach27⟩
  · exact ⟨2, reach28⟩
  · exact ⟨0, reach29⟩
  · exact ⟨2, reach30⟩
  · exact ⟨0, reach31⟩
  · exact ⟨1, reach32⟩
  · exact ⟨1, reach33⟩
  · exact ⟨5, reach34⟩
  · exact ⟨3, reach35⟩
  · exact ⟨1, reach36⟩
  · exact ⟨0, reach37⟩
  · exact ⟨2, reach38⟩
  · exact ⟨1, reach39⟩
  · exact ⟨2, reach40⟩
  · exact ⟨0, reach41⟩
  · exact ⟨2, reach42⟩
  · exact ⟨0, reach43⟩
  · exact ⟨1, reach44⟩
  · exact ⟨4, reach45⟩
  · exact ⟨1, reach46⟩
  · exact ⟨0, reach47⟩
  · exact ⟨1, reach48⟩
  · exact ⟨1, reach49⟩
  · exact ⟨2, reach50⟩
  · exact ⟨1, reach51⟩
  · exact ⟨4, reach52⟩
  · exact ⟨0, reach53⟩
  · exact ⟨1, reach54⟩
  · exact ⟨2, reach55⟩
  · exact ⟨2, reach56⟩
  · exact ⟨2, reach57⟩
  · exact ⟨1, reach58⟩
  · exact ⟨0, reach59⟩
  · exact ⟨2, reach60⟩
  · exact ⟨0, reach61⟩
  · exact ⟨3, reach62⟩
  · exact ⟨1, reach63⟩
  · exact ⟨1, reach64⟩
  · exact ⟨3, reach65⟩
  · exact ⟨1, reach66⟩
  · exact ⟨0, reach67⟩
  · exact ⟨5, reach68⟩
  · exact ⟨3, reach69⟩
  · exact ⟨1, reach70⟩
  · exact ⟨0, reach71⟩
  · exact ⟨1, reach72⟩
  · exact ⟨0, reach73⟩
  · exact ⟨2, reach74⟩
  · exact ⟨4, reach75⟩
  · exact ⟨2, reach76⟩
  · exact ⟨2, reach77⟩
  · exact ⟨2, reach78⟩
  · exact ⟨0, reach79⟩
  · exact ⟨2, reach80⟩
  · exact ⟨1, reach81⟩
  · exact ⟨1, reach82⟩
  · exact ⟨0, reach83⟩
  · exact ⟨2, reach84⟩
  · exact ⟨3, reach85⟩
  · exact ⟨2, reach86⟩
  · exact ⟨3, reach87⟩
  · exact ⟨1, reach88⟩
  · exact ⟨0, reach89⟩
  · exact ⟨2, reach90⟩
  · exact ⟨64, reach91⟩
  · exact ⟨1, reach92⟩
  · exact ⟨1, reach93⟩
  · exact ⟨2, reach94⟩
  · exact ⟨4, reach95⟩
  · exact ⟨1, reach96⟩
  · exact ⟨0, reach97⟩
  · exact ⟨2, reach98⟩
  · exact ⟨1, reach99⟩
  · exact ⟨2, reach100⟩

end A084318Orbit

theorem OMA.solution : OMA.R_oeis_a084318_R1.H1 := A084318Orbit.bounded
