import OMAStatements.S_oeis_a351627
import Mathlib

/-!
# A composite quotient in the chain of highly composite multiples (OEIS A351627)

Flammenkamp's highly composite tables suggested the obstruction between HCN records
170873 and 181308. The kernel verifies the numerical comparisons independently.
The proof rules out a chain consisting entirely of prime extensions. It uses
ordered exponent profiles, smaller divisor-count witnesses, and rational loss
bounds to certify the branch anchors. The support-compression argument is
adapted from @drdedge's proof for A133411 (lefttosolve2/open-math-agents#121157).
The canonical prime-prefix check uses the approach of the A114785.R1.H1 proof.
-/

section
noncomputable section
namespace HCNStructure
def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i
def primes (k : ℕ) : List ℕ := (List.range k).map primeAt
/-- Profile evaluation and divisor count from A133411, PR 121157, by @drdedge. -/
def weight (ps es : List ℕ) : ℕ := ((ps.zip es).map fun pe => pe.1 ^ pe.2).prod
def count (es : List ℕ) : ℕ := (es.map (· + 1)).prod
def value (es : List ℕ) : ℕ := weight (primes es.length) es
def Valid (es : List ℕ) : Prop := (∀ e ∈ es, 0 < e) ∧ es.Pairwise (· ≥ ·)
end HCNStructure
end
end

section
noncomputable section
namespace HCNStructure
open Finset
/-- Height of column j in the exponent diagram (the first column is j=1). -/
def col (es : List ℕ) (j : ℕ) : ℕ := (es.filter (fun e => decide (j ≤ e))).length
/-- Product of the first k primes, including the empty product at k=0. -/
def primorialByIndex (k : ℕ) : ℕ := (primes k).prod
theorem col_le_length (es : List ℕ) (j : ℕ) : col es j ≤ es.length :=
  List.length_filter_le _ _
private theorem col_cons (e : ℕ) (es : List ℕ) (j : ℕ) :
    col (e::es) j = col es j + if j ≤ e then 1 else 0 := by
  by_cases h : j ≤ e <;> simp [col, h]
theorem col_antitone (es : List ℕ) : Antitone (col es) := by
  intro a b hab
  induction es with
  | nil => simp [col]
  | cons e es ih =>
    simp only [col_cons]
    split_ifs <;> omega
private theorem col_zero (es : List ℕ) (j : ℕ) (h : ∀ e ∈ es, e < j) : col es j = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have ha := h a (by simp)
    have hh := ih (fun e he => h e (by simp [he]))
    rw [col_cons, hh, if_neg (by omega)]
private theorem rows_le_head (es : List ℕ) (hs : es.Pairwise (· ≥ ·)) :
    ∀ e ∈ es, e ≤ es.headD 0 := by
  cases es with
  | nil => simp
  | cons a es =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 e ht
theorem col_zero_of_head_lt (es : List ℕ) {j : ℕ} (hv : Valid es) (hj : es.headD 0 < j) :
    col es j = 0 := col_zero es j fun e he => (rows_le_head es hv.2 e he).trans_lt hj
private def primesFrom (s k : ℕ) : List ℕ := (List.range' s k).map primeAt
private theorem primesFrom_succ (s k : ℕ) :
    primesFrom s (k+1) = primeAt s :: primesFrom (s+1) k := by
  simp [primesFrom,List.range'_succ]
private theorem prefix_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (e J : ℕ) (he : e ≤ J) :
    (∏ i ∈ range J, if i < e then f i else 1) = ∏ i ∈ range e, f i := by
  calc
    _ = ∏ i ∈ range e, (if i < e then f i else 1) := by
      symm
      apply Finset.prod_subset (Finset.range_mono he)
      intro i _ hi
      exact if_neg (by simpa using hi)
    _ = _ := Finset.prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
private theorem value_from_columns (es : List ℕ) (s J : ℕ) (hs : es.Pairwise (· ≥ ·))
    (hJ : ∀ e ∈ es, e ≤ J) :
    weight (primesFrom s es.length) es = ∏ i ∈ range J, (primesFrom s (col es (i+1))).prod := by
  induction es generalizing s with
  | nil => simp [weight, col, primesFrom]
  | cons e es ih =>
    have lower := (List.pairwise_cons.mp hs).1
    have tail := ih (s+1) (List.pairwise_cons.mp hs).2 (fun x hx => hJ x (by simp [hx]))
    have he := hJ e (by simp)
    have each (i : ℕ) : (primesFrom s (col (e::es) (i+1))).prod =
        (if i < e then primeAt s else 1) * (primesFrom (s+1) (col es (i+1))).prod := by
      rw [col_cons]
      by_cases h : i < e
      · simp [h, show i+1 ≤ e by omega, primesFrom_succ]
      · have hz := col_zero es (i+1) (fun x hx => by have := lower x hx; omega)
        simp [h, show ¬ i+1 ≤ e by omega, hz, primesFrom]
    simp only [List.length_cons, primesFrom_succ, weight, List.zip_cons_cons, List.map_cons,
      List.prod_cons] at ⊢
    change primeAt s ^ e * weight (primesFrom (s+1) es.length) es = _
    simp_rw [each]
    rw [Finset.prod_mul_distrib, prefix_prod (fun _ => primeAt s) e J he, ← tail]
    simp
theorem value_columns (es : List ℕ) (J : ℕ) (hv : Valid es) (hJ : es.headD 0 ≤ J) :
    value es = ∏ i ∈ range J, primorialByIndex (col es (i+1)) := by
  simpa [value, primorialByIndex, primes, primesFrom, List.range_eq_range'] using
    value_from_columns es 0 J hv.2 (fun e he => (rows_le_head es hv.2 e he).trans hJ)
private def freq (es : List ℕ) (j : ℕ) : ℕ := es.count j
private theorem col_diff (es : List ℕ) (j : ℕ) : col es j - col es (j+1) = freq es j := by
  suffices h : col es j = col es (j+1) + freq es j by omega
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e=j
    · subst e; simp [col_cons, freq, List.count_cons, ih, Nat.add_assoc]
    · simp only [col_cons, freq, List.count_cons, beq_iff_eq, h, if_false, Nat.add_zero]
      change _ = _ + freq es j
      split_ifs <;> omega
private theorem count_as_freq (es : List ℕ) (J : ℕ) (hb : ∀ e ∈ es, 0 < e ∧ e ≤ J) :
    count es = ∏ i ∈ range J, (i+2) ^ freq es (i+1) := by
  induction es with
  | nil => simp [count, freq]
  | cons e es ih =>
    obtain ⟨he,heJ⟩ := hb e (by simp)
    have ht := ih (fun n hn => hb n (by simp [hn]))
    have each (i : ℕ) : (i+2) ^ freq (e::es) (i+1) =
        (if i = e-1 then e+1 else 1) * (i+2)^freq es (i+1) := by
      by_cases h : e=i+1
      · subst e; simp [freq, List.count_cons, pow_succ, Nat.mul_comm]
      · have hh : i ≠ e-1 := by omega
        simp [freq, List.count_cons, h, Ne.symm h, hh]
    change (e+1)*count es = _
    simp_rw [each]
    rw [Finset.prod_mul_distrib, ← ht]
    simp [show e-1 < J by omega]
theorem count_runs (es : List ℕ) (J : ℕ) (hv : Valid es) (hJ : es.headD 0 ≤ J) :
    count es = ∏ i ∈ range J, (i+2) ^ (col es (i+1) - col es (i+2)) := by
  simp_rw [show ∀ i : ℕ, col es (i+1) - col es (i+2) = freq es (i+1) from fun i => col_diff es (i+1)]
  exact count_as_freq es J (fun e he => ⟨hv.1 e he,(rows_le_head es hv.2 e he).trans hJ⟩)
private def stepRatio (i : ℕ) : ℚ := ((i:ℚ)+2)/((i:ℚ)+1)
private theorem telescope (n : ℕ) : (∏ i ∈ range n, stepRatio i) = (n:ℚ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [stepRatio, Nat.cast_succ]
    have h : (n:ℚ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
private theorem count_as_ratios (es : List ℕ) (J : ℕ) (hb : ∀ e ∈ es, e ≤ J) :
    (count es : ℚ) = ∏ i ∈ range J, (stepRatio i) ^ col es (i+1) := by
  induction es with
  | nil => simp [count,col]
  | cons e es ih =>
    have he := hb e (by simp)
    have ht := ih (fun n hn => hb n (by simp [hn]))
    have each (i : ℕ) : stepRatio i ^ col (e::es) (i+1) =
        (if i<e then stepRatio i else 1) * stepRatio i ^ col es (i+1) := by
      by_cases h : i < e
      · simp [col_cons, h, show i+1 ≤ e by omega, pow_succ, mul_comm]
      · simp [col_cons, h, show ¬ i+1 ≤ e by omega]
    change (↑((e+1)*count es) : ℚ) = _
    simp_rw [each]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.prod_mul_distrib,
      prefix_prod stepRatio e J he, telescope, ← ht]
theorem count_ratios (es : List ℕ) (J : ℕ) (hv : Valid es) (hJ : es.headD 0 ≤ J) :
    (count es : ℚ) = ∏ i ∈ range J, (((i:ℚ)+2)/((i:ℚ)+1)) ^ col es (i+1) :=
  count_as_ratios es J fun e he => (rows_le_head es hv.2 e he).trans hJ
end HCNStructure
end
end

section
namespace HCNStructure
/-- Given column widths from height one upwards, reconstruct the rows of the partition. -/
def fromColumns : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    let tail := fromColumns ws
    tail.map Nat.succ ++ List.replicate (w-tail.length) 1
private lemma fromColumns_positive : ∀ ws, ∀ e ∈ fromColumns ws, 0 < e := by
  intro ws
  cases ws with
  | nil => simp [fromColumns]
  | cons w ws =>
    intro e he
    simp only [fromColumns, List.mem_append, List.mem_map] at he
    rcases he with ⟨a,_,rfl⟩ | h
    · omega
    · have := List.eq_of_mem_replicate h
      omega
theorem fromColumns_valid (ws : List ℕ) : Valid (fromColumns ws) := by
  refine ⟨fromColumns_positive ws, ?_⟩
  induction ws with
  | nil => simp [fromColumns]
  | cons w ws ih =>
    rw [fromColumns, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map Nat.succ (fun _ _ h => by omega)
    · exact List.pairwise_replicate.mpr (Or.inr (by rfl))
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      have := List.eq_of_mem_replicate hb
      omega
theorem fromColumns_height (ws : List ℕ) :
    ∀ e ∈ fromColumns ws, e ≤ ws.length := by
  induction ws with
  | nil => simp [fromColumns]
  | cons w ws ih =>
    intro e he
    rcases List.mem_append.mp he with hm | hr
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      simpa using Nat.succ_le_succ (ih a ha)
    · have := List.eq_of_mem_replicate hr
      simp only [List.length_cons]; omega
theorem fromColumns_length (ws : List ℕ) (h : ws.Pairwise (· ≥ ·)) :
    (fromColumns ws).length = ws.headD 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : ws.headD 0 ≤ w := by
      cases ws with
      | nil => exact Nat.zero_le _
      | cons a as => exact (List.pairwise_cons.mp h).1 a (by simp)
    have le := (ih (List.pairwise_cons.mp h).2).le.trans hw
    simp [fromColumns, Nat.add_sub_of_le le]
private lemma col_succ_map (es : List ℕ) (j : ℕ) :
    col (es.map Nat.succ) (j+2) = col es (j+1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, col, List.filter_cons] at *
    split_ifs <;> simp_all <;> omega
theorem fromColumns_col (ws : List ℕ) (h : ws.Pairwise (· ≥ ·)) (j : ℕ) :
    col (fromColumns ws) (j+1) = ws[j]?.getD 0 := by
  induction ws generalizing j with
  | nil => simp [fromColumns,col]
  | cons w ws ih =>
    cases j with
    | zero =>
      have ht := fromColumns_length (w::ws) h
      have hf : (fromColumns (w::ws)).filter (fun e => decide (1 ≤ e)) = fromColumns (w::ws) := by
        apply List.filter_eq_self.mpr
        intro e he
        have hp := fromColumns_positive _ e he
        simpa using (show 1 ≤ e by omega)
      simpa [col,hf] using ht
    | succ j =>
      have hh : (List.replicate (w-(fromColumns ws).length) 1).filter
          (fun e => decide (j+2 ≤ e)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have := List.eq_of_mem_replicate he
        simp; omega
      change col (((fromColumns ws).map Nat.succ) ++ _) (j+2) = _
      simp only [col, List.filter_append, hh, List.append_nil]
      exact (col_succ_map _ _).trans (ih (List.pairwise_cons.mp h).2 j)
end HCNStructure
end

section
/-! Exact rational loss comparisons for the prime-column profile search. -/
namespace HCNEnvelope
open Finset
/-- Relative loss with weight exponent a and divisor-count exponent b. -/
def loss (a b : ℕ) (w t w₀ t₀ : ℚ) : ℚ := (w/w₀)^a * (t₀/t)^b
theorem loss_product {ι : Type*} (s : Finset ι) (a b : ℕ)
    (w t w₀ t₀ : ι → ℚ) :
    ∏ i ∈ s, loss a b (w i) (t i) (w₀ i) (t₀ i) =
      loss a b (∏ i ∈ s, w i) (∏ i ∈ s, t i) (∏ i ∈ s, w₀ i) (∏ i ∈ s, t₀ i) := by
  simp only [loss, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_div_distrib]
theorem loss_lt_of_competes (a b : ℕ) (ha : a ≠ 0) {wc tc wt tt w₀ t₀ : ℚ}
    (hwc : 0 ≤ wc) (htt : 0 < tt) (hw₀ : 0 < w₀) (ht₀ : 0 < t₀)
    (hw : wc < wt) (ht : tt ≤ tc) :
    loss a b wc tc w₀ t₀ < loss a b wt tt w₀ t₀ := by
  have hx : wc / w₀ < wt / w₀ := div_lt_div_of_pos_right hw hw₀
  have hy : t₀ / tc ≤ t₀ / tt := div_le_div_of_nonneg_left ht₀.le htt ht
  have hpow := pow_lt_pow_left₀ hx (div_nonneg hwc hw₀.le) ha
  calc
    loss a b wc tc w₀ t₀ ≤ (wc / w₀)^a * (t₀ / tt)^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht₀.le (htt.le.trans ht)) hy b)
        (pow_nonneg (div_nonneg hwc hw₀.le) _)
    _ < loss a b wt tt w₀ t₀ :=
      mul_lt_mul_of_pos_right hpow (pow_pos (div_pos ht₀ htt) _)
theorem budget_of_smaller_loss {ι : Type*} (s : Finset ι) {R : ℚ} (hR : 1 < R)
    (lower upper : ι → ℕ) (candidate target : ι → ℚ)
    (hl : ∀ i ∈ s, R^(lower i) ≤ candidate i)
    (hu0 : ∀ i ∈ s, 0 ≤ target i)
    (hu : ∀ i ∈ s, target i ≤ R^(upper i))
    (hcomp : ∏ i ∈ s, candidate i < ∏ i ∈ s, target i) :
    ∑ i ∈ s, lower i < ∑ i ∈ s, upper i := by
  apply (pow_right_strictMono₀ hR).lt_iff_lt.mp
  calc
    R ^ (∑ i ∈ s, lower i) = ∏ i ∈ s, R^(lower i) := (Finset.prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ i ∈ s, candidate i := Finset.prod_le_prod (fun _ _ => pow_nonneg (le_trans zero_le_one hR.le) _) hl
    _ < ∏ i ∈ s, target i := hcomp
    _ ≤ ∏ i ∈ s, R^(upper i) := Finset.prod_le_prod hu0 hu
    _ = R ^ (∑ i ∈ s, upper i) := Finset.prod_pow_eq_pow_sum ..
/-- An enumerated width in a Ferrers column, its lower loss cost, and the product of the first
`width` primes. The local certificate connects `factor` to that product. -/
structure Choice where
  width : ℕ
  cost : ℕ
  factor : ℕ
  deriving DecidableEq, Repr
structure Layer where
  index : ℕ
  choices : List Choice
/-- Layers are visited from high exponent to low exponent, so widths increase down a path. -/
def passes (targetWeight targetCount : ℕ) : List Layer → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, w, t => decide (targetWeight ≤ w ∨ t < targetCount)
  | l :: ls, prev, budget, w, t =>
    l.choices.all fun c =>
      if prev ≤ c.width ∧ c.cost ≤ budget then
        passes targetWeight targetCount ls c.width (budget - c.cost)
          (w*c.factor) (t*(l.index+1)^(c.width-prev))
      else true
/-- The propositions carried by an arbitrary admissible path are independent of the checker. -/
inductive Path : List Layer → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (prev budget w t : ℕ) : Path [] prev budget w t w t
  | cons {l ls prev budget w t finalWeight finalCount} (c : Choice) (hc : c ∈ l.choices)
      (hw : prev ≤ c.width) (hk : c.cost ≤ budget)
      (rest : Path ls c.width (budget-c.cost) (w*c.factor) (t*(l.index+1)^(c.width-prev)) finalWeight finalCount) :
      Path (l :: ls) prev budget w t finalWeight finalCount
theorem passes_sound {layers : List Layer} {prev budget w t w' t' W T : ℕ}
    (path : Path layers prev budget w t w' t') :
    passes W T layers prev budget w t = true → W ≤ w' ∨ t' < T := by
  induction path with
  | nil => simpa [passes]
  | cons c hc hw hk _ ih =>
    intro h
    have h' := List.all_eq_true.mp h c hc
    exact ih (by simpa [hw,hk] using h')
end HCNEnvelope
end

section
namespace HCNEnvelope
def increment (j : ℕ) : ℚ := ((j : ℚ)+1)/(j:ℚ)
def columnLoss (P : ℕ → ℕ) (a b j opt n : ℕ) : ℚ :=
  loss a b (P n) ((increment j)^n) (P opt) ((increment j)^opt)
lemma increment_pos (j : ℕ) (hj : 0 < j) : 0 < increment j := by unfold increment; positivity
lemma columnLoss_pos (P : ℕ → ℕ) (a b j o n : ℕ) (hj : 0 < j) (hP : ∀ k, 0 < P k) :
    0 < columnLoss P a b j o n := by
  have ho := hP o
  have hn := hP n
  have hz := increment_pos j hj
  unfold columnLoss loss
  positivity
@[simp] lemma columnLoss_self (P : ℕ → ℕ) (a b j o : ℕ) (hj : 0 < j) (hP : 0 < P o) :
    columnLoss P a b j o o = 1 := by
  simp [columnLoss,loss,(increment_pos j hj).ne',hP.ne']
lemma columnLoss_succ (P p : ℕ → ℕ) (a b j o n : ℕ) (hj : 0 < j)
    (hP : ∀ k, 0 < P k) (rec : ∀ k, P (k+1) = P k * p k) :
    columnLoss P a b j o (n+1) = columnLoss P a b j o n * ((p n:ℚ)^a/(increment j)^b) := by
  have hz := (increment_pos j hj).ne'
  have ho : (P o:ℚ) ≠ 0 := by exact_mod_cast (hP o).ne'
  simp only [columnLoss,loss,rec, Nat.cast_mul, pow_succ (increment j) n, div_pow, mul_pow]
  field_simp
  <;> ring
/-- The support exponent requires only one neighbor comparison on either side of the optimum. -/
theorem columnLoss_sides (P p : ℕ → ℕ) (a b j o : ℕ) (hj : 0 < j)
    (hP : ∀ k, 0 < P k) (rec : ∀ k, P (k+1) = P k * p k) (hp : Monotone p)
    (hl : 0 < o → (p (o-1):ℚ)^a ≤ (increment j)^b)
    (hr : (increment j)^b ≤ (p o:ℚ)^a) :
    (∀ k l, k ≤ l → l ≤ o → columnLoss P a b j o l ≤ columnLoss P a b j o k) ∧
    (∀ k l, o ≤ k → k ≤ l → columnLoss P a b j o k ≤ columnLoss P a b j o l) := by
  have hz := pow_pos (increment_pos j hj) b
  have mono : Monotone (fun k => (p k:ℚ)^a) := by
    intro x y hxy
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp hxy) a
  have left (k : ℕ) (hk : k < o) : columnLoss P a b j o (k+1) ≤ columnLoss P a b j o k := by
    rw [columnLoss_succ P p _ _ _ _ _ hj hP rec]
    apply mul_le_of_le_one_right (columnLoss_pos P a b j o k hj hP).le
    apply (div_le_one hz).mpr
    exact (mono (show k ≤ o-1 by omega)).trans (hl (by omega))
  have right (k : ℕ) (hk : o ≤ k) : columnLoss P a b j o k ≤ columnLoss P a b j o (k+1) := by
    rw [columnLoss_succ P p _ _ _ _ _ hj hP rec]
    apply le_mul_of_one_le_right (columnLoss_pos P a b j o k hj hP).le
    apply (one_le_div hz).mpr
    exact hr.trans (mono hk)
  constructor
  · intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ l hkl ih => exact fun hlo => (left l (by omega)).trans (ih (by omega))
  · intro k l hok hkl
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hkl ih => exact ih.trans (right l (hok.trans hkl))
/-- Outside the stored interval, a single exclusion bound applies to every width. -/
theorem outside_interval {f : ℕ → ℚ} {o lo hi k K : ℕ} {excluded : ℚ}
    (hl : ∀ i j, i ≤ j → j ≤ o → f j ≤ f i)
    (hr : ∀ i j, o ≤ i → i ≤ j → f i ≤ f j)
    (hlo : lo ≤ o) (hhi : o ≤ hi) (hK : k ≤ K)
    (low : 0 < lo → excluded ≤ f (lo-1)) (high : hi < K → excluded ≤ f (hi+1))
    (outside : k < lo ∨ hi < k) : excluded ≤ f k := by
  rcases outside with hk | hk
  · exact (low (by omega)).trans (hl k (lo-1) (by omega) (by omega))
  · exact (high (by omega)).trans (hr (hi+1) k (by omega) (by omega))
end HCNEnvelope
end

section
namespace HCNStructure
theorem primorialByIndex_succ (k : ℕ) :
    primorialByIndex (k+1) = primorialByIndex k * primeAt k := by
  simp [primorialByIndex, primes, List.range_succ]
theorem primorialByIndex_pos (k : ℕ) : 0 < primorialByIndex k := by
  induction k with
  | zero => decide
  | succ k ih => rw [primorialByIndex_succ]; exact Nat.mul_pos ih (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
theorem primorialByIndex_dvd {m n : ℕ} (h : m ≤ n) : primorialByIndex m ∣ primorialByIndex n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n hn ih => rw [primorialByIndex_succ]; exact dvd_mul_of_dvd_left ih _
end HCNStructure
namespace HCNEnvelope
/-- Numerator and denominator of the loss after canceling the common prime prefix.
    Both inputs are natural primorial values: first the candidate, then the optimum. -/
def lossPairAt (pn po a b j o n : ℕ) : ℕ × ℕ :=
  if o ≤ n then
    let e := b * (n-o)
    ((pn / po)^a * j^e, (j+1)^e)
  else
    let e := b * (o-n)
    ((j+1)^e, (po / pn)^a * j^e)
def lossBase (D : ℕ) : ℚ := ((D:ℚ)+1)/D
def lowerOK (D w : ℕ) (s : ℕ × ℕ) : Bool := decide (s.2*(D+1)^w ≤ s.1*D^w)
def upperOK (D w : ℕ) (s : ℕ × ℕ) : Bool := decide (s.1*D^w ≤ s.2*(D+1)^w)
theorem lossPairAt_den_pos {P : ℕ → ℕ} (hP : ∀ k, 0 < P k)
    (hdvd : ∀ {x y}, x ≤ y → P x ∣ P y)
    (a b j o n : ℕ) (hj : 0 < j) : 0 < (lossPairAt (P n) (P o) a b j o n).2 := by
  unfold lossPairAt
  split_ifs with h
  · exact pow_pos (by omega) _
  · have hle := Nat.le_of_dvd (hP o) (hdvd (by omega : n ≤ o))
    have hd := Nat.div_pos hle (hP n)
    exact Nat.mul_pos (pow_pos hd _) (pow_pos hj _)
private theorem natQuotientCast {d x : ℕ} (hd : 0 < d) (h : d ∣ x) :
    ((x/d:ℕ):ℚ) = (x:ℚ)/d := by
  rw [eq_div_iff (by exact_mod_cast hd.ne')]
  exact_mod_cast Nat.div_mul_cancel h
theorem columnLoss_eq_pair {P : ℕ → ℕ} (hP : ∀ k, 0 < P k)
    (hdvd : ∀ {x y}, x ≤ y → P x ∣ P y)
    (a b j o n : ℕ) (hj : 0 < j) :
    columnLoss P a b j o n =
    ((lossPairAt (P n) (P o) a b j o n).1 : ℚ) / (lossPairAt (P n) (P o) a b j o n).2 := by
  have hj0 : (j:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hj1 : (j:ℚ)+1 ≠ 0 := by positivity
  have hx : increment j ≠ 0 := (increment_pos j hj).ne'
  have hn0 : (P n:ℚ) ≠ 0 := by exact_mod_cast (hP n).ne'
  have ho0 : (P o:ℚ) ≠ 0 := by exact_mod_cast (hP o).ne'
  unfold columnLoss loss
  by_cases h : o ≤ n
  · have hrat : increment j ^ o / increment j ^ n = 1 / increment j ^ (n-o) := by
      conv_lhs => rhs; rw [show n=o+(n-o) by omega, pow_add]
      field_simp
    simp only [lossPairAt,if_pos h, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [hrat,natQuotientCast (hP o) (hdvd h)]
    simp only [increment, div_pow, one_pow, ← pow_mul]
    rw [Nat.mul_comm (n-o) b]
    field_simp
  · have h' : n ≤ o := by omega
    have hrat : increment j ^ o / increment j ^ n = increment j ^ (o-n) := by
      conv_lhs => lhs; rw [show o=n+(o-n) by omega, pow_add]
      field_simp
    simp only [lossPairAt,if_neg h, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [hrat,natQuotientCast (hP n) (hdvd h')]
    simp only [increment, div_pow, ← pow_mul]
    rw [Nat.mul_comm (o-n) b]
    field_simp
theorem lowerOK_sound {D w : ℕ} {s : ℕ × ℕ} (hD : 0 < D) (hs : 0 < s.2)
    (h : lowerOK D w s = true) : lossBase D ^ w ≤ (s.1:ℚ) / s.2 := by
  have hc := of_decide_eq_true (p:=s.2*(D+1)^w ≤ s.1*D^w) h
  rw [lossBase, div_pow, div_le_div_iff₀ (pow_pos (by exact_mod_cast hD) _) (by exact_mod_cast hs)]
  exact_mod_cast (show (D+1)^w*s.2 ≤ s.1*D^w by simpa [mul_comm] using hc)
theorem upperOK_sound {D w : ℕ} {s : ℕ × ℕ} (hD : 0 < D) (hs : 0 < s.2)
    (h : upperOK D w s = true) : (s.1:ℚ)/s.2 ≤ lossBase D ^ w := by
  have hc := of_decide_eq_true (p:=s.1*D^w ≤ s.2*(D+1)^w) h
  rw [lossBase, div_pow, div_le_div_iff₀ (by exact_mod_cast hs) (pow_pos (by exact_mod_cast hD) _)]
  exact_mod_cast (show s.1*D^w ≤ (D+1)^w*s.2 by simpa [mul_comm] using hc)
def supportLeftOK (q a b j : ℕ) : Bool := decide (q^a*j^b ≤ (j+1)^b)
def supportRightOK (q a b j : ℕ) : Bool := decide ((j+1)^b ≤ q^a*j^b)
theorem supportLeftOK_sound (q a b j : ℕ) (hj : 0 < j) (h : supportLeftOK q a b j = true) :
    (q:ℚ)^a ≤ increment j ^ b := by
  rw [increment,div_pow,le_div_iff₀ (pow_pos (by exact_mod_cast hj) _)]
  exact_mod_cast (of_decide_eq_true (p:=q^a*j^b ≤ (j+1)^b) h)
theorem supportRightOK_sound (q a b j : ℕ) (hj : 0 < j) (h : supportRightOK q a b j = true) :
    increment j ^ b ≤ (q:ℚ)^a := by
  rw [increment,div_pow,div_le_iff₀ (pow_pos (by exact_mod_cast hj) _)]
  exact_mod_cast (of_decide_eq_true (p:=(j+1)^b ≤ q^a*j^b) h)
end HCNEnvelope
end

section
namespace HCNStructure
abbrev tau (n : ℕ) := n.divisors.card
def Record (n : ℕ) : Prop := 0 < n ∧ ∀ k, k < n → 0 < k → tau k < tau n
theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p^e) = e+1 := by
  simp [tau, Nat.divisors_prime_pow hp]
/-- Adding a prime changes precisely its factor in the divisor-count product. -/
theorem tau_mul {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    tau (n*p) * (n.factorization p+1) = tau n * (n.factorization p+2) := by
  let e := n.factorization p
  let t := n / p^e
  have hdecomp : p^e*t=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : p.Coprime t := Nat.coprime_ordCompl hp hn.ne'
  have hD : tau n = (e+1)*tau t := by
    calc
      tau n = tau (p^e*t) := congrArg tau hdecomp.symm
      _ = _ := by rw [show tau (p^e*t) = tau (p^e)*tau t from (hcop.pow_left e).card_divisors_mul,
        tau_prime_pow hp]
  have hdc : p^(e+1)*t=n*p := by rw [← hdecomp,pow_succ]; ring
  change tau (n*p) * (e+1) = tau n * (e+2)
  rw [← hdc, show tau (p^(e+1)*t) = tau (p^(e+1))*tau t from (hcop.pow_left _).card_divisors_mul,
    tau_prime_pow hp, hD]
  ring
theorem exponents_antitone {n p q : ℕ} (hn : Record n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : n.factorization q ≤ n.factorization p := by
  by_contra! bad
  have hqdiv : q ∣ n := (hq.dvd_iff_one_le_factorization hn.1.ne').mpr (by omega)
  obtain ⟨r,hr⟩ := hqdiv
  have hrpos : 0 < r := by
    by_contra! hz
    have : r=0 := by omega
    have hpos:=hn.1
    simp [hr,this] at hpos
  have hnr : n = r*q := by simpa [mul_comm] using hr
  have efq : n.factorization q = r.factorization q+1 := by
    rw [hnr,Nat.factorization_mul hrpos.ne' hq.ne_zero,Finsupp.add_apply,hq.factorization]; simp
  have efp : n.factorization p = r.factorization p := by
    rw [hnr,Nat.factorization_mul hrpos.ne' hq.ne_zero,Finsupp.add_apply,hq.factorization]; simp [hpq.ne,hpq.ne']
  rw [efq,efp] at bad
  have comp : (r.factorization q+2)*(r.factorization p+1) ≤
      (r.factorization p+2)*(r.factorization q+1) := by nlinarith
  have hsmall := hn.2 (r*p) (by rw [hnr]; exact Nat.mul_lt_mul_of_pos_left hpq hrpos)
    (Nat.mul_pos hrpos hp.pos)
  rw [hnr] at hsmall
  have hlt := Nat.mul_lt_mul_of_pos_right hsmall (show 0<(r.factorization p+1)*(r.factorization q+1) by positivity)
  have e1:=tau_mul hrpos hp
  have e2:=tau_mul hrpos hq
  have hle : tau (r*q)*((r.factorization p+1)*(r.factorization q+1)) ≤
      tau (r*p)*((r.factorization p+1)*(r.factorization q+1)) := by
    calc
      _ = (tau (r*q)*(r.factorization q+1))*(r.factorization p+1) := by ring
      _ = tau r*((r.factorization q+2)*(r.factorization p+1)) := by rw [e2]; ring
      _ ≤ tau r*((r.factorization p+2)*(r.factorization q+1)) := Nat.mul_le_mul_left _ comp
      _ = _ := by rw [← Nat.mul_assoc, ← e1]; ring
  exact (not_le_of_gt hlt) hle
end HCNStructure
end

section
namespace HCNStructure
/-- An out-of-range column is empty. -/
def widthAt (ws : List ℕ) (j : ℕ) : ℕ := ws[j]?.getD 0
def columnMass (P : ℕ → ℕ) (ws : List ℕ) : ℕ :=
  ∏ j ∈ Finset.range ws.length, P (widthAt ws j)
def columnTau (ws : List ℕ) : ℕ :=
  ∏ j ∈ Finset.range ws.length, (j+2) ^ (widthAt ws j-widthAt ws (j+1))
def allowedWidth (limit : ℕ) (ws : List ℕ) : Bool :=
  decide (ws.Pairwise (· ≥ ·)) && ws.all fun v => decide (v ≤ limit)
def negativeOK (P : ℕ → ℕ) (limit : ℕ) (child witness : List ℕ) : Bool :=
  allowedWidth limit child && allowedWidth limit witness &&
    decide (columnMass P witness < columnMass P child) &&
    decide (columnTau child ≤ columnTau witness)
/-- Signed changes describe a possible dominator, which the check above verifies
without assuming anything about how the changes were found. -/
def changeWidths (ws : List ℕ) (ds : List (ℕ × ℤ)) : List ℕ :=
  ds.foldl (fun acc d => acc.modify d.1 fun w => (↑w + d.2).toNat) ws
/-- A base-1024 packed list of column changes; all generated templates have
at most 13 changes. Resource bounds on this decoder affect completeness only. -/
def changePacked (ws : List ℕ) (code : ℕ) : List ℕ :=
  (List.range 13).foldl (fun s _ =>
    if s.2 = 0 then s else
      let d := s.2 % 1024 - 1
      (s.1.modify (d/32) (fun w => ((w:ℤ) + (d%32:ℕ) - 16).toNat), s.2/1024))
    (ws,code) |>.1
end HCNStructure
end

section
namespace HCNStructure
noncomputable section
theorem weight_pos (ps es : List ℕ) (h : ∀ p ∈ ps, 0 < p) : 0 < weight ps es := by
  induction ps generalizing es with
  | nil => simp [weight]
  | cons p ps ih =>
    cases es with
    | nil => simp [weight]
    | cons e es =>
      exact Nat.mul_pos (pow_pos (h p List.mem_cons_self) e)
        (ih es fun q hq => h q (List.mem_cons_of_mem p hq))
private theorem coprime_weight {p : ℕ} (hp : p.Prime) (ps es : List ℕ)
    (h : ∀ q ∈ ps, q.Prime ∧ p ≠ q) : p.Coprime (weight ps es) := by
  induction ps generalizing es with
  | nil => simp [weight]
  | cons q qs ih =>
    cases es with
    | nil => simp [weight]
    | cons e es =>
      obtain ⟨hq,hn⟩ := h q List.mem_cons_self
      exact Nat.coprime_mul_iff_right.2 ⟨((Nat.coprime_primes hp hq).2 hn).pow_right _,
        ih es fun r hr => h r (List.mem_cons_of_mem q hr)⟩
theorem tau_weight (ps es : List ℕ) (hd : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    (hl : ps.length=es.length) : tau (weight ps es) = count es := by
  induction ps generalizing es with
  | nil => cases es <;> simp_all [weight,count,tau]
  | cons p ps ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      have hpt := hp p List.mem_cons_self
      obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
      have hrest : ∀ q ∈ ps, q.Prime := fun q hq => hp _ (List.mem_cons_of_mem _ hq)
      have hc := coprime_weight hpt ps es (fun q hq => ⟨hrest _ hq,fun he => hnot (he ▸ hq)⟩)
      change tau (p^e * weight ps es) = (e+1)*count es
      rw [show tau (p^e * weight ps es) = tau (p^e)*tau (weight ps es) from
        (hc.pow_left e).card_divisors_mul,tau_prime_pow hpt,ih es hnd hrest (by simpa using hl)]
private theorem all_prime (s : List ℕ) : ∀ p ∈ s.map primeAt, p.Prime := by
  intro p hp; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp;exact Nat.prime_nth_prime _
theorem value_pos (es : List ℕ) : 0 < value es :=
  weight_pos _ _ (fun p hp => (all_prime _ _ hp).pos)
theorem tau_value (es : List ℕ) : tau (value es) = count es := by
  exact tau_weight _ _ (List.nodup_range.map (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective)
    (all_prime _ ) (by simp [primes])
/-- Natural-indexed exponent with zero outside the support. -/
def exponent (es : List ℕ) (i : ℕ) : ℕ := (es[i]?).getD 0
def valueFrom (a : ℕ) (es : List ℕ) : ℕ :=
  weight ((List.range' a es.length).map primeAt) es
theorem valueFrom_zero (es : List ℕ) : valueFrom 0 es = value es := by
  simp [valueFrom,value,primes,List.range_eq_range']
theorem valueFrom_cons (a e : ℕ) (es : List ℕ) :
    valueFrom a (e::es) = primeAt a ^ e * valueFrom (a+1) es := by
  simp [valueFrom,weight,List.range'_succ]
private theorem vpos (a : ℕ) (es : List ℕ) : 0 < valueFrom a es :=
  weight_pos _ _ (fun p hp => (all_prime _ _ hp).pos)
private theorem factor_below {a i : ℕ} (h : i<a) (es : List ℕ) :
    (valueFrom a es).factorization (primeAt i) = 0 := by
  have pi : (primeAt i).Prime := Nat.prime_nth_prime _
  have cop : (primeAt i).Coprime (valueFrom a es) := by
    apply coprime_weight pi
    intro q hq
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hq
    obtain ⟨off,_,hoff⟩:=List.mem_range'.mp hj
    have hle : a ≤ j := by omega
    exact ⟨Nat.prime_nth_prime _, ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (h.trans_le hle)).ne⟩
  exact Nat.factorization_eq_zero_of_not_dvd (pi.coprime_iff_not_dvd.mp cop)
theorem factor_valueFrom (a i : ℕ) (es : List ℕ) :
    (valueFrom a es).factorization (primeAt (a+i))=exponent es i := by
  induction es generalizing a i with
  | nil => simp [valueFrom,weight,exponent]
  | cons e es ih =>
    have hp : (primeAt a).Prime := Nat.prime_nth_prime _
    rw [valueFrom_cons,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (vpos _ _).ne',
      Finsupp.add_apply,hp.factorization_pow]
    cases i with
    | zero => simp [exponent,factor_below (Nat.lt_succ_self a) es]
    | succ i =>
      have hn : primeAt a ≠ primeAt (a+(i+1)) :=
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show a<a+(i+1) by omega)).ne
      rw [show a+(i+1)=(a+1)+i by omega] at hn ⊢
      simp [exponent,Finsupp.single_apply,hn,Ne.symm hn,ih]
theorem factor_value (es : List ℕ) (i : ℕ) :
    (value es).factorization (primeAt i)=exponent es i := by
  simpa [valueFrom_zero] using factor_valueFrom 0 i es
def raise : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | 0, e::es => (e+1)::es
  | _+1, [] => []
  | i+1, e::es => e::raise i es
theorem valueFrom_raise (a i : ℕ) (es : List ℕ) (h : i ≤ es.length) :
    valueFrom a (raise i es) = valueFrom a es * primeAt (a+i) := by
  induction es generalizing i a with
  | nil =>
    have : i=0 := by simpa using h
    subst i; simp [raise,valueFrom_cons,valueFrom,weight]
  | cons e es ih =>
    cases i with
    | zero => simp [raise,valueFrom_cons,pow_succ]; ring
    | succ i =>
      simp only [raise,valueFrom_cons]
      rw [ih (a+1) i (by simpa using h),show a+(i+1)=(a+1)+i by omega]
      ring
theorem value_raise (es : List ℕ) {i : ℕ} (hi : i ≤ es.length) :
    value (raise i es) = value es * primeAt i := by
  simpa [valueFrom_zero] using valueFrom_raise 0 i es hi
theorem child_not_record {es child witness : List ℕ}
    (heq : value child = value es) (hlt : value witness < value es)
    (hcount : count child ≤ count witness) : ¬ Record (value es) := by
  intro h
  have hh:=h.2 _ hlt (value_pos witness)
  rw [tau_value,←heq,tau_value] at hh
  omega
end
end HCNStructure
end

section
namespace HCNEnvelope
open HCNStructure
/-- All primes strictly below the bound, in increasing order. -/
def primesBelow (N : ℕ) : List ℕ := (List.range N).filter (fun p => decide p.Prime)
/-- Connect the executable prime prefix to the registered `nth`-prime definition.
    This is the count/index argument also used in the A114785 R1.H1 prime checker. -/
theorem primesBelow_eq (N : ℕ) : primesBelow N = primes (Nat.count Nat.Prime N) := by
  induction N with
  | zero => simp [primesBelow,primes]
  | succ N ih =>
    by_cases h : N.Prime
    · have hh : primeAt (Nat.count Nat.Prime N) = N := Nat.nth_count h
      simpa [primesBelow, primes, List.range_succ, Nat.count_succ, h, hh,primeAt, Nat.nth_count] using
        congrArg (fun xs : List ℕ => xs ++ [N]) ih
    · simpa [primesBelow, primes, List.range_succ, Nat.count_succ, h] using ih
/-- The natural-number tables used by all records. Entry 0 of the primorial table is 1. -/
structure PrimeTable where
  ps : Array ℕ
  products : Array ℕ
def PrimeTable.prime (t : PrimeTable) (i : ℕ) : ℕ := t.ps[i]?.getD 0
def PrimeTable.primorial (t : PrimeTable) (i : ℕ) : ℕ := t.products[i]?.getD 0
def PrimeTable.valid (t : PrimeTable) (N : ℕ) : Bool :=
  (t.ps.toList == primesBelow N) && (t.products.toList == t.ps.toList.scanl (·*·) 1)
/-- The prefix products can be computed once from the literal prime table. -/
def PrimeTable.ofList (ps : List ℕ) : PrimeTable :=
  ⟨ps.toArray, (ps.scanl (·*·) 1).toArray⟩
private theorem PrimeTable.spec {t : PrimeTable} {N : ℕ} (h : t.valid N = true) :
    t.ps.toList = primes t.ps.size ∧ t.products.toList = t.ps.toList.scanl (·*·) 1 := by
  obtain ⟨hp,hp'⟩ := Bool.and_eq_true_iff.mp h
  have e : t.ps.toList = primes (Nat.count Nat.Prime N) := (eq_of_beq hp).trans (primesBelow_eq _)
  have hl : t.ps.size = Nat.count Nat.Prime N := by simpa [primes] using congrArg List.length e
  exact ⟨hl ▸ e,eq_of_beq hp'⟩
theorem PrimeTable.prime_eq {t : PrimeTable} {N i : ℕ} (h : t.valid N = true)
    (hi : i < t.ps.size) : t.prime i = primeAt i := by
  obtain ⟨hp,_⟩ := t.spec h
  rw [PrimeTable.prime, ← Array.getElem?_toList]
  rw [hp]
  simp [primes, hi]
theorem PrimeTable.primorial_eq {t : PrimeTable} {N i : ℕ} (h : t.valid N = true)
    (hi : i ≤ t.ps.size) : t.primorial i = primorialByIndex i := by
  obtain ⟨hp,hpp⟩ := t.spec h
  rw [PrimeTable.primorial, ← Array.getElem?_toList]
  rw [hpp, List.getElem?_scanl, if_pos (by simpa using hi)]
  simp only [Option.getD_some]
  rw [← List.prod_eq_foldl, hp]
  simp [primorialByIndex, primes, ← List.map_take, Nat.min_eq_left hi]
/-- Pointwise kernel checks that use only the supplied finite arrays and natural powers. -/
def PrimeTable.pair (t : PrimeTable) (a b j o n : ℕ) : ℕ × ℕ :=
  lossPairAt (t.primorial n) (t.primorial o) a b j o n
theorem PrimeTable.loss_eq {t : PrimeTable} {N : ℕ} (h : t.valid N = true) (a b j o n : ℕ)
    (hj : 0 < j) (ho : o ≤ t.ps.size) (hn : n ≤ t.ps.size) :
    columnLoss primorialByIndex a b j o n =
      ((t.pair a b j o n).1:ℚ) / (t.pair a b j o n).2 := by
  simpa only [PrimeTable.pair,t.primorial_eq h ho,t.primorial_eq h hn] using
    columnLoss_eq_pair primorialByIndex_pos (fun h => primorialByIndex_dvd h) a b j o n hj
theorem PrimeTable.den_pos {t : PrimeTable} {N : ℕ} (h : t.valid N = true) (a b j o n : ℕ)
    (hj : 0 < j) (ho : o ≤ t.ps.size) (hn : n ≤ t.ps.size) : 0 < (t.pair a b j o n).2 := by
  simpa only [PrimeTable.pair,t.primorial_eq h ho,t.primorial_eq h hn] using
    lossPairAt_den_pos primorialByIndex_pos (fun h => primorialByIndex_dvd h) a b j o n hj
theorem PrimeTable.lower {t : PrimeTable} {N D w a b j o n : ℕ} (h : t.valid N = true)
    (hD : 0 < D) (hj : 0 < j) (ho : o ≤ t.ps.size) (hn : n ≤ t.ps.size)
    (hc : lowerOK D w (t.pair a b j o n) = true) :
    lossBase D ^ w ≤ columnLoss primorialByIndex a b j o n := by
  rw [t.loss_eq h a b j o n hj ho hn]
  exact lowerOK_sound hD (t.den_pos h a b j o n hj ho hn) hc
theorem PrimeTable.upper {t : PrimeTable} {N D w a b j o n : ℕ} (h : t.valid N = true)
    (hD : 0 < D) (hj : 0 < j) (ho : o ≤ t.ps.size) (hn : n ≤ t.ps.size)
    (hc : upperOK D w (t.pair a b j o n) = true) :
    columnLoss primorialByIndex a b j o n ≤ lossBase D ^ w := by
  rw [t.loss_eq h a b j o n hj ho hn]
  exact upperOK_sound hD (t.den_pos h a b j o n hj ho hn) hc
end HCNEnvelope
end

section
namespace HCNStructure
open HCNEnvelope
private lemma firstHeight (ws : List ℕ) : (fromColumns ws).headD 0 ≤ ws.length := by
  generalize h : fromColumns ws = es
  cases es with
  | nil => simp
  | cons e es =>
    apply fromColumns_height ws e
    rw [h]; simp
theorem value_fromColumns (ws : List ℕ) (hm : ws.Pairwise (· ≥ ·)) :
    value (fromColumns ws) = columnMass primorialByIndex ws := by
  rw [value_columns _ ws.length (fromColumns_valid _) (firstHeight _)]
  simp only [columnMass,widthAt,fromColumns_col ws hm]
theorem count_fromColumns (ws : List ℕ) (hm : ws.Pairwise (· ≥ ·)) :
    count (fromColumns ws) = columnTau ws := by
  rw [count_runs _ ws.length (fromColumns_valid _) (firstHeight _)]
  apply Finset.prod_congr rfl
  intro j _
  rw [fromColumns_col ws hm j, fromColumns_col ws hm (j+1)]
  rfl
theorem columnMass_table {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    {ws : List ℕ} (hb : ∀ w ∈ ws, w ≤ t.ps.size) :
    columnMass t.primorial ws = columnMass primorialByIndex ws := by
  apply Finset.prod_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  apply t.primorial_eq ht
  rw [widthAt,List.getElem?_eq_getElem h]; exact hb _ (List.getElem_mem ..)
private lemma allowed_iff (ws : List ℕ) (B : ℕ) :
    allowedWidth B ws = true ↔ ws.Pairwise (· ≥ ·) ∧ ∀ w ∈ ws, w ≤ B := by
  simp [allowedWidth]
/-- The competitor need not be a record. A single smaller integer with enough
divisors excludes the candidate. Every numerical comparison is rechecked. -/
theorem negative_sound {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    {child witness : List ℕ} (h : negativeOK t.primorial t.ps.size child witness = true) :
    ¬ Record (value (fromColumns child)) := by
  simp only [negativeOK, Bool.and_eq_true_iff,decide_eq_true_eq,allowed_iff] at h
  obtain ⟨⟨⟨⟨hc,bc⟩,⟨hw,bw⟩⟩,hl⟩,hd⟩:=h
  rw [columnMass_table ht bw, columnMass_table ht bc,
      ←value_fromColumns witness hw, ←value_fromColumns child hc] at hl
  rw [←count_fromColumns child hc, ←count_fromColumns witness hw] at hd
  exact child_not_record rfl hl hd
theorem mass_add_cell (ws : List ℕ) {l : ℕ} (hl : l < ws.length) :
    columnMass primorialByIndex (ws.modify l Nat.succ) =
      columnMass primorialByIndex ws * primeAt (widthAt ws l) := by
  unfold columnMass
  simp only [List.length_modify]
  calc
    _ = ∏ j ∈ Finset.range ws.length, (primorialByIndex (widthAt ws j) *
        (if l = j then primeAt (widthAt ws l) else 1)) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases eq : l = j
      · subst j
        simp [widthAt,List.getElem?_modify,hl, primorialByIndex_succ]
      · simp [widthAt, List.getElem?_modify, ne_comm, eq]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [hl]
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope Finset
def primeRun (p : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∏ i ∈ range (b-a), p (a+i)
private theorem extend_product (p P : ℕ → ℕ) (hP : ∀ n, P (n+1) = P n * p n)
    (a b : ℕ) : P a * primeRun p a b = P (max a b) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h,primeRun]
    induction b,h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Nat.succ_sub hk, Finset.prod_range_succ, ←Nat.mul_assoc, ih,
          Nat.add_sub_of_le hk, hP]
  · simp [primeRun, Nat.sub_eq_zero_of_le (by omega : b ≤ a), max_eq_left (by omega : b ≤ a)]
def columnIncrease (p : ℕ → ℕ) (xs ys : List ℕ) : ℕ :=
  ∏ j ∈ range xs.length, primeRun p (widthAt xs j) (widthAt ys j)
private theorem cross_mass (xs ys : List ℕ) (he : xs.length=ys.length) :
    columnMass primorialByIndex xs * columnIncrease primeAt xs ys =
      columnMass primorialByIndex ys * columnIncrease primeAt ys xs := by
  unfold columnMass columnIncrease
  simp only [←he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [extend_product primeAt primorialByIndex primorialByIndex_succ,
      extend_product primeAt primorialByIndex primorialByIndex_succ, max_comm]
private theorem run_from_table {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    (a b : ℕ) (hb : b ≤ t.ps.size) : primeRun t.prime a b = primeRun primeAt a b := by
  apply Finset.prod_congr rfl
  intro k hk
  have h := mem_range.mp hk
  exact t.prime_eq ht (by omega)
private theorem increase_from_table {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    (xs ys : List ℕ) (hb : ∀ y ∈ ys, y ≤ t.ps.size) :
    columnIncrease t.prime xs ys = columnIncrease primeAt xs ys := by
  apply Finset.prod_congr rfl
  intro j _
  apply run_from_table ht
  by_cases h : j < ys.length
  · simpa [widthAt,h] using hb _ (List.getElem_mem h)
  · simp [widthAt,List.getElem?_eq_none (by omega : ys.length ≤ j)]
/-- Cancel common prime factors before the kernel compares the two candidate sizes. -/
def smallNegative (t : PrimeTable) (child witness : List ℕ) : Bool :=
  allowedWidth t.ps.size child && allowedWidth t.ps.size witness &&
  decide (child.length = witness.length) &&
  decide (columnIncrease t.prime child witness < columnIncrease t.prime witness child) &&
  decide (columnTau child ≤ columnTau witness)
theorem smallNegative_sound {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    {child witness : List ℕ} (h : smallNegative t child witness = true) :
    negativeOK t.primorial t.ps.size child witness = true := by
  simp only [smallNegative,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ac,aw⟩,len⟩,cmp⟩,tc⟩:=h
  have bc : ∀ w ∈ child, w ≤ t.ps.size := by simpa [allowedWidth] using (Bool.and_eq_true_iff.mp ac).2
  have bw : ∀ w ∈ witness, w ≤ t.ps.size := by simpa [allowedWidth] using (Bool.and_eq_true_iff.mp aw).2
  rw [increase_from_table ht _ _ bw, increase_from_table ht _ _ bc] at cmp
  have full := cross_mass child witness len
  have pos : 0 < columnMass primorialByIndex child :=
    Finset.prod_pos (fun i _ => primorialByIndex_pos _)
  have mass : columnMass primorialByIndex witness < columnMass primorialByIndex child := by
    by_contra! hle
    have contra := calc
      columnMass primorialByIndex child * columnIncrease primeAt child witness <
        columnMass primorialByIndex child * columnIncrease primeAt witness child :=
          Nat.mul_lt_mul_of_pos_left cmp pos
      _ ≤ columnMass primorialByIndex witness * columnIncrease primeAt witness child :=
          Nat.mul_le_mul_right _ hle
    omega
  simpa [negativeOK,ac,aw,tc,columnMass_table ht bc,columnMass_table ht bw] using mass
end HCNStructure
end

section
namespace HCNEnvelope
/-- For a bounded interval, primality can be checked using just the primes below the square-root cutoff. -/
def shortPrime (cut n : ℕ) : Bool :=
  decide (2 ≤ n) && (primesBelow cut).all (fun p => decide (p=n ∨ ¬ p ∣ n))
theorem shortPrime_iff {cut n : ℕ} (hn : n < cut^2) : shortPrime cut n = true ↔ n.Prime := by
  simp only [shortPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hn2, htests⟩
    by_contra hnprime
    have hq := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnprime
    have hl : n.minFac < cut := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have hm : n.minFac ∈ primesBelow cut := by simp [primesBelow,hl,hq]
    rcases htests n.minFac hm with he | hnd
    · exact hnprime (he ▸ hq)
    · exact hnd (Nat.minFac_dvd _)
  · intro h; refine ⟨h.two_le,?_⟩
    intro p hp
    have hp' : p.Prime := by simpa [primesBelow] using (List.mem_filter.mp hp).2
    exact or_iff_not_imp_right.mpr (fun hd => (Nat.prime_dvd_prime_iff_eq hp' h).1 (by simpa using hd))
theorem fastBelow_eq (cut n : ℕ) (hn : n ≤ cut^2) :
    (List.range n).filter (shortPrime cut) = primesBelow n := by
  unfold primesBelow
  apply List.filter_congr
  intro i hi
  have hlt := List.mem_range.mp hi
  exact Bool.eq_iff_iff.mpr (by simpa using shortPrime_iff (cut:=cut) (n:=i) (by omega))
end HCNEnvelope
end

section
namespace HCNEnvelope
/- The first 1275 primes. Their agreement with the full list below 10428 is kernel checked. -/
set_option maxRecDepth 65536 in
def certifiedPrimeList : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
  97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
  227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,
  367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,
  509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,
  661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,
  829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,
  1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,
  1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,
  1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,
  1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,
  1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,
  1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,
  2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,
  2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,
  2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,
  2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,
  2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,
  3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,
  3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,
  3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,
  3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,
  3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,
  4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,
  4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,
  4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,
  4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,
  4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,
  5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,
  5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,
  5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,
  5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,
  5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,
  6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,
  6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,
  6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,
  6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,
  6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,
  7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,
  7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,
  7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,
  7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,
  8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,
  8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,
  8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,
  8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,
  8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,
  9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,
  9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,
  9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,
  9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,
  9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,
  10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,
  10391,10399,10427]
set_option maxRecDepth 65536 in
def certifiedTable : PrimeTable := PrimeTable.ofList certifiedPrimeList
set_option maxRecDepth 65536 in
theorem certifiedTable_valid : certifiedTable.valid 10428 = true := by
  have fast : (certifiedPrimeList == (List.range 10428).filter (shortPrime 103)) = true := by decide +kernel
  have h : (certifiedPrimeList == primesBelow 10428) = true := by
    rwa [← fastBelow_eq 103 10428 (by decide)]
  simpa [certifiedTable, PrimeTable.ofList, PrimeTable.valid] using h
set_option maxRecDepth 65536 in
theorem certifiedTable_size : certifiedTable.ps.size = 1275 := by decide +kernel
end HCNEnvelope
end

section
namespace HCNStructure
open HCNEnvelope
def boundary (ws : List ℕ) (l : ℕ) : Bool :=
  decide (l = 0 ∨ widthAt ws l < widthAt ws (l-1))
/-- A larger prime child can be ignored only at a row with a certified
upper bound from a smaller divisible record. -/
def permitted (next : Option ℕ) (anchor : Bool) (i : ℕ) : Bool :=
  match next with
  | none => false
  | some k => decide (i = k ∨ anchor = true ∧ k < i)
def testExtension (t : PrimeTable) (patterns : Array ℕ) (ws codes : List ℕ)
    (next : Option ℕ) (anchor : Bool) (l : ℕ) : Bool :=
  if boundary ws l then
    let child := ws.modify l Nat.succ
    let i := widthAt ws l
    let code := widthAt codes l
    permitted next anchor i || (decide (0 < code) &&
      smallNegative t child (changePacked child (patterns[code-1]?.getD 0)))
  else true
def rowOK (t : PrimeTable) (patterns : Array ℕ) (ws codes : List ℕ)
    (next : Option ℕ) (anchor : Bool) : Bool :=
  (List.range ws.length).all (testExtension t patterns ws codes next anchor)
theorem permitted_of_record {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    {patterns : Array ℕ} {ws codes : List ℕ} {next : Option ℕ} {anchor : Bool}
    (hrow : rowOK t patterns ws codes next anchor = true) (hs : ws.Pairwise (· ≥ ·))
    {l : ℕ} (hl : l < ws.length) (hb : boundary ws l = true)
    (hc : Record (value (fromColumns ws) * primeAt (widthAt ws l))) :
    permitted next anchor (widthAt ws l) = true := by
  have e := List.all_eq_true.mp hrow l (List.mem_range.mpr hl)
  simp only [testExtension,hb,if_true,Bool.or_eq_true,Bool.and_eq_true] at e
  rcases e with he | ⟨_,hn⟩
  · exact he
  · have hn := smallNegative_sound ht hn
    have hneg := negative_sound ht hn
    have hsort : (ws.modify l Nat.succ).Pairwise (· ≥ ·) := by
      simp only [negativeOK,allowedWidth,Bool.and_eq_true, decide_eq_true_eq] at hn
      exact hn.1.1.1.1
    rw [value_fromColumns _ hsort, mass_add_cell _ hl, ←value_fromColumns _ hs] at hneg
    exact (hneg hc).elim
/-- Fixed-length little-endian natural digits. Only the values computed by the
checker are used mathematically. No assumption on how the encoding was made. -/
def unpack (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => (n%base) :: unpack base k (n/base)
end HCNStructure
end

section
namespace HCNStructure
theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i
theorem primeAt_strict : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
private theorem gap_exists (n : ℕ) : ∃ i, n.factorization (primeAt i) = 0 := by
  refine ⟨n,?_⟩
  by_cases hn : n=0
  · simp [hn]
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have hh : n+2 ≤ primeAt n := Nat.add_two_le_nth_prime n
    omega
noncomputable def cut (n : ℕ) := Nat.find (gap_exists n)
theorem exponent_pos_iff {n : ℕ} (hn : Record n) (i : ℕ) :
    0 < n.factorization (primeAt i) ↔ i < cut n := by
  constructor
  · intro hi
    by_contra! hle
    have hz : n.factorization (primeAt (cut n))=0 := Nat.find_spec (gap_exists n)
    rcases eq_or_lt_of_le hle with e|e
    · simpa [← e,hz] using hi
    · have := exponents_antitone hn (primeAt_prime _) (primeAt_prime _) (primeAt_strict e)
      omega
  · intro hi
    exact Nat.pos_of_ne_zero (Nat.find_min (gap_exists n) hi)
theorem primes_pairwise (k : ℕ) : (primes k).Pairwise (· < ·) := by
  rw [primes,List.pairwise_map]
  exact (List.pairwise_lt_range (n:=k)).imp (fun h => primeAt_strict h)
/-- The ordered support of a divisor record is the consecutive prime prefix. -/
theorem support_iff {n : ℕ} (hn : Record n) (p : ℕ) :
    p ∈ primes (cut n) ↔ p ∈ n.primeFactors := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hpos := (exponent_pos_iff hn i).2 (List.mem_range.mp hi)
    exact Nat.mem_primeFactors.mpr ⟨primeAt_prime i,
      ((primeAt_prime i).dvd_iff_one_le_factorization hn.1.ne').mpr hpos,hn.1.ne'⟩
  · intro hp
    obtain ⟨hp',hd,_⟩:=Nat.mem_primeFactors.mp hp
    let i := Nat.count Nat.Prime p
    have ei : primeAt i = p := Nat.nth_count hp'
    have hpos : 0 < n.factorization (primeAt i) := by rw [ei]; exact hp'.factorization_pos_of_dvd hn.1.ne' hd
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr ((exponent_pos_iff hn _).mp hpos),ei⟩
private theorem weight_mapped (cs : List ℕ) (f : ℕ → ℕ) :
    weight cs (cs.map f) = (cs.map fun x => x ^ f x).prod := by
  induction cs with
  | nil => rfl
  | cons p cs ih => simp [weight] at ih ⊢; exact Or.inl ih
/-- The prime list and divisor-product calculation follow the compression proof in
A133411 PR 121157. Here the support length comes from the first missing prime. -/
theorem hcn_profile {n : ℕ} (hn : Record n) :
    ∃ es : List ℕ, Valid es ∧ value es = n ∧ count es = tau n := by
  let cs := primes (cut n)
  let f := n.factorization
  let es := cs.map f
  have hlen : es.length = cut n := by simp [es,cs,primes]
  have hperm : cs.Perm n.primeFactors.toList := by
    apply (List.perm_ext_iff_of_nodup ((primes_pairwise _).imp (fun h => Nat.ne_of_lt h))
      n.primeFactors.nodup_toList).2
    intro x
    simpa [cs] using support_iff hn x
  have hprod (g : ℕ → ℕ) : (cs.map g).prod = n.primeFactors.prod g :=
    (hperm.map g).prod_eq.trans (Finset.prod_map_toList _ _)
  refine ⟨es,⟨?_,?_⟩,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have := Nat.mem_primeFactors.mp ((support_iff hn p).mp hp)
    exact this.1.factorization_pos_of_dvd hn.1.ne' this.2.1
  · change (cs.map f).Pairwise (· ≥ ·)
    rw [List.pairwise_map]
    exact (primes_pairwise _).imp_of_mem (fun {p q} hp hq hlt =>
      exponents_antitone hn (Nat.prime_of_mem_primeFactors ((support_iff hn _).mp hp))
        (Nat.prime_of_mem_primeFactors ((support_iff hn _).mp hq)) hlt)
  · rw [value,hlen]
    exact (weight_mapped cs f).trans ((hprod _).trans (Nat.prod_primeFactors_pow_factorization hn.1.ne').symm)
  · simpa only [count,es,List.map_map,Function.comp_def,tau,Nat.card_divisors hn.1.ne'] using
      hprod (fun p => f p + 1)
/-- Every positive integer is dominated by a divisor record no larger than itself. -/
theorem dominated_by_record {t : ℕ} (ht : 0 < t) :
    ∃ n, Record n ∧ n ≤ t ∧ tau t ≤ tau n := by
  have hex : ∃ n, 0 < n ∧ tau t ≤ tau n := ⟨t,ht,le_rfl⟩
  let n := Nat.find hex
  obtain ⟨hn,hd⟩:=Nat.find_spec hex
  refine ⟨n,⟨hn,?_⟩,Nat.find_min' hex ⟨ht,le_rfl⟩,hd⟩
  intro x hx hpos
  by_contra! hnle
  exact Nat.find_min hex hx ⟨hpos,hd.trans hnle⟩
theorem isHCN_of_profiles {n : ℕ} (hn : 0 < n)
    (test : ∀ es, Valid es → value es < n → count es < tau n) : Record n := by
  refine ⟨hn,fun k hkn hk => ?_⟩
  obtain ⟨t,ht,htk,hτ⟩ := dominated_by_record hk
  obtain ⟨es,he,hw,hc⟩ := hcn_profile ht
  exact hτ.trans_lt (hc ▸ test es he (hw ▸ htk.trans_lt hkn))
theorem raise_head {n i j : ℕ} (hchild : Record (n * primeAt i)) (hji : j < i) :
    n.factorization (primeAt i) < n.factorization (primeAt j) := by
  have hn : n ≠ 0 := by intro hz; have h:=hchild.1; simp [hz] at h
  have h := exponents_antitone hchild (primeAt_prime j) (primeAt_prime i) (primeAt_strict hji)
  simp only [Nat.factorization_mul hn (primeAt_prime i).ne_zero, Finsupp.add_apply,
    (primeAt_prime i).factorization,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (primeAt_strict hji).ne', Nat.add_zero] at h
  have hne := (primeAt_strict hji).ne
  simpa [Finsupp.single_apply,hne,Ne.symm hne] using h
theorem prime_child_index {n i : ℕ} (hn : Record n) (hchild : Record (n * primeAt i)) :
    i ≤ cut n := by
  by_contra! h
  have lt := raise_head hchild h
  have hz : n.factorization (primeAt (cut n))=0 := Nat.find_spec (gap_exists n)
  omega
end HCNStructure
end

section
namespace HCNStructure
open OMA.S_oeis_a351627
/-- The set defining the successor may be empty in Lean. Primality of the quotient rules that out. -/
theorem prime_step {i : ℕ} (hp : Nat.Prime (a (i+1))) :
    IsHCN (hcnSeq (i+1)) ∧ hcnSeq i < hcnSeq (i+1) ∧
      hcnSeq (i+1) = hcnSeq i * a (i+1) ∧
      ∀ m : ℕ, IsHCN m → hcnSeq i ∣ m → hcnSeq i < m → hcnSeq (i+1) ≤ m := by
  let C := {m : ℕ | IsHCN m ∧ hcnSeq i ∣ m ∧ hcnSeq i < m}
  have hd : hcnSeq (i+1) = sInf C := rfl
  have ha : a (i+1) = hcnSeq (i+1) / hcnSeq i := by simp [a]
  have hC : C.Nonempty := by
    by_contra! h
    have hzero : hcnSeq (i+1)=0 := by rw [hd,h,Nat.sInf_empty]
    rw [ha,hzero,Nat.zero_div] at hp
    exact Nat.not_prime_zero hp
  have hm : hcnSeq (i+1) ∈ C := hd ▸ Nat.sInf_mem hC
  obtain ⟨hhn,hdiv,hlt⟩ := hm
  refine ⟨hhn,hlt,?_,fun m h h' h'' => hd ▸ Nat.sInf_le (show m ∈ C from ⟨h,h',h''⟩)⟩
  rw [ha,mul_comm,Nat.div_mul_cancel hdiv]
theorem record_chain (allP : ∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) :
    (∀ i, IsHCN (hcnSeq i)) ∧ StrictMono hcnSeq := by
  constructor
  · intro i
    cases i with
    | zero =>
      change IsHCN 1
      exact ⟨by decide, fun k h h' => by omega⟩
    | succ i => exact (prime_step (allP _ (by omega))).1
  · exact strictMono_nat_of_lt_succ fun i => (prime_step (allP _ (by omega))).2.1
/-- A bounded family closed under every prime minimum successor refutes the full assertion.
The family need only contain the path that would exist under the prime-ratio assumption. -/
theorem disproved_by_bounded_family (S : ℕ → Prop) (B : ℕ) (base : S 1)
    (bound : ∀ n, S n → n ≤ B)
    (closed : ∀ n p, S n → IsHCN n → p.Prime → IsHCN (n*p) →
      (∀ m, IsHCN m → n ∣ m → n < m → n*p ≤ m) → S (n*p)) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) := by
  intro h
  obtain ⟨hc,hs⟩ := record_chain h
  have mem : ∀ i, S (hcnSeq i) := by
    intro i
    induction i with
    | zero => exact base
    | succ i ih =>
      have hp:=h (i+1) (by omega)
      obtain ⟨ht,_,e,hmin⟩ := prime_step hp
      rw [e] at ht hmin ⊢
      exact closed _ _ ih (hc i) hp ht hmin
  have hlarge : B+1 ≤ hcnSeq (B+1) := hs.id_le (B+1)
  have hsmall := bound _ (mem (B+1))
  omega
end HCNStructure
end

section
namespace HCNStructure
noncomputable section
open OMA.S_oeis_a351627
/-- Raising the first exponent or a strict drop is the only possible
prime multiplication which preserves the highly composite property. -/
def slots (es : List ℕ) : List ℕ :=
  (List.range (es.length+1)).filter (fun i =>
    decide (i=0 ∨ exponent es i < exponent es (i-1)))
theorem child_in_slots (es : List ℕ) {p : ℕ} (hp : p.Prime) (child : Record (value es*p)) :
    ∃ i ∈ slots es, primeAt i = p ∧ value (raise i es) = value es*p := by
  let i := Nat.count Nat.Prime p
  have hpi : primeAt i=p := Nat.nth_count hp
  rw [← hpi] at child
  have ht (j : ℕ) (hji : j < i) : exponent es i < exponent es j := by
    simpa only [factor_value] using raise_head child hji
  have bound : i ≤ es.length := by
    by_contra! h
    have hbad := ht _ h
    simp [exponent] at hbad
  have ok : i=0 ∨ exponent es i < exponent es (i-1) := by
    by_cases h : i=0
    · exact Or.inl h
    · exact Or.inr (ht _ (by omega))
  refine ⟨i,?_,hpi,?_⟩
  · simpa [slots,ok] using Nat.lt_succ_of_le bound
  · rw [value_raise es bound,hpi]
theorem not_record_of_profile_witness (candidate w : List ℕ)
    (hval : value w < value candidate) (hτ : count candidate ≤ count w) :
    ¬ Record (value candidate) := by
  intro h
  have hh := h.2 _ hval (value_pos w)
  rw [tau_value,tau_value] at hh
  omega
/-- Each row supplies a verified larger HCN multiple as an upper bound on
the actual minimum. Only HCN prime children at or below that bound have to be
routed. The terminal row has no HCN prime child. -/
theorem refute_by_profile_path (rows : ℕ → List ℕ) (stop : ℕ)
    (base : value (rows 0)=1)
    (hint : ∀ j < stop, Record (value (rows (j+1))) ∧
      value (rows j) ∣ value (rows (j+1)) ∧ value (rows j)<value (rows (j+1)))
    (route : ∀ j < stop, ∀ i ∈ slots (rows j),
      Record (value (raise i (rows j))) →
      value (raise i (rows j)) ≤ value (rows (j+1)) →
      value (raise i (rows j)) = value (rows (j+1)))
    (terminal : ∀ i ∈ slots (rows stop), ¬ Record (value (raise i (rows stop)))) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) := by
  intro allP
  have path : ∀ j ≤ stop, hcnSeq j = value (rows j) := by
    intro j
    induction j with
    | zero => exact fun _ => base.symm
    | succ j ih =>
      intro hj
      have prev:=ih (by omega)
      obtain ⟨hc,_,hm,hmin⟩ := prime_step (allP (j+1) (by omega))
      obtain ⟨hn,hd,hl⟩ := hint j (by omega)
      rw [prev] at hmin hm
      have ub:=hmin _ hn hd hl
      have hc' : Record (value (rows j)*a (j+1)) := hm ▸ hc
      obtain ⟨i,hi,_,e⟩ := child_in_slots (rows j) (allP _ (by omega)) hc'
      have eq : value (raise i (rows j)) = hcnSeq (j+1) := e.trans hm.symm
      exact eq.symm.trans (route j (by omega) i hi (eq.symm ▸ hc) (eq.symm ▸ ub))
  obtain ⟨hc,_,hm,_⟩ := prime_step (allP (stop+1) (by omega))
  rw [path stop le_rfl] at hm
  have hc' : Record (value (rows stop)*a (stop+1)) := hm ▸ hc
  obtain ⟨i,hi,_,e⟩ := child_in_slots (rows stop) (allP _ (by omega)) hc'
  exact terminal i hi (e.symm ▸ hc')
end
end HCNStructure
end

section
namespace HCNStructure
open OMA.S_oeis_a351627
/-- On unanchored rows, all possible prime children except the designated next
row must fail the record test. Hence no positive HCN certificate is needed for
that row. On anchored rows the certified upper bound comes from the sInf minimum. -/
theorem refute_by_sparse_profile_path
    (rows : ℕ → List ℕ) (stop : ℕ) (anchor : ℕ → Bool)
    (base : value (rows 0)=1)
    (hint : ∀ j < stop, anchor j = true → Record (value (rows (j+1))) ∧
      value (rows j) ∣ value (rows (j+1)) ∧ value (rows j) < value (rows (j+1)))
    (route : ∀ j < stop, ∀ i ∈ slots (rows j),
      Record (value (raise i (rows j))) →
      (anchor j = true → value (raise i (rows j)) ≤ value (rows (j+1))) →
      value (raise i (rows j)) = value (rows (j+1)))
    (terminal : ∀ i ∈ slots (rows stop), ¬ Record (value (raise i (rows stop)))) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) := by
  intro allP
  have path : ∀ j ≤ stop, hcnSeq j = value (rows j) := by
    intro j
    induction j with
    | zero => exact fun _ => base.symm
    | succ j ih =>
      intro hj
      have prev:=ih (by omega)
      obtain ⟨hc,_,hm,hmin⟩ := prime_step (allP (j+1) (by omega))
      rw [prev] at hmin hm
      have hc' : Record (value (rows j)*a (j+1)) := hm ▸ hc
      obtain ⟨i,hi,_,e⟩ := child_in_slots (rows j) (allP _ (by omega)) hc'
      have eq : value (raise i (rows j)) = hcnSeq (j+1) := e.trans hm.symm
      refine eq.symm.trans (route j (by omega) i hi (eq.symm ▸ hc) ?_)
      intro chosen
      obtain ⟨hn,hd,hl⟩ := hint j (by omega) chosen
      exact eq.symm ▸ hmin _ hn hd hl
  obtain ⟨hc,_,hm,_⟩ := prime_step (allP (stop+1) (by omega))
  rw [path stop le_rfl] at hm
  have hc' : Record (value (rows stop)*a (stop+1)) := hm ▸ hc
  obtain ⟨i,hi,_,e⟩ := child_in_slots (rows stop) (allP _ (by omega)) hc'
  exact terminal i hi (e.symm ▸ hc')
end HCNStructure
end

section
namespace HCNStructure
private theorem col_step (e : ℕ) (es : List ℕ) (j : ℕ) :
    col (e::es) j = (if j ≤ e then 1 else 0) + col es j := by
  by_cases h : j ≤ e <;> simp [col,h,Nat.add_comm]
/-- For a positive column number, an entry is in the Ferrers column exactly when
its row lies before the column width. Zero padding after the rows is built in. -/
theorem below_col_iff {es : List ℕ} (hv : Valid es) (i j : ℕ) (hj : 0 < j) :
    i < col es j ↔ j ≤ exponent es i := by
  induction es generalizing i with
  | nil => simp [col,exponent,hj.not_ge]
  | cons e es ih =>
    have ht : Valid es :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem e hx),hv.2.tail⟩
    by_cases h : j ≤ e
    · rw [col_step,if_pos h]
      cases i with
      | zero => simp [exponent,h]
      | succ i => simpa [exponent, Nat.add_comm] using ih ht i
    · have hz := col_zero_of_head_lt (e::es) hv (show (e::es).headD 0 < j by simpa using lt_of_not_ge h)
      have hzt : col es j = 0 := by simpa [col_step,h] using hz
      rw [hz]
      cases i with
      | zero => simp [exponent,h]
      | succ i =>
        have hno : ¬ j ≤ exponent es i := by rw [← ih ht i,hzt]; omega
        simpa [exponent] using hno
theorem slot_width {es : List ℕ} (hv : Valid es) {i : ℕ} (hi : i ∈ slots es) :
    col es (exponent es i+1) = i ∧
      (exponent es i = 0 ∨ i < col es (exponent es i)) := by
  have ok : i=0 ∨ exponent es i < exponent es (i-1) := by
    simpa using (List.mem_filter.mp hi).2
  have hnot : ¬ i < col es (exponent es i+1) := by
    rw [below_col_iff hv _ _ (by omega)]
    omega
  constructor
  · rcases ok with rfl|hlt
    · omega
    · have hprev := (below_col_iff hv (i-1) (exponent es i+1) (by omega)).2 hlt
      omega
  · by_cases h : exponent es i=0
    · exact Or.inl h
    · exact Or.inr ((below_col_iff hv _ _ (by omega)).2 le_rfl)
theorem col_raise (es : List ℕ) {i : ℕ} (hi : i ≤ es.length) (j : ℕ) (hj : 0<j) :
    col (raise i es) j = col es j + (if j = exponent es i+1 then 1 else 0) := by
  induction es generalizing i with
  | nil =>
    have : i=0 := by simpa using hi
    subst i
    by_cases he : j=1
    · subst j; simp [raise,col,exponent]
    · have hn : ¬j≤1 := by omega
      simp [raise,col,exponent,he,hn]
  | cons e es ih =>
    cases i with
    | zero =>
      change col ((e+1)::es) j = col (e::es) j + (if j=e+1 then 1 else 0)
      rw [col_step,col_step]
      by_cases hl : j ≤ e
      · have hl' : j ≤ e+1 := by omega
        have he : j ≠ e+1 := by omega
        simp [hl,hl',he]
      · by_cases he : j=e+1
        · subst j; simp [Nat.add_comm]
        · have hl' : ¬ j ≤ e+1 := by omega
          simp [hl,hl',he]
    | succ i =>
      change col (e :: raise i es) j = col (e::es) j + (if j=exponent es i+1 then 1 else 0)
      rw [col_step,col_step, ih (by simpa using hi), Nat.add_assoc]
theorem exponent_le_height {es : List ℕ} (hv : Valid es) (i : ℕ) :
    exponent es i ≤ es.headD 0 := by
  by_contra! h
  have hpos : 0 < exponent es i := by omega
  have hlt := (below_col_iff hv i _ hpos).2 le_rfl
  rw [col_zero_of_head_lt _ hv h] at hlt
  omega
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
/-- The low six bits give the outgoing column and the positive-anchor flag.
The next 180 bits select twenty signed templates; the rest are column widths. -/
def outgoing (r : ℕ) : ℕ := r % 32
def hasAnchor (r : ℕ) : Bool := decide (32 ≤ r % 64)
def packetWidths (r : ℕ) := unpack 2048 20 (r / 64 / 512^20)
def packetCodes (r : ℕ) := unpack 512 20 (r / 64)
def nextIndex (r : ℕ) : Option ℕ :=
  if outgoing r < 20 then some (widthAt (packetWidths r) (outgoing r)) else none
private theorem unpack_length (b k n : ℕ) : (unpack b k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [unpack,ih]
def packedOK (t : PrimeTable) (patterns : Array ℕ) (r : ℕ) : Bool :=
  allowedWidth t.ps.size (packetWidths r) && (widthAt (packetWidths r) 19 == 0) &&
  rowOK t patterns (packetWidths r) (packetCodes r) (nextIndex r) (hasAnchor r)
/-- If the exponent at a prime slot equals the padded height, the last
column would have to be nonempty. -/
private theorem slot_level {ws : List ℕ} (hs : ws.Pairwise (· ≥ ·)) (hL : ws.length=20)
    (hz : widthAt ws 19 = 0) {i : ℕ} (hi : i ∈ slots (fromColumns ws)) :
    ∃ l < ws.length, widthAt ws l = i ∧ boundary ws l = true := by
  let es := fromColumns ws
  let l := exponent es i
  obtain ⟨he,hprev⟩ := slot_width (fromColumns_valid ws) hi
  have heq : widthAt ws l = i := by simpa only [l,es,widthAt,fromColumns_col ws hs] using he
  have hbound : l ≤ 20 := by
    have e := exponent_le_height (fromColumns_valid ws) i
    have height : (fromColumns ws).headD 0 ≤ ws.length := by
      generalize hz' : fromColumns ws = ex
      cases ex with
      | nil => simp
      | cons a as =>
        apply fromColumns_height ws a
        rw [hz']; simp
    change exponent (fromColumns ws) i ≤ 20
    omega
  have small : l < 20 := by
    by_contra! hn
    have e : exponent (fromColumns ws) i = 20 := by change l=20; omega
    rcases hprev with h|h
    · omega
    · rw [e, show (20:ℕ)=19+1 by decide,fromColumns_col ws hs 19] at h
      change i < widthAt ws 19 at h
      omega
  refine ⟨l,by omega,heq,?_⟩
  apply decide_eq_true
  rcases hprev with h|h
  · exact Or.inl h
  · by_cases z : l=0
    · exact Or.inl z
    · right
      have eq : exponent (fromColumns ws) i = (l-1)+1 := by change l = (l-1)+1; omega
      rw [eq,fromColumns_col ws hs (l-1)] at h
      rw [heq]
      exact h
theorem packet_permitted {t : PrimeTable} {N : ℕ} (ht : t.valid N = true)
    {patterns : Array ℕ} {r : ℕ} (h : packedOK t patterns r = true)
    {i : ℕ} (hi : i ∈ slots (fromColumns (packetWidths r)))
    (hr : Record (value (fromColumns (packetWidths r))*primeAt i)) :
    permitted (nextIndex r) (hasAnchor r) i = true := by
  simp only [packedOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hb,hz⟩,hc⟩:=h
  have sorted : (packetWidths r).Pairwise (· ≥ ·) := by
    simpa only [allowedWidth,Bool.and_eq_true,decide_eq_true_eq] using (show
      decide ((packetWidths r).Pairwise (· ≥ ·)) = true from (Bool.and_eq_true_iff.mp hb).1)
  obtain ⟨l,hl,he,hB⟩ := slot_level sorted (unpack_length ..) hz hi
  rw [←he] at hr ⊢
  exact permitted_of_record ht hc sorted hl hB hr
end HCNStructure
end

section
namespace HCNStructure
def packedPatterns : Array ℕ := #[83935250,223522897938,601412911122,154736345106,369762441969682,667149038684060690,667148832458457106,292208820242,151109682,414524800109688851,677622383731784735319441426,651512330108946,683160615750287278098,251740210,661740608972195935337491,646230781733782992915,683160404300088261651,651306205233170,666937554259525650,228887548248082,669154238487642130,395489359891,616053147222034,653470902302739,682944231552334216211,682944231586794684434,755069267729631061196455954,703212848007954450,651512430870578,651306272473138,699334893109590274129938,686731296882738,635741189139,651512598609970,292309581874,532693434386,646230852274424496146,705253541723390002,631084610316447764,631084885460697106,646014573801656858643,661740609112935571177490,682799905154915155986,486828959695192082,669154203995782162,424545523307353522194,558956853757820946,667148900976640018,535442406996340424722,646014538581851288596,414700859474165778,545856302497842,651168667712530,699556470528157002317842,661740609113105423745042,667148729211502610,651512397282322,705253541622628370,404981307981842,699556254003290416660498,360961915922,666937623012524050,378636843756929042,703213054267015186,545856168181778,616293665455122,666902337640546322,646231063449410027538,369659396309010,522892975680831506,257916321842,616087506960402,646014609022569724946,498512713990390462483,545546897014802,651512531697746,616293833457746,651512329125906,586108886071586496495634,475418905952306,498512854830989491219,646230852136920463379,630910956229147667,635906865171,686318711554066,414595237604801555,631085022866096146,666796782377810963,677622383587528637822320658,440200006254610,464041164850,395321621555,475178152837138,631084713494265874,601849150482,646052819178683940882,361096134706,369762609709074,558956716318900242,567455858738,661740608796205323960338,683160404368874913810,703213054401297426,532760641586,661740609113174109667346,683160404229189843987,257882636306,414560055380197394,581075000770610,595021007115304978,677622383587530801412096018,510477163346933275738130,537570111390016912402,685213871972972281874,532727053330,631085022664802322,693885320941347568930636480530,693885320941347498596252041234,218284114,561210680762482706,595021007081750546,601647956050,630873710376665170,558956991232491634,595021006914011154,572371818316828917778,661740609113036570083346,631085023033932818,440199874133010,510637436354578,586108886144190802640946,510362524925970,581075202064434,326601097234,677622383731890288500817938,631085022866260018,616293967446066,653470936023122,299325011869714,461583302770966020114,450764840865218578,498333696018,661740609112899032496147,661740464680982854811666,631084747786859540,653299036504082,683160615440680566835,464276275314,450591049308487698,601547194418,450764943977955346,450764806505480210,450764737754512402,440062567398418,342572896759169042,440200140536850,440200039809042,533062795378,631084816538844179,661740609112935539719186,326568558610,464275945491,661740608972198116376594,677622383587634261870592018,630873641655025682,737372331943242772856883,737372331767080362752019,699556326272231236746259,285360210,461583091458476392466,429647773714,461439046673538007058,450764840932294674,535442162765107608594,609301370548818886674,580868775133202,609301511423645532178,595020835148873746,567455857682,646231063414983144468,719837510689433369618,716345678102764786464899090,189096083474,440030321590354,461583232333535920146,486690180646878226,609301511251813318674,292207837202,661740609112899063954451,651512298650642,722179626724751392786,350794575808458442770,404981173796882,450764737754513458,630768054145499154,198316833623818258,334440664514578,414700928193642514,404981375090706,440200140603442,429882818642,461439011454772625426,510637671563346,595021007249653810,572371959125217787954,586108708143117331644434,677622162084701146313701395,677622383731784666597866515,326602113042,407182343454738,510477163452692684652562,472661302037505711882258,464007512082,512561548148754,360995504178,264106313596946,313865094086007013394,285293586,334543743696914,350794646281424781330,404981375254578,395489427506,461583302770898811923,472661157781509249253394,498406916782543648786,661740392660840963159060,661740608936942778759187,306508880974856210,257916190738,369762609905714,414700825147981842,395321654290,498512854798810791954,498512854831056699410,631084851067633714,601849151538,646014679425705099282,620802068,117489682,184664114,264106280075282,292309483538,318849074,342572896725647378,378636912476405778,260030218354,264071920336914,535442407097372852242,512630234071058,498400903218,646231063415050289170,651512733220978,646231063449412223058,404981142305810,414700756361329683,189129637906,218218546,259963043890,299325078978578,378636912543481874,318848018,326702874674,352632978,387724198444659818514,342572862365909010,334543777251346,326635798578,361096298578,378636912442851346,395288035346,414700827228291090,486828959764463698,285458546,522892975681028146,486652831642729491,498512854762303568915,486828719143435283,498669371474,486654034,522892734927847442,623924747697916204957714,558956991229345810,567456055410,520274034,533062664274,520208466,318946354,616293766152242,646231063449510824050,683160615750153322546,646231063587017015346,616293665521714,646014609054781978643,651100015409170,670636032146,636242772114,251710480]
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
/-- Restore each packet's widths from the first packet and the succession of
single-cell moves. Independent adjacency tests below validate every such move. -/
def expandChunk : ℕ → List ℕ → List ℕ
  | _, [] => []
  | w, data :: tail =>
    (w * (512^20 * 64) + data) :: expandChunk (w+2048^(outgoing data)) tail
def checkedRow (r : ℕ) : Bool := packedOK certifiedTable packedPatterns r
def link (a b : ℕ) : Bool :=
  decide (outgoing a < (packetWidths a).length) &&
    (packetWidths b == (packetWidths a).modify (outgoing a) Nat.succ)
def linked : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: tail => link a b && linked (b :: tail)
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope OMA.S_oeis_a351627
private lemma packet_sorted {r : ℕ} (h : checkedRow r = true) :
    (packetWidths r).Pairwise (· ≥ ·) := by
  simp only [checkedRow,packedOK,allowedWidth,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1
private lemma link_mass {r s : ℕ} (hr : checkedRow r = true) (hs : checkedRow s = true)
    (hl : link r s = true) :
    value (fromColumns (packetWidths s)) = value (fromColumns (packetWidths r)) *
      primeAt (widthAt (packetWidths r) (outgoing r)) := by
  obtain ⟨ho,he⟩ := Bool.and_eq_true_iff.mp hl
  have hpos := of_decide_eq_true ho
  have eq := eq_of_beq he
  rw [value_fromColumns _ (packet_sorted hs),eq,mass_add_cell _ hpos,
      value_fromColumns _ (packet_sorted hr)]
theorem refute_by_packets (pack : ℕ → ℕ) (stop : ℕ)
    (base : value (fromColumns (packetWidths (pack 0))) = 1)
    (checks : ∀ j ≤ stop, checkedRow (pack j) = true)
    (links : ∀ j < stop, link (pack j) (pack (j+1)) = true)
    (terminalCode : 20 ≤ outgoing (pack stop))
    (anchors : ∀ j < stop, hasAnchor (pack j) = true →
        Record (value (fromColumns (packetWidths (pack (j+1)))))) :
    ¬ (∀ k : ℕ, 1 ≤ k → Nat.Prime (a k)) := by
  apply refute_by_sparse_profile_path (fun j => fromColumns (packetWidths (pack j)))
    stop (fun j => hasAnchor (pack j)) base
  · intro j hj hpos
    refine ⟨anchors j hj hpos, ?_, ?_⟩
    · rw [link_mass (checks j hj.le) (checks _ (by omega)) (links j hj)]
      exact dvd_mul_right _ _
    · rw [link_mass (checks j hj.le) (checks _ (by omega)) (links j hj)]
      exact lt_mul_of_one_lt_right (value_pos _) (primeAt_prime _).one_lt
  · intro j hj i hi hrec upper
    have hbound : i ≤ (fromColumns (packetWidths (pack j))).length := by
      exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hi).1)
    have hchild := value_raise (fromColumns (packetWidths (pack j))) hbound
    rw [hchild] at hrec upper ⊢
    have h_allow := packet_permitted certifiedTable_valid (checks j hj.le) hi hrec
    have link' := links j hj
    have ho := of_decide_eq_true (Bool.and_eq_true_iff.mp link').1
    have ho20 : outgoing (pack j) < 20 := by
      have hh : (packetWidths (pack j)).length = 20 := by
        generalize eq : pack j / 64 / 512^20 = n
        change (unpack 2048 20 (pack j/64/512^20)).length = 20
        rw [eq]
        generalize hk : 20 = k
        clear hk eq
        induction k generalizing n with
        | zero => rfl
        | succ k ih => simp [unpack,ih]
      simpa only [hh] using ho
    have after := link_mass (checks j hj.le) (checks _ (by omega)) link'
    rw [nextIndex,if_pos ho20,permitted] at h_allow
    rcases of_decide_eq_true h_allow with h | ⟨ha,hlt⟩
    · rw [after,h]
    · have hle := upper ha
      rw [after] at hle
      exact ((not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left (primeAt_strict hlt) (value_pos _))).elim
  · intro i hi hrec
    have hbound : i ≤ (fromColumns (packetWidths (pack stop))).length :=
      Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hi).1)
    rw [value_raise _ hbound] at hrec
    have k := packet_permitted certifiedTable_valid (checks stop le_rfl) hi hrec
    simp [nextIndex,not_lt.mpr terminalCode,permitted] at k
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope OMA.S_oeis_a351627
def covered (anchors : List (List ℕ)) : List ℕ → Bool
  | [] | [_] => true
  | r :: s :: tail =>
    (!hasAnchor r || anchors.contains (packetWidths s)) && covered anchors (s::tail)
private theorem linked_get {xs : List ℕ} (hx : linked xs = true) {i : ℕ}
    (hi : i+1 < xs.length) : link (xs[i]?.getD 0) (xs[i+1]?.getD 0) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases rest with
    | nil => simp at hi
    | cons s tail =>
      have hh := Bool.and_eq_true_iff.mp hx
      cases i with
      | zero => simpa using hh.1
      | succ j =>
        have small : j+1 < (s::tail).length := by simpa using hi
        exact ih hh.2 small
private theorem covered_get {anchors : List (List ℕ)} {xs : List ℕ}
    (hx : covered anchors xs = true) {i : ℕ} (hi : i+1 < xs.length)
    (ha : hasAnchor (xs[i]?.getD 0) = true) :
    packetWidths (xs[i+1]?.getD 0) ∈ anchors := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases rest with
    | nil => simp at hi
    | cons s tail =>
      have hh := Bool.and_eq_true_iff.mp hx
      cases i with
      | zero =>
        have hA : hasAnchor r = true := ha
        simpa [hA] using hh.1
      | succ j =>
        have small : j+1 < (s::tail).length := by simpa using hi
        exact ih hh.2 small ha
theorem refute_by_packet_list (xs : List ℕ) (stop : ℕ) (anchors : List (List ℕ))
    (hLen : xs.length = stop+1)
    (hbase : value (fromColumns (packetWidths (xs[0]?.getD 0))) = 1)
    (hchecked : xs.all checkedRow = true) (hlinked : linked xs = true)
    (hterminal : 20 ≤ outgoing (xs[stop]?.getD 0))
    (hcover : covered anchors xs = true)
    (hrecords : ∀ w ∈ anchors, Record (value (fromColumns w))) :
    ¬ (∀ k : ℕ, 1 ≤ k → Nat.Prime (a k)) := by
  refine refute_by_packets (fun i => xs[i]?.getD 0) stop hbase ?_ ?_ hterminal ?_
  · intro j hj
    have hj' : j < xs.length := by omega
    rw [List.getElem?_eq_getElem hj']
    exact List.all_eq_true.mp hchecked _ (List.getElem_mem hj')
  · intro j hj
    exact linked_get (i:=j) hlinked (by omega)
  · intro j hj ha
    exact hrecords _ (covered_get (i:=j) hcover (by omega) ha)
end HCNStructure
end

section
namespace HCNEnvelope
open Finset
structure Window where
  opt : ℕ
  lo : ℕ
  costs : List ℕ
  deriving Repr, DecidableEq
def Window.cost (r : Window) (B n : ℕ) : ℕ :=
  if n < r.lo then B+1 else r.costs[n-r.lo]?.getD (B+1)
def Window.layer (r : Window) (P : ℕ → ℕ) (B j : ℕ) : Layer :=
  ⟨j,(List.range r.costs.length).map fun i =>
    ⟨r.lo+i, r.cost B (r.lo+i), P (r.lo+i)⟩⟩
theorem Window.mem_layer (r : Window) (P : ℕ → ℕ) {B n j : ℕ}
    (h : r.cost B n ≤ B) :
    (⟨n,r.cost B n,P n⟩ : Choice) ∈ (r.layer P B j).choices := by
  by_cases hl : n < r.lo
  · simp [Window.cost,hl] at h
  · have hi : n-r.lo < r.costs.length := by
      by_contra! hn
      simp [Window.cost,hl,List.getElem?_eq_none (by omega : r.costs.length ≤ n-r.lo)] at h
    have he : r.lo + (n-r.lo) = n := by omega
    exact List.mem_map.mpr ⟨n-r.lo,List.mem_range.mpr hi,by simp [he]⟩
def windows (table : ℕ → Window) (P : ℕ → ℕ) (B : ℕ) : ℕ → List Layer
  | 0 => []
  | j+1 => (table (j+1)).layer P B (j+1) :: windows table P B j
def widthMass (P L : ℕ → ℕ) (J : ℕ) : ℕ := ∏ i ∈ Finset.range J, P (L (i+1))
def widthCount (L : ℕ → ℕ) (J : ℕ) : ℕ := ∏ i ∈ Finset.range J, (i+2)^(L (i+1)-L (i+2))
def totalCost (table : ℕ → Window) (B : ℕ) (L : ℕ → ℕ) (J : ℕ) : ℕ :=
  ∑ i ∈ Finset.range J, (table (i+1)).cost B (L (i+1))
theorem path_of_budget (table : ℕ → Window) (P L : ℕ → ℕ) (B J : ℕ)
    (hmono : Antitone L) {available : ℕ} (hAvail : available ≤ B)
    (hs : totalCost table B L J ≤ available) (w t : ℕ) :
    Path (windows table P B J) (L (J+1)) available w t
      (w*widthMass P L J) (t*widthCount L J) := by
  induction J generalizing available w t with
  | zero => simpa [windows,widthMass,widthCount] using (Path.nil (L 1) available w t)
  | succ J ih =>
    let c : Choice := ⟨L (J+1),(table (J+1)).cost B (L (J+1)),P (L (J+1))⟩
    have hsum : totalCost table B L J + c.cost ≤ available := by
      simpa [totalCost,c,Finset.sum_range_succ] using hs
    have hc : c ∈ ((table (J+1)).layer P B (J+1)).choices :=
      Window.mem_layer _ _ (show c.cost ≤ B by omega)
    have hnext := ih (available := available-c.cost) (by omega) (by omega)
      (w*c.factor) (t*(J+2)^(c.width-L (J+2)))
    have hstep := Path.cons c hc (hmono (by omega : J+1 ≤ J+2)) (show c.cost ≤ available by omega) hnext
    simpa only [windows,Window.layer,c,widthMass,widthCount,Finset.prod_range_succ,
      Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hstep
theorem check_widths (table : ℕ → Window) (P L : ℕ → ℕ) (B J W T : ℕ)
    (hmono : Antitone L) (hlast : L (J+1) = 0)
    (hb : totalCost table B L J ≤ B)
    (hc : passes W T (windows table P B J) 0 B 1 1 = true) :
    W ≤ widthMass P L J ∨ widthCount L J < T := by
  have h := path_of_budget table P L B J hmono (le_refl B) hb 1 1
  rw [hlast] at h
  simpa using passes_sound h hc
end HCNEnvelope
end

section
namespace HCNEnvelope
def divisionPoint (T t prev lo hi : ℕ) : ℕ :=
  min (hi+1) (max lo (if T ≤ t then prev else prev + ((T-1)/t).log2 + 1))
def terminal (T t prev lo hi w : ℕ) (threshold : ℕ → ℕ) : Bool :=
  let pivot := divisionPoint T t prev lo hi
  decide ((pivot ≤ prev ∨ pivot ≤ lo ∨ t * 2^(pivot-1-prev) < T) ∧
    (hi < pivot ∨ threshold pivot ≤ w))
/-- The single pivot splits the unit-exponent layer into small counts and large values.
Its formula is a search heuristic; the two checked inequalities suffice for soundness. -/
theorem terminal_sound {T t prev lo hi w W n : ℕ} (F P : ℕ → ℕ)
    (hp : Monotone P) (hne : lo ≤ hi)
    (hF : ∀ i, lo ≤ i → i ≤ hi → W ≤ F i * P i)
    (hprev : prev ≤ n) (hnlo : lo ≤ n) (hnhi : n ≤ hi)
    (h : terminal T t prev lo hi w F = true) : W ≤ w * P n ∨ t * 2^(n-prev) < T := by
  let p := divisionPoint T t prev lo hi
  change decide ((p ≤ prev ∨ p ≤ lo ∨ t*2^(p-1-prev) < T) ∧ (hi<p ∨ F p≤w)) = true at h
  obtain ⟨hl,hr⟩ := of_decide_eq_true h
  have hpLo : lo ≤ p := by dsimp [p,divisionPoint];omega
  rcases le_or_gt p n with hpn | hpn
  · apply Or.inl
    have hpf : F p ≤ w := hr.resolve_left (by omega)
    exact (hF p hpLo (by omega)).trans (Nat.mul_le_mul hpf (hp hpn))
  · apply Or.inr
    have hlast := (hl.resolve_left (by omega)).resolve_left (by omega)
    exact (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0<2) (show n-prev≤p-1-prev by omega))).trans_lt hlast
def accelerated (W T B : ℕ) (P F : ℕ → ℕ) (table : ℕ → Window) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, w,t => decide (W ≤ w ∨ t<T)
  | 1, prev, _, w,t =>
    terminal T t prev (table 1).lo ((table 1).lo+(table 1).costs.length-1) w F
  | j+2, prev, rem, w,t =>
    ((table (j+2)).layer P B (j+2)).choices.all fun c =>
      if prev ≤ c.width ∧ c.cost ≤ rem then
        accelerated W T B P F table (j+1) c.width (rem-c.cost)
          (w*c.factor) (t*(j+3)^(c.width-prev))
      else true
theorem accelerated_sound (W T B : ℕ) (P F : ℕ → ℕ) (table : ℕ → Window) (j : ℕ)
    (hp : Monotone P) (hne : 0<(table 1).costs.length)
    (hF : ∀ i, (table 1).lo ≤ i → i < (table 1).lo+(table 1).costs.length → W ≤ F i * P i)
    (prev rem w t : ℕ) :
    accelerated W T B P F table j prev rem w t = true →
    passes W T (windows table P B j) prev rem w t = true := by
  induction j generalizing prev rem w t with
  | zero => exact id
  | succ j ih =>
    cases j with
    | zero =>
      intro h
      let r := table 1
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have hi' : i < r.costs.length := List.mem_range.mp hi
      dsimp only
      split
      next hg =>
        have hres := terminal_sound F P hp
          (show r.lo ≤ r.lo+r.costs.length-1 by omega) (fun i hl hu => hF i hl (by change i < r.lo + r.costs.length; omega))
          hg.1 (show r.lo ≤ r.lo + i by omega) (show r.lo+i ≤ r.lo+r.costs.length-1 by omega) h
        simpa [windows,passes,r,Window.layer] using hres
      next => rfl
    | succ j =>
      intro h
      apply List.all_eq_true.mpr
      intro c hc
      have hstep := List.all_eq_true.mp h c hc
      split
      next hg =>
        simp only [hg,if_true] at hstep
        exact ih _ _ _ _ hstep
      next => rfl
end HCNEnvelope
end

section
namespace HCNEnvelope
open Finset HCNStructure
def extendedOpt (tab : ℕ → Window) (J j : ℕ) : ℕ := if j ≤ J then (tab j).opt else 0
def extendedCost (tab : ℕ → Window) (J B j n : ℕ) : ℕ :=
  if j ≤ J then (tab j).cost B n else if j = J+1 ∧ 0<n then B+1 else 0
def extendedUpper (upper : ℕ → ℕ) (J j : ℕ) : ℕ := if j ≤ J then upper j else 0
lemma sum_upper_extend (upper : ℕ → ℕ) (J N : ℕ) (hJN : J≤N) :
    ∑ i ∈ range N, extendedUpper upper J (i+1) = ∑ i ∈ range J, upper (i+1) := by
  calc
    _ = ∑ i ∈ range J, extendedUpper upper J (i+1) :=
      (Finset.sum_subset (Finset.range_mono hJN) (fun i hi hnot => by
        simp only [Finset.mem_range, not_lt] at hnot
        simp [extendedUpper,show ¬ i+1 ≤ J by omega])).symm
    _ = _ := Finset.sum_congr rfl (fun i hi => by
      have := Finset.mem_range.mp hi
      simp [extendedUpper,show i+1≤J by omega])
lemma profile_loss (es : List ℕ) (hv : Valid es) (N : ℕ) (hN : es.headD 0 ≤ N)
    (a b : ℕ) (opt : ℕ → ℕ) :
    (∏ i ∈ range N, columnLoss primorialByIndex a b (i+1) (opt (i+1)) (col es (i+1))) =
    loss a b (value es) (count es)
      (∏ i ∈ range N, (primorialByIndex (opt (i+1)) : ℚ))
      (∏ i ∈ range N, increment (i+1) ^ opt (i+1)) := by
  unfold columnLoss
  rw [loss_product]
  congr 1
  · rw [← Nat.cast_prod]; exact_mod_cast (value_columns es N hv hN).symm
  · rw [count_ratios es N hv hN]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    unfold increment
    push_cast
    ring
theorem anchor_sound (es target : List ℕ) (he : Valid es) (ht : Valid target)
    (a b B J K : ℕ) (ha : a ≠ 0) (tab : ℕ → Window) (upper : ℕ → ℕ)
    (R : ℚ) (hR : 1<R)
    (hwidth : ∀ j, col es j ≤ K)
    (hmax : target.headD 0 ≤ J)
    (hbudget : ∑ i ∈ range J, upper (i+1) ≤ B)
    (hP : ∀ n, 0 < primorialByIndex n) (hT : 0 < count target)
    (hlower : ∀ j, 0<j → ∀ w, w≤K →
      R ^ extendedCost tab J B j w ≤ columnLoss primorialByIndex a b j (extendedOpt tab J j) w)
    (hupper : ∀ j, 0<j →
      columnLoss primorialByIndex a b j (extendedOpt tab J j) (col target j) ≤ R ^ extendedUpper upper J j)
    (check : passes (value target) (count target) (windows tab primorialByIndex B J) 0 B 1 1 = true) :
    value target ≤ value es ∨ count es < count target := by
  by_contra! h
  obtain ⟨hw, hc⟩ := h
  let N := max (J+1) (es.headD 0)
  have hJN : J < N := by dsimp [N]; omega
  have hen : es.headD 0 ≤ N := by dsimp [N]; omega
  have htn : target.headD 0 ≤ N := by omega
  have htotal :
      (∑ i ∈ range N, extendedCost tab J B (i+1) (col es (i+1))) <
        ∑ i ∈ range N, extendedUpper upper J (i+1) := by
    apply budget_of_smaller_loss (range N) hR _ _
      (fun i => columnLoss primorialByIndex a b (i+1) (extendedOpt tab J (i+1)) (col es (i+1)))
      (fun i => columnLoss primorialByIndex a b (i+1) (extendedOpt tab J (i+1)) (col target (i+1)))
    · exact fun i _ => hlower _ (by omega) _ (hwidth _)
    · exact fun i _ => (columnLoss_pos _ _ _ _ _ _ (by omega) hP).le
    · exact fun i _ => hupper _ (by omega)
    · rw [profile_loss es he N hen,profile_loss target ht N htn]
      apply loss_lt_of_competes a b ha (by positivity) (by exact_mod_cast hT) _ _ (by exact_mod_cast hw) (by exact_mod_cast hc)
      · exact Finset.prod_pos (fun i _ => by exact_mod_cast hP _)
      · exact Finset.prod_pos (fun i _ => pow_pos (increment_pos _ (by omega)) _)
  rw [sum_upper_extend upper J N hJN.le] at htotal
  have hsum : ∑ i ∈ range N, extendedCost tab J B (i+1) (col es (i+1)) ≤ B :=
    htotal.le.trans hbudget
  have last := Finset.single_le_sum
    (f := fun i => extendedCost tab J B (i+1) (col es (i+1))) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hJN)
  have hz : col es (J+1) = 0 := by
    by_contra! hn
    have hex : extendedCost tab J B (J+1) (col es (J+1)) = B+1 := by
      simp [extendedCost,show ¬J+1≤J by omega,show 0<col es (J+1) by omega]
    rw [hex] at last
    exact (Nat.not_succ_le_self B) (last.trans hsum)
  have hh : es.headD 0 ≤ J := by
    cases es with
    | nil => simp
    | cons e tail =>
      by_contra! hn
      simp only [List.headD_cons] at hn
      have hv : e ∈ ((e::tail).filter (fun t => decide (J+1≤t))) :=
        List.mem_filter.mpr ⟨by simp, by simp [show J+1≤e by omega]⟩
      have hz' := List.eq_nil_of_length_eq_zero hz
      rw [hz'] at hv
      exact List.not_mem_nil hv
  have total : totalCost tab B (col es) J ≤ B := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := range J) (t := range N)
      (f := fun i => extendedCost tab J B (i+1) (col es (i+1))) (range_mono hJN.le) (fun _ _ _ => Nat.zero_le _)
    calc
      _ = ∑ i ∈ range J, extendedCost tab J B (i+1) (col es (i+1)) := Finset.sum_congr rfl (fun i hi => by
        have := Finset.mem_range.mp hi
        simp [extendedCost,show i+1≤J by omega])
      _ ≤ _ := hsub.trans hsum
  have outcome := check_widths tab primorialByIndex (col es) B J (value target) (count target) (col_antitone es) hz total check
  rw [show widthMass primorialByIndex (col es) J = value es from (value_columns es J he hh).symm,
    show widthCount (col es) J = count es from (count_runs es J he hh).symm] at outcome
  omega
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
def Window.hi (r : Window) : ℕ := r.lo + r.costs.length - 1
/-- Exactly the numeric facts that one stored exponent layer must validate. -/
structure CheckedWindow (P p : ℕ → ℕ) (a b B K j : ℕ) (R : ℚ)
    (r : Window) (tw upper : ℕ) : Prop where
  nonempty : 0 < r.costs.length
  le_opt : r.lo ≤ r.opt
  opt_le : r.opt ≤ r.hi
  left_support : 0 < r.opt → (p (r.opt-1):ℚ)^a ≤ (increment j)^b
  right_support : (increment j)^b ≤ (p r.opt:ℚ)^a
  inside : ∀ n, r.lo ≤ n → n ≤ r.hi → R^(r.cost B n) ≤ columnLoss P a b j r.opt n
  left_edge : 0<r.lo → R^(B+1) ≤ columnLoss P a b j r.opt (r.lo-1)
  right_edge : r.hi<K → R^(B+1) ≤ columnLoss P a b j r.opt (r.hi+1)
  target_upper : columnLoss P a b j r.opt tw ≤ R^upper
theorem CheckedWindow.lower {P p : ℕ → ℕ} {a b B K j : ℕ} {R : ℚ}
    {r : Window} {tw upper : ℕ} (H : CheckedWindow P p a b B K j R r tw upper)
    (hj : 0<j) (hP : ∀ k, 0<P k) (rec : ∀ k, P (k+1) = P k * p k) (hp : Monotone p)
    {n : ℕ} (hn : n ≤ K) : R^(r.cost B n) ≤ columnLoss P a b j r.opt n := by
  rcases lt_or_ge n r.lo with hlow | hlow
  · have hs := columnLoss_sides P p a b j r.opt hj hP rec hp H.left_support H.right_support
    simpa only [Window.cost,if_pos hlow] using
      outside_interval hs.1 hs.2 H.le_opt H.opt_le hn H.left_edge H.right_edge (Or.inl hlow)
  · rcases le_or_gt n r.hi with hhigh | hhigh
    · exact H.inside n hlow hhigh
    · have hs := columnLoss_sides P p a b j r.opt hj hP rec hp H.left_support H.right_support
      have hnone : r.costs[n-r.lo]? = none := List.getElem?_eq_none (by
        have hh:=hhigh;unfold Window.hi at hh;omega)
      simpa only [Window.cost,if_neg (Nat.not_lt.mpr hlow),hnone,Option.getD_none] using
        outside_interval hs.1 hs.2 H.le_opt H.opt_le hn H.left_edge H.right_edge (Or.inr hhigh)
theorem increment_antitone {j k : ℕ} (hj : 0<j) (hjk : j≤k) : increment k ≤ increment j := by
  unfold increment
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.lt_of_lt_of_le hj hjk) (by exact_mod_cast hj)).mpr
  have h : (j:ℚ) ≤ (k:ℚ) := by exact_mod_cast hjk
  linarith
theorem extend_lower_upper (P p : ℕ → ℕ) (a b B J K : ℕ) (tab : ℕ → Window)
    (upper targetWidth : ℕ → ℕ) (R : ℚ) (hP : ∀ k, 0<P k)
    (rec : ∀ k, P (k+1) = P k * p k) (hp : Monotone p)
    (hw : ∀ j, 0<j → j≤J → CheckedWindow P p a b B K j R (tab j) (targetWidth j) (upper j))
    (hz : ∀ j, J<j → targetWidth j = 0)
    (htail : (increment (J+1))^b ≤ (p 0:ℚ)^a)
    (hcut : R^(B+1) ≤ columnLoss P a b (J+1) 0 1) :
    (∀ j, 0<j → ∀ n, n≤K → R^extendedCost tab J B j n ≤ columnLoss P a b j (extendedOpt tab J j) n) ∧
    (∀ j, 0<j → columnLoss P a b j (extendedOpt tab J j) (targetWidth j) ≤ R^extendedUpper upper J j) := by
  constructor
  · intro j hj n hn
    by_cases h : j≤J
    · simpa [extendedCost,extendedOpt,h] using (hw j hj h).lower hj hP rec hp hn
    · have hmon := (columnLoss_sides P p a b j 0 hj hP rec hp (by simp)
          ((pow_le_pow_left₀ (increment_pos j hj).le (increment_antitone (by omega) (by omega : J+1≤j)) b).trans htail)).2
      simp only [extendedCost,extendedOpt,if_neg h]
      split
      next h =>
        obtain ⟨rfl,hn'⟩ := h
        exact hcut.trans (hmon 1 n (by omega) (by omega))
      next =>
        simpa [columnLoss_self P a b j 0 hj (hP 0)] using (hmon 0 n (by omega) (by omega))
  · intro j hj
    by_cases h : j≤J
    · simpa [extendedOpt,extendedUpper,h] using (hw j hj h).target_upper
    · simp [extendedOpt,extendedUpper,h,hz j (by omega),columnLoss_self P a b j 0 hj (hP 0)]
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
/-- Verify all natural-number comparisons required by one positive-anchor window.
    The upper bound for the target uses the same normalized primorial ratio. -/
def rowOK (t : PrimeTable) (a b D B K j tw upper : ℕ) (r : Window) : Bool :=
  decide (0 < r.costs.length ∧ r.lo ≤ r.opt ∧ r.opt ≤ r.hi ∧ r.hi ≤ K ∧ tw ≤ K) &&
  (if r.opt=0 then true else supportLeftOK (t.prime (r.opt-1)) a b j) &&
  supportRightOK (t.prime r.opt) a b j &&
  (List.range r.costs.length).all (fun i =>
    lowerOK D (r.cost B (r.lo+i)) (t.pair a b j r.opt (r.lo+i))) &&
  (if r.lo=0 then true else lowerOK D (B+1) (t.pair a b j r.opt (r.lo-1))) &&
  (if r.hi<K then lowerOK D (B+1) (t.pair a b j r.opt (r.hi+1)) else true) &&
  upperOK D upper (t.pair a b j r.opt tw)
theorem rowOK_sound {t : PrimeTable} {N a b D B K j tw upper : ℕ} {r : Window}
    (ht : t.valid N = true) (hk : K < t.ps.size) (hD : 0 < D) (hj : 0 < j)
    (h : rowOK t a b D B K j tw upper r = true) :
    CheckedWindow primorialByIndex primeAt a b B K j (lossBase D) r tw upper := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨shape, hl⟩, hr⟩, hin⟩, hleft⟩, hright⟩, hup⟩ := h
  obtain ⟨hne,hlo,ho,hi,htw⟩ := shape
  have hos : r.opt ≤ t.ps.size := by omega
  refine ⟨hne,hlo,ho,?_,?_,?_,?_,?_,?_⟩
  · intro hop
    have hh := supportLeftOK_sound _ a b j hj (by simpa [show r.opt ≠ 0 by omega] using hl)
    simpa only [t.prime_eq ht (by omega : r.opt-1 < t.ps.size)] using hh
  · have hh := supportRightOK_sound _ a b j hj hr
    simpa only [t.prime_eq ht (by omega : r.opt < t.ps.size)] using hh
  · intro n hnlo hnhi
    have hidx : n-r.lo < r.costs.length := by unfold Window.hi at hnhi; omega
    have hh := (List.all_eq_true.mp hin) (n-r.lo) (List.mem_range.mpr hidx)
    have he : r.lo+(n-r.lo) = n := by omega
    rw [he] at hh
    exact t.lower ht hD hj hos (by omega) hh
  · intro hpos
    exact t.lower ht hD hj hos (by omega) (by simpa [show r.lo ≠ 0 by omega] using hleft)
  · intro hless
    exact t.lower ht hD hj hos (by omega) (by simpa [hless] using hright)
  · exact t.upper ht hD hj hos (by omega) hup
/-- The final support point has optimum 0. An excluded width 1 cuts off all later columns. -/
def tailOK (t : PrimeTable) (a b D B j : ℕ) : Bool :=
  supportRightOK (t.prime 0) a b j && lowerOK D (B+1) (t.pair a b j 0 1)
theorem tailOK_sound {t : PrimeTable} {N a b D B j : ℕ} (ht : t.valid N = true)
    (hsize : 0 < t.ps.size) (hD : 0 < D) (hj : 0 < j) (h : tailOK t a b D B j = true) :
    increment j ^ b ≤ (primeAt 0 : ℚ)^a ∧
      lossBase D ^ (B+1) ≤ columnLoss primorialByIndex a b j 0 1 := by
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨by simpa only [t.prime_eq ht hsize] using supportRightOK_sound _ a b j hj hr,
    t.lower ht hD hj (by omega) (by omega) hc⟩
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
structure RowCertificate where
  window : Window
  targetWidth : ℕ
  upper : ℕ
/-- Check the positive-anchor rows in increasing exponent order and then check the terminal bound. -/
def allRowsOK (t : PrimeTable) (a b D B K : ℕ) (rs : List RowCertificate) : Bool :=
  rs.zipIdx.all (fun ⟨r,i⟩ => rowOK t a b D B K (i+1) r.targetWidth r.upper r.window) &&
  tailOK t a b D B (rs.length+1)
theorem allRowsOK_sound {t : PrimeTable} {N a b D B K : ℕ} {rs : List RowCertificate}
    (ht : t.valid N = true) (hk : K < t.ps.size) (hD : 0 < D) (h : allRowsOK t a b D B K rs = true) :
    (∀ i (hi : i < rs.length), CheckedWindow primorialByIndex primeAt a b B K (i+1)
      (lossBase D) rs[i].window rs[i].targetWidth rs[i].upper) ∧
    increment (rs.length+1)^b ≤ (primeAt 0 : ℚ)^a ∧
    lossBase D ^ (B+1) ≤ columnLoss primorialByIndex a b (rs.length+1) 0 1 := by
  obtain ⟨hrows,htail⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,tailOK_sound ht (by omega) hD (by omega) htail⟩
  intro i hi
  have hm : (rs[i],i) ∈ rs.zipIdx := by simp [List.mem_zipIdx_iff_getElem?,hi]
  exact rowOK_sound ht hk hD (by omega) ((List.all_eq_true.mp hrows) _ hm)
end HCNEnvelope
end

section
/-! Consecutive-prime support compression adapted from @drdedge's A133411 PR 121157.
The original file hardwires 12 primes and an input bound. We generate the
prime prefix to the length of the actual support instead. -/
namespace HCNStructure
noncomputable section
private def noGap (lo : ℕ) : List ℕ → Prop
  | [] => True
  | p :: t => (∀ q : Fin p, lo ≤ q.val → ¬ q.val.Prime) ∧ noGap (p+1) t
private lemma canon_bounds (cs xs : List ℕ) (lo : ℕ) (f : ℕ → ℕ)
    (hg : noGap lo cs) (ho : xs.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x.Prime ∧ 0 < f x) :
    weight cs (xs.map f) ≤ (xs.map fun x => x ^ f x).prod ∧
    (cs.length ≤ xs.length → cs.prod ≤ (xs.map fun x => x ^ f x).prod) := by
  induction cs generalizing xs lo with
  | nil =>
    have hpos : 0 < (xs.map fun x => x ^ f x).prod := by
      apply List.prod_pos
      intro z hz
      obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hz
      exact pow_pos (hx x hmem).2.1.pos _
    simp only [weight, List.zip_nil_left, List.map_nil, List.prod_nil, List.length_nil, Nat.zero_le, true_implies, and_self]
    exact hpos
  | cons p cs ih =>
    cases xs with
    | nil => simp [weight]
    | cons x xs =>
      obtain ⟨hgap, htail⟩ := hg
      obtain ⟨hl, hp, hf⟩ := hx x List.mem_cons_self
      have hpx : p ≤ x := by
        by_contra! hl'
        exact hgap ⟨x, hl'⟩ hl hp
      obtain ⟨hlt, hsorted⟩ := List.pairwise_cons.mp ho
      obtain ⟨hweight,hprod⟩ := ih xs (p+1) htail hsorted (by
        intro y hy
        obtain ⟨_,hpy,hfy⟩ := hx y (List.mem_cons_of_mem _ hy)
        exact ⟨by have := hlt y hy; omega, hpy,hfy⟩)
      constructor
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left hpx _) hweight
      · intro hlen
        have he : p ≤ x ^ f x := hpx.trans (Nat.le_self_pow hf.ne' x)
        exact Nat.mul_le_mul he (hprod (Nat.le_of_succ_le_succ hlen))
private theorem primeAt_next_le {i q : ℕ} (hq : q.Prime) (hlt : primeAt i < q) :
    primeAt (i+1) ≤ q := by
  have eq : primeAt (Nat.count Nat.Prime q)=q := Nat.nth_count hq
  rw [← eq] at hlt ⊢
  have hmono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact hmono.monotone (hmono.lt_iff_lt.mp hlt)
private theorem noGap_range (i k lo : ℕ)
    (hl : ∀ p, p.Prime → lo ≤ p → primeAt i ≤ p) :
    noGap lo ((List.range' i k).map primeAt) := by
  induction k generalizing i lo with
  | zero => trivial
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons, noGap]
    refine ⟨?_,?_⟩
    · intro q hq hprime
      exact (Nat.not_lt_of_ge (hl q hprime hq)) q.isLt
    · apply ih
      intro q hq hlow
      apply primeAt_next_le hq
      omega
private theorem weight_mapped' (cs : List ℕ) (f : ℕ → ℕ) :
    weight cs (cs.map f) = (cs.map fun x => x ^ f x).prod := by
  induction cs with
  | nil => rfl
  | cons p cs ih => simp [weight] at ih ⊢; exact Or.inl ih
theorem compress {n : ℕ} (hn : 0<n) :
    ∃ es : List ℕ, (∀ e ∈ es, 0<e) ∧ value es ≤ n ∧ count es=tau n := by
  let xs := n.primeFactors.sort (· ≤ ·)
  let f : ℕ → ℕ := n.factorization
  have hmem {p : ℕ} (hp : p ∈ xs) : p ∈ n.primeFactors := (Finset.mem_sort _).mp hp
  have hfac (p : ℕ) (hp : p ∈ xs) : 0 < f p :=
    (Nat.prime_of_mem_primeFactors (hmem hp)).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors (hmem hp))
  have hprod (g : ℕ → ℕ) : (xs.map g).prod = n.primeFactors.prod g :=
    ((n.primeFactors.sort_perm_toList (· ≤ ·)).map g).prod_eq.trans (Finset.prod_map_toList _ _)
  have heq := (hprod (fun p => p ^ f p)).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have gap : noGap 0 (primes xs.length) := by
    have h := noGap_range 0 xs.length 0 (fun p hp _ => by
      change Nat.nth Nat.Prime 0 ≤ p
      rw [Nat.nth_prime_zero_eq_two]
      exact hp.two_le)
    simpa [primes,List.range_eq_range'] using h
  have hw := (canon_bounds (primes xs.length) xs 0 f gap n.primeFactors.sortedLT_sort.pairwise
    (fun p hp => ⟨by omega,Nat.prime_of_mem_primeFactors (hmem hp),hfac p hp⟩)).1
  refine ⟨xs.map f,?_,?_,?_⟩
  · intro e he; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he; exact hfac _ hp
  · simpa only [value,List.length_map,heq] using hw
  · simpa only [count,List.map_map,tau,Nat.card_divisors hn.ne',Function.comp_def] using
      hprod (fun p => f p+1)
def place (e : ℕ) : List ℕ → List ℕ
  | [] => [e]
  | x::xs => if x ≤ e then e::x::xs else x::place e xs
def order : List ℕ → List ℕ
  | [] => []
  | x::xs => place x (order xs)
private theorem place_perm (e : ℕ) (xs : List ℕ) : (place e xs).Perm (e::xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≤ e
    · simp [place,h]
    · simpa [place,h] using (ih.cons x).trans (List.Perm.swap e x xs)
private theorem order_perm (xs : List ℕ) : (order xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (place_perm x _).trans (ih.cons _)
private theorem sorted_place (x : ℕ) {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·)) :
    (place x xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    obtain ⟨hy,ht⟩:=List.pairwise_cons.mp hs
    by_cases h : y ≤ x
    · simp only [place,if_pos h,List.pairwise_cons]
      exact ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl|hz; exact h; exact (hy _ hz).trans h,hy,ht⟩
    · simp only [place,if_neg h,List.pairwise_cons]
      refine ⟨?_,ih ht⟩
      intro z hz
      rcases List.mem_cons.mp ((place_perm x ys).mem_iff.mp hz) with rfl|hz
      · omega
      · exact hy _ hz
private theorem sorted_order (xs : List ℕ) : (order xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [order]
  | cons x xs ih => exact sorted_place x ih
private theorem swap_weight {p q a e : ℕ} (hpq : p ≤ q) (he : e ≤ a) :
    p^a*q^e ≤ p^e*q^a := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
  simp only [pow_add]
  calc
    _ = (p^e*q^e)*p^d := by ring
    _ ≤ (p^e*q^e)*q^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq _)
    _ = _ := by ring
private theorem place_weight (e : ℕ) (xs ps : List ℕ)
    (hs : ps.Pairwise (· ≤ ·)) (hl : (e::xs).length ≤ ps.length) :
    weight ps (place e xs) ≤ weight ps (e::xs) := by
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≤ e
    · simp [place,h]
    · cases ps with
      | nil => simp at hl
      | cons p ps =>
        cases ps with
        | nil => simp at hl
        | cons q qs =>
          obtain ⟨hhead,ht⟩:=List.pairwise_cons.mp hs
          have hih := ih (q::qs) ht (by simpa using hl)
          have hpq : p ≤ q := hhead q List.mem_cons_self
          calc
            weight (p::q::qs) (place e (x::xs)) =
                p^x * weight (q::qs) (place e xs) := by simp [weight,place,h]
            _ ≤ p^x * weight (q::qs) (e::xs) := Nat.mul_le_mul_left _ hih
            _ = (p^x*q^e)*weight qs xs := by simp [weight,mul_assoc]
            _ ≤ (p^e*q^x)*weight qs xs := Nat.mul_le_mul_right _ (swap_weight hpq (by omega))
            _ = weight (p::q::qs) (e::x::xs) := by simp [weight,mul_assoc]
private theorem order_weight (es ps : List ℕ) (hs : ps.Pairwise (· ≤ ·))
    (hl : es.length ≤ ps.length) : weight ps (order es) ≤ weight ps es := by
  induction es generalizing ps with
  | nil => rfl
  | cons e es ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have hil: es.length ≤ ps.length := by simpa using hl
      calc
        _ ≤ weight (p::ps) (e::order es) :=
          place_weight e (order es) (p::ps) hs (by simp [(order_perm es).length_eq,hil])
        _ = p^e * weight ps (order es) := rfl
        _ ≤ p^e * weight ps es := Nat.mul_le_mul_left _ (ih ps hs.tail hil)
        _ = _ := rfl
theorem compress_ordered {n : ℕ} (hn : 0<n) :
    ∃ es, Valid es ∧ value es ≤ n ∧ count es = tau n := by
  obtain ⟨es,he,hw,hc⟩ := compress hn
  have perm := order_perm es
  have ps : (primes es.length).Pairwise (· ≤ ·) := by
    rw [primes,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h =>
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) h).le)
  refine ⟨order es,⟨fun e hm => he e (perm.mem_iff.mp hm), sorted_order _⟩,?_,?_⟩
  · unfold value; rw [perm.length_eq]
    exact (order_weight es _ ps (by simp [primes])).trans hw
  · exact ((perm.map (·+1)).prod_eq).trans hc
theorem record_by_compression {n : ℕ} (hn : 0<n)
    (test : ∀ es, Valid es → value es < n → count es < tau n) : Record n := by
  refine ⟨hn,fun k hkn hk => ?_⟩
  obtain ⟨es,he,hw,hc⟩ := compress_ordered hk
  exact hc ▸ test es he (hw.trans_lt hkn)
end
end HCNStructure
end

section
namespace HCNEnvelope
open Finset HCNStructure
theorem pf_mono : Monotone primorialByIndex := fun _ _ h =>
  Nat.le_of_dvd (primorialByIndex_pos _) (primorialByIndex_dvd h)
theorem pf_length_le_value (es : List ℕ) (hv : Valid es) : primorialByIndex es.length ≤ value es := by
  let J := max 1 (es.headD 0)
  have h := Finset.single_le_prod' (s := range J)
    (f := fun i => primorialByIndex (col es (i+1))) (fun i _ => primorialByIndex_pos _) (a := 0)
    (mem_range.mpr (show 0<J by dsimp [J];omega))
  have hc : col es 1 = es.length := by
    unfold col
    rw [List.filter_eq_self.mpr (fun e he => by simp [show 1≤e from hv.1 e he])]
  rw [value_columns es J hv (by dsimp [J]; omega)]
  simpa [hc] using h
structure Anchor where
  a : ℕ
  b : ℕ
  D : ℕ
  B : ℕ
  K : ℕ
  W : ℕ
  T : ℕ
  target : List ℕ
  rows : List RowCertificate
  floors : Array ℕ
def Anchor.J (z : Anchor) := z.rows.length
def Anchor.row (z : Anchor) (j : ℕ) : RowCertificate :=
  z.rows[j-1]?.getD ⟨⟨0,0,[]⟩,0,0⟩
def Anchor.tab (z : Anchor) (j : ℕ) := (z.row j).window
def Anchor.upper (z : Anchor) (j : ℕ) := (z.row j).upper
def Anchor.F (z : Anchor) (n : ℕ) : ℕ := z.floors[n-(z.tab 1).lo]?.getD 0
def Anchor.scalarOK (z : Anchor) (t : PrimeTable) : Bool :=
  decide (z.a≠0 ∧ 0<z.D ∧ 0<z.J ∧ z.K<t.ps.size ∧ z.target.length ≤ z.K ∧
    z.target.headD 0 ≤ z.J ∧ z.W ≤ t.primorial z.K ∧ count z.target = z.T ∧
    widthMass t.primorial (col z.target) z.J = z.W ∧
    (∑ i ∈ range z.J, z.upper (i+1)) ≤ z.B) &&
  (List.range z.J).all (fun i => decide ((z.row (i+1)).targetWidth = col z.target (i+1))) &&
  (List.range (z.tab 1).costs.length).all (fun i =>
    let n := (z.tab 1).lo+i
    decide (n≤z.K ∧ z.W ≤ z.F n * t.primorial n))
/-- Only low-index primorials occur during terminal-compressed tree replay. This lets all
the anchor checkers share one short numeric prefix. -/
noncomputable def prefixOracle (small : Array ℕ) (n : ℕ) : ℕ :=
  if n<small.size then small[n]?.getD 0 else primorialByIndex n
theorem certified_record (t : PrimeTable) (N : ℕ) (small : Array ℕ) (z : Anchor)
    (ht : t.valid N = true)
    (hsmall : ∀ n, n<small.size → small[n]?.getD 0 = primorialByIndex n)
    (hv : Valid z.target)
    (hf : z.scalarOK t = true)
    (hr : allRowsOK t z.a z.b z.D z.B z.K z.rows = true)
    (hfast : accelerated z.W z.T z.B (prefixOracle small) z.F z.tab z.J 0 z.B 1 1 = true) :
    Record (value z.target) := by
  obtain ⟨hh,fl⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨sc,ce⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨ha,hD,hJ,hK,hKlen,hmax,hcap,hcount,hweight,hbudget⟩ := of_decide_eq_true sc
  have hW : value z.target = z.W := by
    rw [value_columns z.target z.J hv hmax,← hweight]
    apply Finset.prod_congr rfl
    intro i hi
    exact (t.primorial_eq ht (by have := col_le_length z.target (i+1); omega)).symm
  have hopt := allRowsOK_sound ht hK hD hr
  have rows : ∀ j, 0<j → j≤z.J → CheckedWindow primorialByIndex primeAt z.a z.b z.B z.K j
      (lossBase z.D) (z.tab j) (col z.target j) (z.upper j) := by
    intro j hj hjJ
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have hi : i<z.rows.length := by change i+1≤z.rows.length at hjJ;omega
    have roweq : z.row (i+1) = z.rows[i] := by simp [Anchor.row,hi]
    have tw := of_decide_eq_true (List.all_eq_true.mp ce i (List.mem_range.mpr hi))
    have arow := hopt.1 i hi
    simpa only [Anchor.tab,Anchor.upper,← roweq,tw] using arow
  have bounds := extend_lower_upper primorialByIndex primeAt z.a z.b z.B z.J z.K z.tab z.upper
    (col z.target) (lossBase z.D) primorialByIndex_pos primorialByIndex_succ primeAt_strict.monotone
    rows (fun j hj => col_zero_of_head_lt z.target hv (by omega)) hopt.2.1 hopt.2.2
  have monoP : prefixOracle small = primorialByIndex := by
    funext n
    by_cases hn : n<small.size
    · simpa [prefixOracle,hn] using hsmall n hn
    · simp [prefixOracle,hn]
  rw [monoP] at hfast
  have hcheck := accelerated_sound z.W z.T z.B primorialByIndex z.F z.tab z.J pf_mono
    (rows 1 (by decide) hJ).nonempty (fun n hlo hhi => by
      let i := n-(z.tab 1).lo
      have hi : i<(z.tab 1).costs.length := by dsimp [i];omega
      have hh' := of_decide_eq_true (List.all_eq_true.mp fl i (List.mem_range.mpr hi))
      have hn : (z.tab 1).lo+i=n := by dsimp [i];omega
      rw [hn] at hh'
      rw [← t.primorial_eq ht (by omega : n≤t.ps.size)]
      exact hh'.2) 0 z.B 1 1 hfast
  rw [← hW,← hcount] at hcheck
  apply record_by_compression (value_pos _)
  intro es he hlt
  have hbound : es.length≤z.K := by
    by_contra! hn
    have h1 := pf_mono (Nat.le_of_lt hn)
    have h2 := pf_length_le_value es he
    rw [t.primorial_eq ht hK.le,←hW] at hcap
    omega
  have hbase : 1<lossBase z.D := by
    unfold lossBase
    apply (one_lt_div (by exact_mod_cast hD)).mpr
    linarith
  have countpos (xs : List ℕ) : 0<count xs := by
    induction xs with
    | nil => decide
    | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos x) ih
  have positiveCount := countpos z.target
  have h := anchor_sound es z.target he hv z.a z.b z.B z.J z.K ha z.tab z.upper
    (lossBase z.D) hbase (fun j => (col_le_length es j).trans hbound) hmax hbudget
    primorialByIndex_pos positiveCount bounds.1 bounds.2 hcheck
  rw [tau_value]
  exact h.resolve_left (Nat.not_le.mpr hlt)
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
/-- All terminal thresholds are successive ceilings after dividing by the next prime.
The scalar checker independently verifies that every reconstructed threshold suffices. -/
def expandFloors (primes : PrimeTable) (lo len first : ℕ) : Array ℕ :=
  (((List.range (len-1)).scanl (fun last i =>
    let p := primes.prime (lo+i)
    (last + p - 1) / p) first).take len).toArray
def compactAnchor (primes : PrimeTable) (a b D B K T first : ℕ)
    (cols : List ℕ) (rows : List RowCertificate) : Anchor :=
  let last := (rows.head?.getD ⟨⟨0,0,[]⟩,0,0⟩).window
  ⟨a,b,D,B,K,(cols.map primes.primorial).prod,T,fromColumns cols,rows,
    expandFloors primes last.lo last.costs.length first⟩
end HCNEnvelope
end

section
namespace HCNAnchors
open HCNEnvelope HCNStructure
def smallPrefix : Array ℕ := #[1,2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130,7420738134810,304250263527210,13082761331670030,614889782588491410,32589158477190044730,1922760350154212639070,117288381359406970983270,7858321551080267055879090,557940830126698960967415390,40729680599249024150621323470,3217644767340672907899084554130,267064515689275851355624017992790,23768741896345550770650537601358310,2305567963945518424753102147331756070,232862364358497360900063316880507363070,23984823528925228172706521638692258396210,2566376117594999414479597815340071648394470,279734996817854936178276161872067809674997230,31610054640417607788145206291543662493274686990,4014476939333036189094441199026045136645885247730,525896479052627740771371797072411912900610967452630,72047817630210000485677936198920432067383702541010310,10014646650599190067509233131649940057366334653200433090,1492182350939279320058875736615841068547583863326864530410,225319534991831177328890236228992001350685163362356544091910,35375166993717494840635767087951744212057570647889977422429870,5766152219975951659023630035336134306565384015606066319856068810,962947420735983927056946215901134429196419130606213075415963491270,166589903787325219380851695350896256250980509594874862046961683989710,29819592777931214269172453467810429868925511217482600306406141434158090,5397346292805549782720214077673687806275517530364350655459511599582614290,1030893141925860008499560888835674370998623848299590975192766715520279329390,198962376391690981640415251545285153602734402721821058212203976095413910572270,39195588149163123383161804554421175259738677336198748467804183290796540382737190,7799922041683461553249199106329813876687996789903550945093032474868511536164700810,1645783550795210387735581011435590727981167322669649249414629852197255934130751870910,367009731827331916465034565550136732339800312955331782619462457039988073311157667212930,83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110,19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smallPrefix_checked : (List.range smallPrefix.size).all
    (fun n => decide (smallPrefix[n]?.getD 0 = certifiedTable.primorial n)) = true := by decide +kernel
theorem smallPrefix_eq (n : ℕ) (hn : n<smallPrefix.size) : smallPrefix[n]?.getD 0 = primorialByIndex n := by
  have hc := of_decide_eq_true (List.all_eq_true.mp smallPrefix_checked n (List.mem_range.mpr hn))
  rw [hc,certifiedTable.primorial_eq certifiedTable_valid]
  have hs : smallPrefix.size ≤ 1275 := by decide
  rw [certifiedTable_size]
  omega
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3 : List RowCertificate := [
  ⟨⟨1, 1, [0, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 3207]⟩, 1, 3208⟩]
set_option maxRecDepth 65536 in
theorem rowOK_3 : allRowsOK certifiedTable 665 1054 95 3208 2 rows_3 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3 : List ℕ := [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_3 := compactAnchor certifiedTable 665 1054 95 3208 2 3 2 columns_3 rows_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_3 : Record (value (fromColumns columns_3)) :=
  certified_record _ _ _ (pack_3) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_6 : List RowCertificate := [
  ⟨⟨3, 2, [0, 0]⟩, 2, 1⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1092]⟩, 1, 1093⟩]
set_option maxRecDepth 65536 in
theorem rowOK_6 : allRowsOK certifiedTable 643 1493 67 1094 3 rows_6 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_6 : List ℕ := [2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_6 := compactAnchor certifiedTable 643 1493 67 1094 3 8 4 columns_6 rows_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_6 : Record (value (fromColumns columns_6)) :=
  certified_record _ _ _ (pack_6) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_6 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_8 : List RowCertificate := [
  ⟨⟨3, 2, [0, 0]⟩, 2, 1⟩,
  ⟨⟨1, 1, [0, 6820]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1092]⟩, 1, 1093⟩,
  ⟨⟨0, 0, [0, 7596]⟩, 1, 7597⟩]
set_option maxRecDepth 65536 in
theorem rowOK_8 : allRowsOK certifiedTable 643 1493 67 8691 4 rows_8 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_8 : List ℕ := [2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_8 := compactAnchor certifiedTable 643 1493 67 8691 4 10 8 columns_8 rows_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_8 : Record (value (fromColumns columns_8)) :=
  certified_record _ _ _ (pack_8) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_8 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_14 : List RowCertificate := [
  ⟨⟨4, 3, [0, 0]⟩, 3, 1⟩,
  ⟨⟨2, 1, [1438, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 2418]⟩, 1, 2419⟩]
set_option maxRecDepth 65536 in
theorem rowOK_14 : allRowsOK certifiedTable 571 1603 63 2420 5 rows_14 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_14 : List ℕ := [3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_14 := compactAnchor certifiedTable 571 1603 63 2420 5 30 24 columns_14 rows_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_14 : Record (value (fromColumns columns_14)) :=
  certified_record _ _ _ (pack_14) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_14 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_21 : List RowCertificate := [
  ⟨⟨4, 4, [0, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1856]⟩, 1, 1857⟩]
set_option maxRecDepth 65536 in
theorem rowOK_21 : allRowsOK certifiedTable 838 2899 35 1857 6 rows_21 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_21 : List ℕ := [4,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_21 := compactAnchor certifiedTable 838 2899 35 1857 6 72 48 columns_21 rows_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_21 : Record (value (fromColumns columns_21)) :=
  certified_record _ _ _ (pack_21) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_21 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_23 : List RowCertificate := [
  ⟨⟨4, 4, [0, 0, 4969]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 6150]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 3075]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2344, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1856]⟩, 1, 1857⟩,
  ⟨⟨0, 0, [0, 4755]⟩, 1, 4756⟩]
set_option maxRecDepth 65536 in
theorem rowOK_23 : allRowsOK certifiedTable 838 2899 35 6613 6 rows_23 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_23 : List ℕ := [4,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_23 := compactAnchor certifiedTable 838 2899 35 6613 6 84 96 columns_23 rows_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_23 : Record (value (fromColumns columns_23)) :=
  certified_record _ _ _ (pack_23) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_23 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_37 : List RowCertificate := [
  ⟨⟨6, 4, [4569, 0, 0]⟩, 5, 1⟩,
  ⟨⟨2, 2, [0, 2982]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 931]⟩, 2, 932⟩,
  ⟨⟨1, 0, [3626, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 505]⟩, 1, 506⟩,
  ⟨⟨0, 0, [0, 3356]⟩, 1, 3357⟩]
set_option maxRecDepth 65536 in
theorem rowOK_37 : allRowsOK certifiedTable 227 840 120 4796 8 rows_37 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_37 : List ℕ := [5,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_37 := compactAnchor certifiedTable 227 840 120 4796 8 224 3168 columns_37 rows_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_37 : Record (value (fromColumns columns_37)) :=
  certified_record _ _ _ (pack_37) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_37 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_50 : List RowCertificate := [
  ⟨⟨6, 5, [4784, 0, 2101]⟩, 6, 0⟩,
  ⟨⟨2, 2, [0, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1111, 0]⟩, 2, 0⟩,
  ⟨⟨1, 0, [4943, 0, 5464]⟩, 1, 0⟩,
  ⟨⟨1, 0, [784, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 2085]⟩, 1, 2086⟩,
  ⟨⟨0, 0, [0, 4186]⟩, 1, 4187⟩,
  ⟨⟨0, 0, [0, 5791]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_50 : allRowsOK certifiedTable 359 1425 71 6273 9 rows_50 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_50 : List ℕ := [6,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_50 := compactAnchor certifiedTable 359 1425 71 6273 9 512 7488 columns_50 rows_50
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_50 : Record (value (fromColumns columns_50)) :=
  certified_record _ _ _ (pack_50) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_50 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_80 : List RowCertificate := [
  ⟨⟨8, 8, [0, 0]⟩, 8, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [92, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1982]⟩, 1, 1983⟩]
set_option maxRecDepth 65536 in
theorem rowOK_80 : allRowsOK certifiedTable 191 864 116 1983 11 rows_80 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_80 : List ℕ := [8,3,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_80 := compactAnchor certifiedTable 191 864 116 1983 11 3072 2880 columns_80 rows_80
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_80 : Record (value (fromColumns columns_80)) :=
  certified_record _ _ _ (pack_80) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_80 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_99 : List RowCertificate := [
  ⟨⟨9, 9, [0, 870]⟩, 9, 0⟩,
  ⟨⟨3, 3, [0, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 592]⟩, 2, 593⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [997, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1118]⟩, 1, 1119⟩]
set_option maxRecDepth 65536 in
theorem rowOK_99 : allRowsOK certifiedTable 503 2414 42 1712 12 rows_99 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_99 : List ℕ := [9,3,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_99 := compactAnchor certifiedTable 503 2414 42 1712 12 7680 8640 columns_99 rows_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_99 : Record (value (fromColumns columns_99)) :=
  certified_record _ _ _ (pack_99) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_99 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_107 : List RowCertificate := [
  ⟨⟨9, 9, [0, 0]⟩, 9, 0⟩,
  ⟨⟨4, 3, [508, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 311]⟩, 2, 312⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1188, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 948]⟩, 1, 949⟩]
set_option maxRecDepth 65536 in
theorem rowOK_107 : allRowsOK certifiedTable 514 2497 41 1261 13 rows_107 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_107 : List ℕ := [9,4,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_107 := compactAnchor certifiedTable 514 2497 41 1261 13 11520 60480 columns_107 rows_107
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_107 : Record (value (fromColumns columns_107)) :=
  certified_record _ _ _ (pack_107) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_107 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_109 : List RowCertificate := [
  ⟨⟨9, 9, [0, 0, 1422]⟩, 9, 0⟩,
  ⟨⟨4, 3, [508, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 311]⟩, 2, 312⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1188, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 948]⟩, 1, 949⟩,
  ⟨⟨0, 0, [0, 2580]⟩, 1, 2581⟩]
set_option maxRecDepth 65536 in
theorem rowOK_109 : allRowsOK certifiedTable 514 2497 41 3842 13 rows_109 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_109 : List ℕ := [9,4,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0]
def pack_109 := compactAnchor certifiedTable 514 2497 41 3842 13 12960 120960 columns_109 rows_109
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_109 : Record (value (fromColumns columns_109)) :=
  certified_record _ _ _ (pack_109) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_109 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_143 : List RowCertificate := [
  ⟨⟨12, 10, [3417, 0, 0, 1982]⟩, 11, 1⟩,
  ⟨⟨4, 3, [3212, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 2139]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1233, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2874]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2122, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [47, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1536]⟩, 1, 1537⟩,
  ⟨⟨0, 0, [0, 2786]⟩, 1, 2787⟩,
  ⟨⟨0, 0, [0, 3797]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_143 : allRowsOK certifiedTable 148 771 130 4325 15 rows_143 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_143 : List ℕ := [11,4,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0]
def pack_143 := compactAnchor certifiedTable 148 771 130 4325 15 57600 7499520 columns_143 rows_143
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_143 : Record (value (fromColumns columns_143)) :=
  certified_record _ _ _ (pack_143) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_143 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_166 : List RowCertificate := [
  ⟨⟨13, 11, [1959, 0, 0, 909, 3516]⟩, 12, 1⟩,
  ⟨⟨4, 3, [4321, 0, 4306]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 1301]⟩, 3, 1302⟩,
  ⟨⟨2, 1, [1849, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2325]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2533, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [424, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1185]⟩, 1, 1186⟩,
  ⟨⟨0, 0, [0, 2456]⟩, 1, 2457⟩,
  ⟨⟨0, 0, [0, 3483]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4332]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_166 : allRowsOK certifiedTable 523 2802 36 4946 16 rows_166 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_166 : List ℕ := [12,4,3,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0]
def pack_166 := compactAnchor certifiedTable 523 2802 36 4946 16 153600 44755200 columns_166 rows_166
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_166 : Record (value (fromColumns columns_166)) :=
  certified_record _ _ _ (pack_166) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_166 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_221 : List RowCertificate := [
  ⟨⟨16, 14, [2139, 0, 0, 1909, 4412]⟩, 15, 1⟩,
  ⟨⟨4, 4, [0, 1343]⟩, 4, 0⟩,
  ⟨⟨3, 2, [683, 0]⟩, 3, 0⟩,
  ⟨⟨2, 1, [3196, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 966]⟩, 1, 0⟩,
  ⟨⟨1, 0, [3379, 0, 3839]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1276, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 329]⟩, 1, 330⟩,
  ⟨⟨0, 0, [0, 1596]⟩, 1, 1597⟩,
  ⟨⟨0, 0, [0, 2621]⟩, 1, 2622⟩,
  ⟨⟨0, 0, [0, 3467]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4178]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_221 : allRowsOK certifiedTable 419 2400 42 4550 19 rows_221 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_221 : List ℕ := [15,4,3,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_221 := compactAnchor certifiedTable 419 2400 42 4550 19 1351680 113702400 columns_221 rows_221
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_221 : Record (value (fromColumns columns_221)) :=
  certified_record _ _ _ (pack_221) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_221 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_253 : List RowCertificate := [
  ⟨⟨17, 15, [1890, 27, 0, 543, 2692]⟩, 16, 28⟩,
  ⟨⟨4, 4, [0, 201, 3262]⟩, 5, 202⟩,
  ⟨⟨3, 2, [1430, 0]⟩, 3, 0⟩,
  ⟨⟨2, 1, [3673, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 439]⟩, 1, 0⟩,
  ⟨⟨1, 0, [3663, 0, 3277]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1586, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [0, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1251]⟩, 1, 1252⟩,
  ⟨⟨0, 0, [0, 2264]⟩, 1, 2265⟩,
  ⟨⟨0, 0, [0, 3100]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_253 : allRowsOK certifiedTable 113 665 151 3747 21 rows_253 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_253 : List ℕ := [16,5,3,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_253 := compactAnchor certifiedTable 113 665 151 3747 21 4055040 1410393600 columns_253 rows_253
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_253 : Record (value (fromColumns columns_253)) :=
  certified_record _ _ _ (pack_253) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_253 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_304 : List RowCertificate := [
  ⟨⟨19, 17, [1583, 0, 0, 978, 2426]⟩, 18, 1⟩,
  ⟨⟨5, 4, [1041, 0, 1778]⟩, 5, 0⟩,
  ⟨⟨3, 2, [2289, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [124, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2759]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1972, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [360, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 911]⟩, 1, 912⟩,
  ⟨⟨0, 0, [0, 1940]⟩, 1, 1941⟩,
  ⟨⟨0, 0, [0, 2790]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_304 : allRowsOK certifiedTable 348 2111 48 2854 23 rows_304 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_304 : List ℕ := [18,5,3,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_304 := compactAnchor certifiedTable 348 2111 48 2854 23 19464192 4869849600 columns_304 rows_304
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_304 : Record (value (fromColumns columns_304)) :=
  certified_record _ _ _ (pack_304) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_304 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_357 : List RowCertificate := [
  ⟨⟨21, 18, [1859, 454, 0, 0, 1293, 3394]⟩, 20, 1⟩,
  ⟨⟨5, 4, [1831, 0, 903]⟩, 5, 0⟩,
  ⟨⟨3, 2, [2803, 0, 2704]⟩, 3, 0⟩,
  ⟨⟨2, 1, [4626, 0, 3736]⟩, 2, 0⟩,
  ⟨⟨2, 1, [489, 0]⟩, 2, 0⟩,
  ⟨⟨1, 0, [4273, 0, 2364]⟩, 2, 2365⟩,
  ⟨⟨1, 0, [2183, 0, 4454]⟩, 1, 0⟩,
  ⟨⟨1, 0, [587, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 670]⟩, 1, 671⟩,
  ⟨⟨0, 0, [0, 1689]⟩, 1, 1690⟩,
  ⟨⟨0, 0, [0, 2530]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3236]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3838]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4356]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_357 : allRowsOK certifiedTable 295 1826 55 4727 25 rows_357 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_357 : List ℕ := [20,5,3,2,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_357 := compactAnchor certifiedTable 295 1826 55 4727 25 90832896 1139305305600 columns_357 rows_357
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_357 : Record (value (fromColumns columns_357)) :=
  certified_record _ _ _ (pack_357) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_357 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_398 : List RowCertificate := [
  ⟨⟨22, 19, [3816, 1805, 252, 0, 560, 2269]⟩, 21, 253⟩,
  ⟨⟨5, 4, [2749, 0, 0]⟩, 6, 1⟩,
  ⟨⟨3, 2, [3463, 0, 2074]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 3256]⟩, 2, 0⟩,
  ⟨⟨2, 1, [901, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2032]⟩, 2, 2033⟩,
  ⟨⟨1, 0, [2494, 0, 4179]⟩, 1, 0⟩,
  ⟨⟨1, 0, [854, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 438]⟩, 1, 439⟩,
  ⟨⟨0, 0, [0, 1485]⟩, 1, 1486⟩,
  ⟨⟨0, 0, [0, 2349]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3074]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3692]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_398 : allRowsOK certifiedTable 451 2853 36 4212 26 rows_398 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_398 : List ℕ := [21,6,3,2,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_398 := compactAnchor certifiedTable 451 2853 36 4212 26 272498688 16137324403200 columns_398 rows_398
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_398 : Record (value (fromColumns columns_398)) :=
  certified_record _ _ _ (pack_398) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_398 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_485 : List RowCertificate := [
  ⟨⟨25, 22, [3670, 1306, 0, 0, 611, 1520, 3006]⟩, 24, 1⟩,
  ⟨⟨6, 5, [1684, 0, 2381]⟩, 6, 0⟩,
  ⟨⟨3, 3, [0, 715]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 2071]⟩, 3, 2072⟩,
  ⟨⟨2, 1, [1587, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1231]⟩, 2, 1232⟩,
  ⟨⟨1, 0, [2852, 0, 3293]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1276, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [33, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 971]⟩, 1, 972⟩,
  ⟨⟨0, 0, [0, 1801]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2498]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3092]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3604]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4049]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_485 : allRowsOK certifiedTable 5 33 3031 4277 30 rows_485 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_485 : List ℕ := [24,6,3,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_485 := compactAnchor certifiedTable 5 33 3031 4277 30 2724986880 114997506624000 columns_485 rows_485
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_485 : Record (value (fromColumns columns_485)) :=
  certified_record _ _ _ (pack_485) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_485 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_584 : List RowCertificate := [
  ⟨⟨28, 25, [2131, 1036, 234, 0, 42, 622, 2944]⟩, 27, 235⟩,
  ⟨⟨6, 5, [2650, 0, 1351]⟩, 6, 0⟩,
  ⟨⟨4, 3, [0, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 1492]⟩, 3, 1493⟩,
  ⟨⟨2, 1, [2008, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 834]⟩, 2, 835⟩,
  ⟨⟨1, 0, [3133, 0, 2914]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1544, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [291, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 722]⟩, 1, 723⟩,
  ⟨⟨0, 0, [0, 1560]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2263]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2862]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_584 : allRowsOK certifiedTable 195 1319 76 3286 33 rows_584 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_584 : List ℕ := [27,6,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_584 := compactAnchor certifiedTable 195 1319 76 3286 33 29066526720 1133644704192000 columns_584 rows_584
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_584 : Record (value (fromColumns columns_584)) :=
  certified_record _ _ _ (pack_584) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_584 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_704 : List RowCertificate := [
  ⟨⟨30, 30, [0, 0, 447]⟩, 30, 0⟩,
  ⟨⟨7, 6, [6, 0]⟩, 7, 0⟩,
  ⟨⟨4, 3, [933, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 721]⟩, 3, 722⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 307]⟩, 2, 308⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [623, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 390]⟩, 1, 391⟩,
  ⟨⟨0, 0, [0, 1228]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_704 : allRowsOK certifiedTable 265 1852 54 1421 36 rows_704 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_704 : List ℕ := [30,7,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_704 := compactAnchor certifiedTable 265 1852 54 1421 36 348798320640 1852538688000 columns_704 rows_704
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_704 : Record (value (fromColumns columns_704)) :=
  certified_record _ _ _ (pack_704) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_704 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_793 : List RowCertificate := [
  ⟨⟨34, 31, [1046, 205, 0, 0, 985]⟩, 32, 206⟩,
  ⟨⟨7, 6, [755, 0, 822]⟩, 8, 823⟩,
  ⟨⟨4, 3, [1448, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 296]⟩, 3, 297⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 17]⟩, 2, 18⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [807, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 207]⟩, 1, 208⟩,
  ⟨⟨0, 0, [0, 1045]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_793 : allRowsOK certifiedTable 227 1616 62 1552 39 rows_793 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_793 : List ℕ := [32,8,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
def pack_793 := compactAnchor certifiedTable 227 1616 62 1552 39 2092789923840 4610968794432000 columns_793 rows_793
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_793 : Record (value (fromColumns columns_793)) :=
  certified_record _ _ _ (pack_793) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_793 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_943 : List RowCertificate := [
  ⟨⟨36, 35, [543, 0, 0, 522]⟩, 36, 0⟩,
  ⟨⟨8, 7, [185, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [255, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [360, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [29, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 814]⟩, 1, 815⟩]
set_option maxRecDepth 65536 in
theorem rowOK_943 : allRowsOK certifiedTable 353 2575 39 815 43 rows_943 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_943 : List ℕ := [36,8,4,3,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0]
def pack_943 := compactAnchor certifiedTable 353 2575 39 815 43 36528696852480 10629866991744000 columns_943 rows_943
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_943 : Record (value (fromColumns columns_943)) :=
  certified_record _ _ _ (pack_943) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_943 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_949 : List RowCertificate := [
  ⟨⟨36, 34, [1272, 543, 0, 0, 522, 1383]⟩, 36, 0⟩,
  ⟨⟨8, 6, [1920, 185, 0]⟩, 8, 0⟩,
  ⟨⟨4, 3, [2127, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [255, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [360, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1736]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2314, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1051, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [29, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 814]⟩, 1, 815⟩,
  ⟨⟨0, 0, [0, 1523]⟩, 1, 1524⟩,
  ⟨⟨0, 0, [0, 2127]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_949 : allRowsOK certifiedTable 353 2575 39 2339 43 rows_949 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_949 : List ℕ := [36,8,4,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0]
def pack_949 := compactAnchor certifiedTable 353 2575 39 2339 43 39572754923520 3167700363539712000 columns_949 rows_949
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_949 : Record (value (fromColumns columns_949)) :=
  certified_record _ _ _ (pack_949) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_949 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_1192 : List RowCertificate := [
  ⟨⟨42, 40, [1604, 727, 0, 0, 140, 559, 1114, 2461]⟩, 42, 0⟩,
  ⟨⟨8, 7, [1730, 0, 853]⟩, 9, 854⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1101, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [939, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1173]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1422, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [393, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 457]⟩, 1, 458⟩,
  ⟨⟨0, 0, [0, 1171]⟩, 1, 1172⟩,
  ⟨⟨0, 0, [0, 1779]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2304]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_1192 : allRowsOK certifiedTable 381 2887 35 2484 49 rows_1192 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_1192 : List ℕ := [42,9,4,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0]
def pack_1192 := compactAnchor certifiedTable 381 2887 35 2484 49 3798984472657920 104915660864990976000 columns_1192 rows_1192
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_1192 : Record (value (fromColumns columns_1192)) :=
  certified_record _ _ _ (pack_1192) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_1192 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_1197 : List RowCertificate := [
  ⟨⟨42, 39, [2943, 1604, 727, 0, 0, 140, 559, 1114, 2461]⟩, 42, 0⟩,
  ⟨⟨8, 7, [1730, 0, 853]⟩, 9, 854⟩,
  ⟨⟨4, 3, [3164, 0, 2948]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1101, 0, 3449]⟩, 3, 0⟩,
  ⟨⟨2, 1, [3826, 0, 3082]⟩, 2, 0⟩,
  ⟨⟨2, 1, [939, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1173]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2696, 0, 2787]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1422, 0, 4060]⟩, 1, 0⟩,
  ⟨⟨1, 0, [393, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 457]⟩, 1, 458⟩,
  ⟨⟨0, 0, [0, 1171]⟩, 1, 1172⟩,
  ⟨⟨0, 0, [0, 1779]⟩, 1, 1780⟩,
  ⟨⟨0, 0, [0, 2304]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2760]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3161]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3516]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3833]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4117]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_1197 : allRowsOK certifiedTable 381 2887 35 4264 49 rows_1197 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_1197 : List ℕ := [42,9,4,3,2,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_1197 := compactAnchor certifiedTable 381 2887 35 4264 49 4091214047477760 36300818659286877696000 columns_1197 rows_1197
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_1197 : Record (value (fromColumns columns_1197)) :=
  certified_record _ _ _ (pack_1197) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_1197 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_1609 : List RowCertificate := [
  ⟨⟨53, 47, [3011, 1998, 1216, 549, 108, 0, 0, 530, 1370, 2510, 3946]⟩, 52, 1⟩,
  ⟨⟨9, 7, [4398, 952, 0, 2074]⟩, 9, 0⟩,
  ⟨⟨4, 3, [4315, 0, 1586]⟩, 4, 0⟩,
  ⟨⟨3, 2, [2040, 0, 2353]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 2177]⟩, 3, 2178⟩,
  ⟨⟨2, 1, [1582, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 548]⟩, 1, 0⟩,
  ⟨⟨1, 0, [3118, 0, 2175]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1835, 0, 3459]⟩, 1, 0⟩,
  ⟨⟨1, 0, [796, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 60]⟩, 1, 61⟩,
  ⟨⟨0, 0, [0, 780]⟩, 1, 781⟩,
  ⟨⟨0, 0, [0, 1393]⟩, 1, 1394⟩,
  ⟨⟨0, 0, [0, 1922]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2382]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2786]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3145]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3464]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3751]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4009]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4244]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_1609 : allRowsOK certifiedTable 287 2271 45 4415 59 rows_1609 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_1609 : List ℕ := [52,9,4,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_1609 := compactAnchor certifiedTable 287 2271 45 4415 59 5027283821540671488 20903968356678846817297920000 columns_1609 rows_1609
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_1609 : Record (value (fromColumns columns_1609)) :=
  certified_record _ _ _ (pack_1609) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_1609 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2082 : List RowCertificate := [
  ⟨⟨62, 58, [2794, 1808, 1001, 283, 0, 301, 764, 1307, 2009, 3252]⟩, 61, 284⟩,
  ⟨⟨9, 8, [2509, 0, 392, 1620]⟩, 10, 393⟩,
  ⟨⟨4, 4, [0, 388, 2867]⟩, 4, 0⟩,
  ⟨⟨3, 2, [2834, 0, 1377]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1369]⟩, 3, 1370⟩,
  ⟨⟨2, 1, [2123, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [0, 0]⟩, 1, 1⟩,
  ⟨⟨1, 0, [3453, 0, 1621]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2174, 0, 2901]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1139, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [284, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 433]⟩, 1, 434⟩,
  ⟨⟨0, 0, [0, 1044]⟩, 1, 1045⟩,
  ⟨⟨0, 0, [0, 1571]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2030]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2433]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2790]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3108]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3394]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_2082 : allRowsOK certifiedTable 343 2822 36 3527 69 rows_2082 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2082 : List ℕ := [61,10,4,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_2082 := compactAnchor certifiedTable 343 2822 36 3527 69 3860953974943235702784 20686129404919694876160000 columns_2082 rows_2082
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_2082 : Record (value (fromColumns columns_2082)) :=
  certified_record _ _ _ (pack_2082) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2082 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2444 : List RowCertificate := [
  ⟨⟨67, 62, [2842, 1938, 1190, 518, 0, 0, 215, 782, 1418, 2190]⟩, 66, 1⟩,
  ⟨⟨10, 9, [320, 0, 479]⟩, 11, 480⟩,
  ⟨⟨5, 4, [122, 0, 1883]⟩, 4, 123⟩,
  ⟨⟨3, 3, [0, 936]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 999]⟩, 3, 1000⟩,
  ⟨⟨2, 1, [2301, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [229, 0]⟩, 1, 230⟩,
  ⟨⟨1, 1, [0, 1352]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2266, 0, 2601]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1256, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [422, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 277]⟩, 1, 278⟩,
  ⟨⟨0, 0, [0, 874]⟩, 1, 875⟩,
  ⟨⟨0, 0, [0, 1388]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1835]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2229]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2577]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2888]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_2444 : allRowsOK certifiedTable 116 971 103 2987 74 rows_2444 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2444 : List ℕ := [66,11,4,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_2444 := compactAnchor certifiedTable 116 971 103 2987 74 185325790797275313733632 275785082319587700269329920000 columns_2444 rows_2444
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_2444 : Record (value (fromColumns columns_2444)) :=
  certified_record _ _ _ (pack_2444) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2444 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2624 : List RowCertificate := [
  ⟨⟨69, 65, [2040, 935, 357, 0, 0, 70, 279, 695, 1380, 2263]⟩, 68, 1⟩,
  ⟨⟨10, 9, [664, 0, 150]⟩, 11, 151⟩,
  ⟨⟨5, 4, [364, 0, 1678]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 768]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 866]⟩, 3, 867⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [345, 0]⟩, 1, 346⟩,
  ⟨⟨1, 1, [0, 1279]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2396, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1359, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [502, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 216]⟩, 1, 217⟩,
  ⟨⟨0, 0, [0, 828]⟩, 1, 829⟩,
  ⟨⟨0, 0, [0, 1356]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1815]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2219]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_2624 : allRowsOK certifiedTable 335 2827 36 2411 77 rows_2624 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2624 : List ℕ := [68,11,5,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_2624 := compactAnchor certifiedTable 335 2827 36 2411 77 988404217585468339912704 11323436487690762491696640000 columns_2624 rows_2624
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_2624 : Record (value (fromColumns columns_2624)) :=
  certified_record _ _ _ (pack_2624) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2624 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2982 : List RowCertificate := [
  ⟨⟨73, 70, [1310, 651, 193, 0, 0, 190, 507, 1010]⟩, 73, 0⟩,
  ⟨⟨11, 10, [357, 0]⟩, 11, 0⟩,
  ⟨⟨5, 4, [715, 0, 1283]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 473]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 620]⟩, 3, 621⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [504, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1105]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1448, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [600, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 111]⟩, 1, 112⟩,
  ⟨⟨0, 0, [0, 718]⟩, 1, 719⟩,
  ⟨⟨0, 0, [0, 1241]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_2982 : allRowsOK certifiedTable 337 2879 35 1452 82 rows_2982 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2982 : List ℕ := [73,11,5,3,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_2982 := compactAnchor certifiedTable 337 2879 35 1452 82 36147354243125699288236032 44680452686320693705182720000 columns_2982 rows_2982
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_2982 : Record (value (fromColumns columns_2982)) :=
  certified_record _ _ _ (pack_2982) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2982 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3338 : List RowCertificate := [
  ⟨⟨78, 74, [1705, 1031, 482, 119, 0, 0, 236, 760, 1342]⟩, 78, 0⟩,
  ⟨⟨11, 10, [863, 0, 1250]⟩, 11, 0⟩,
  ⟨⟨5, 4, [1073, 0, 922]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 194]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 392]⟩, 3, 393⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [670, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 956]⟩, 2, 957⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1565, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [708, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 11]⟩, 1, 12⟩,
  ⟨⟨0, 0, [0, 624]⟩, 1, 625⟩,
  ⟨⟨0, 0, [0, 1153]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1613]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_3338 : allRowsOK certifiedTable 295 2551 40 1987 87 rows_3338 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3338 : List ℕ := [78,11,5,3,3,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_3338 := compactAnchor certifiedTable 295 2551 40 1987 87 1301304752752525174376497152 64607315064616404111132541440000 columns_3338 rows_3338
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_3338 : Record (value (fromColumns columns_3338)) :=
  certified_record _ _ _ (pack_3338) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3338 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3571 : List RowCertificate := [
  ⟨⟨82, 78, [980, 401, 56, 0, 0, 279, 613, 1112]⟩, 81, 1⟩,
  ⟨⟨11, 10, [1199, 0, 907]⟩, 11, 0⟩,
  ⟨⟨5, 4, [1310, 0, 678]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 7]⟩, 4, 8⟩,
  ⟨⟨2, 2, [0, 238]⟩, 3, 239⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [779, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 855]⟩, 2, 856⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1639, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [778, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [55, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 560]⟩, 1, 561⟩,
  ⟨⟨0, 0, [0, 1091]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1554]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_3571 : allRowsOK certifiedTable 294 2563 40 1665 90 rows_3571 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3571 : List ℕ := [81,11,5,4,3,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_3571 := compactAnchor certifiedTable 294 2563 40 1665 90 13013047527525251743764971520 1386383384110871361672737280000 columns_3571 rows_3571
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_3571 : Record (value (fromColumns columns_3571)) :=
  certified_record _ _ _ (pack_3571) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3571 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3970 : List RowCertificate := [
  ⟨⟨87, 83, [1369, 817, 424, 134, 0, 68, 237, 455, 772, 1382]⟩, 86, 135⟩,
  ⟨⟨11, 11, [0, 364]⟩, 12, 365⟩,
  ⟨⟨5, 4, [1628, 0, 292]⟩, 5, 0⟩,
  ⟨⟨4, 3, [274, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 0]⟩, 3, 1⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [921, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 677]⟩, 2, 678⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [861, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [154, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 448]⟩, 1, 449⟩,
  ⟨⟨0, 0, [0, 967]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1419]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_3970 : allRowsOK certifiedTable 284 2507 40 1628 95 rows_3970 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3970 : List ℕ := [86,12,5,4,3,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0]
def pack_3970 := compactAnchor certifiedTable 284 2507 40 1628 95 624626281321212083700718632960 62857847933994209692438402560000 columns_3970 rows_3970
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_3970 : Record (value (fromColumns columns_3970)) :=
  certified_record _ _ _ (pack_3970) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3970 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_4337 : List RowCertificate := [
  ⟨⟨92, 87, [1662, 1122, 682, 291, 0, 0, 190, 474, 943, 1505]⟩, 91, 1⟩,
  ⟨⟨11, 11, [0, 7, 1195]⟩, 12, 8⟩,
  ⟨⟨5, 5, [0, 39]⟩, 5, 0⟩,
  ⟨⟨4, 3, [470, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [160, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1037, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 573]⟩, 2, 574⟩,
  ⟨⟨1, 1, [0, 1843]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1786, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [937, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [224, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 382]⟩, 1, 383⟩,
  ⟨⟨0, 0, [0, 905]⟩, 1, 906⟩,
  ⟨⟨0, 0, [0, 1361]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1761]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_4337 : allRowsOK certifiedTable 333 2965 34 1872 100 rows_4337 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_4337 : List ℕ := [91,12,5,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_4337 := compactAnchor certifiedTable 333 2965 34 1872 100 21415758216727271441167495987200 68006176438333308841065141181440000 columns_4337 rows_4337
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_4337 : Record (value (fromColumns columns_4337)) :=
  certified_record _ _ _ (pack_4337) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_4337 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_4814 : List RowCertificate := [
  ⟨⟨97, 94, [1142, 657, 261, 0, 0, 43, 466, 1014]⟩, 97, 0⟩,
  ⟨⟨12, 11, [544, 0, 609]⟩, 12, 0⟩,
  ⟨⟨6, 5, [353, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [764, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [405, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1197, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 400]⟩, 2, 401⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1035, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [328, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 273]⟩, 1, 274⟩,
  ⟨⟨0, 0, [0, 792]⟩, 1, 793⟩,
  ⟨⟨0, 0, [0, 1244]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_4814 : allRowsOK certifiedTable 199 1796 56 1468 107 rows_4814 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_4814 : List ℕ := [97,12,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_4814 := compactAnchor certifiedTable 199 1796 56 1468 107 1827478034494060496312959657574400 2479493797035382036845751495680000 columns_4814 rows_4814
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_4814 : Record (value (fromColumns columns_4814)) :=
  certified_record _ _ _ (pack_4814) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_4814 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_4992 : List RowCertificate := [
  ⟨⟨100, 96, [1504, 812, 384, 0, 0, 125, 455, 908, 1480]⟩, 99, 1⟩,
  ⟨⟨12, 11, [800, 0, 364, 1270]⟩, 13, 365⟩,
  ⟨⟨6, 5, [534, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [909, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [521, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1291, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 331]⟩, 2, 332⟩,
  ⟨⟨1, 1, [0, 1611]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1099, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [381, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 230]⟩, 1, 231⟩,
  ⟨⟨0, 0, [0, 757]⟩, 1, 758⟩,
  ⟨⟨0, 0, [0, 1216]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1620]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_4992 : allRowsOK certifiedTable 239 2170 47 1687 109 rows_4992 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_4992 : List ℕ := [99,13,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_4992 := compactAnchor certifiedTable 239 2170 47 1687 109 10964868206964362977877757945446400 110361543126815348969826241336320000 columns_4992 rows_4992
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_4992 : Record (value (fromColumns columns_4992)) :=
  certified_record _ _ _ (pack_4992) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_4992 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_5236 : List RowCertificate := [
  ⟨⟨103, 99, [1355, 794, 355, 117, 0, 0, 39, 194, 541, 1000, 1572]⟩, 102, 118⟩,
  ⟨⟨12, 11, [1113, 0, 29, 588]⟩, 14, 589⟩,
  ⟨⟨6, 5, [756, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1072, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [659, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1374, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 229]⟩, 2, 230⟩,
  ⟨⟨1, 1, [0, 1495]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1148, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [438, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 165]⟩, 1, 166⟩,
  ⟨⟨0, 0, [0, 686]⟩, 1, 687⟩,
  ⟨⟨0, 0, [0, 1140]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1539]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_5236 : allRowsOK certifiedTable 197 1803 56 1790 113 rows_5236 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_5236 : List ℕ := [102,14,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_5236 := compactAnchor certifiedTable 197 1803 56 1790 113 131578418483572355734533095345356800 5639866344547112413626362156805120000 columns_5236 rows_5236
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_5236 : Record (value (fromColumns columns_5236)) :=
  certified_record _ _ _ (pack_5236) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_5236 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_5878 : List RowCertificate := [
  ⟨⟨112, 106, [1847, 1299, 864, 539, 250, 71, 0, 0, 35, 282, 701, 1155, 1677]⟩, 111, 72⟩,
  ⟨⟨13, 12, [491, 0, 31, 1040]⟩, 15, 1041⟩,
  ⟨⟨6, 5, [1116, 0, 1830]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1344, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [884, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1528, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 75]⟩, 2, 76⟩,
  ⟨⟨1, 1, [0, 1340]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1245, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [535, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 68]⟩, 1, 69⟩,
  ⟨⟨0, 0, [0, 589]⟩, 1, 590⟩,
  ⟨⟨0, 0, [0, 1042]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1441]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1794]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_5878 : allRowsOK certifiedTable 301 2790 36 1848 122 rows_5878 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_5878 : List ℕ := [111,15,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_5878 := compactAnchor certifiedTable 301 2790 36 1848 122 101052225395383569204121417225234022400 122323433683010567710519289626182400250880000 columns_5878 rows_5878
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_5878 : Record (value (fromColumns columns_5878)) :=
  certified_record _ _ _ (pack_5878) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_5878 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_6661 : List RowCertificate := [
  ⟨⟨126, 120, [1888, 1253, 812, 436, 155, 0, 0, 122, 396, 790, 1272, 1843]⟩, 124, 156⟩,
  ⟨⟨14, 12, [2065, 775, 0, 185, 1669]⟩, 16, 1670⟩,
  ⟨⟨6, 5, [1670, 0, 1228]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1767, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1233, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1644]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1769, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [160, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1108]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2246, 0, 2135]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1398, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [686, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [80, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 442]⟩, 1, 443⟩,
  ⟨⟨0, 0, [0, 897]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1297]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1651]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1967]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2250]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_6661 : allRowsOK certifiedTable 214 2023 50 2269 136 rows_6661 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_6661 : List ℕ := [124,16,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_6661 := compactAnchor certifiedTable 214 2023 50 2269 136 1241729745658473298380243974863675667251200 17531886445234035833544970585868416189440000 columns_6661 rows_6661
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_6661 : Record (value (fromColumns columns_6661)) :=
  certified_record _ _ _ (pack_6661) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_6661 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_7060 : List RowCertificate := [
  ⟨⟨131, 123, [3574, 2676, 1903, 1283, 784, 434, 201, 57, 0, 0, 114, 313, 568, 935, 1356, 1970, 2718, 3625]⟩, 131, 0⟩,
  ⟨⟨15, 12, [2943, 1307, 179, 0, 1100, 3345]⟩, 16, 1101⟩,
  ⟨⟨6, 5, [1905, 0, 954, 3094]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1942, 0, 2875]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1379, 0, 2207]⟩, 4, 2208⟩,
  ⟨⟨2, 2, [0, 1484]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1864, 0, 3580]⟩, 2, 0⟩,
  ⟨⟨2, 1, [263, 0]⟩, 2, 0⟩,
  ⟨⟨1, 0, [3322, 0, 999]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2300, 0, 2021]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1457, 0, 2864]⟩, 1, 0⟩,
  ⟨⟨1, 0, [748, 0, 3573]⟩, 1, 0⟩,
  ⟨⟨1, 0, [145, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 374]⟩, 1, 375⟩,
  ⟨⟨0, 0, [0, 827]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1225]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1577]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1892]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2174]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2428]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2659]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2869]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3061]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3238]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3401]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3551]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_7060 : allRowsOK certifiedTable 309 2947 34 3684 143 rows_7060 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_7060 : List ℕ := [131,16,6,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_7060 := compactAnchor certifiedTable 309 2947 34 3684 143 190729688933141498631205474539060582489784320 39625568998476803382740195050213541738451541268843520000 columns_7060 rows_7060
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_7060 : Record (value (fromColumns columns_7060)) :=
  certified_record _ _ _ (pack_7060) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_7060 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_8055 : List RowCertificate := [
  ⟨⟨149, 140, [3070, 2420, 1899, 1403, 957, 537, 242, 121, 48, 0, 0, 168, 384, 624, 911, 1431, 1997, 2655, 3426]⟩, 148, 49⟩,
  ⟨⟨15, 13, [3114, 1092, 0, 164, 1450, 3084]⟩, 17, 1451⟩,
  ⟨⟨6, 5, [2518, 0, 286, 1736]⟩, 6, 0⟩,
  ⟨⟨4, 3, [2409, 0, 2316]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1764, 0, 1753]⟩, 4, 1754⟩,
  ⟨⟨2, 2, [0, 1108]⟩, 2, 0⟩,
  ⟨⟨2, 1, [2130, 0, 3211]⟩, 2, 0⟩,
  ⟨⟨2, 1, [524, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 742]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2472, 0, 1767]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1625, 0, 2613]⟩, 1, 0⟩,
  ⟨⟨1, 0, [915, 0, 3324]⟩, 1, 0⟩,
  ⟨⟨1, 0, [309, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 211]⟩, 1, 212⟩,
  ⟨⟨0, 0, [0, 666]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1065]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1418]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1733]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2016]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2272]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2503]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2714]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2907]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3084]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3248]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3399]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_8055 : allRowsOK certifiedTable 235 2292 44 3466 160 rows_8055 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_8055 : List ℕ := [148,17,6,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_8055 := compactAnchor certifiedTable 235 2292 44 3466 160 37498982681767083762884045938175623002151515586560 8110889881583232539081911214953580023987489453961456640000 columns_8055 rows_8055
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_8055 : Record (value (fromColumns columns_8055)) :=
  certified_record _ _ _ (pack_8055) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_8055 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_9179 : List RowCertificate := [
  ⟨⟨167, 159, [2616, 2015, 1480, 1011, 694, 419, 209, 62, 0, 0, 125, 291, 518, 766, 1115, 1484, 1914, 2443]⟩, 166, 63⟩,
  ⟨⟨16, 14, [2679, 714, 0, 400, 1148, 2871]⟩, 18, 1149⟩,
  ⟨⟨7, 6, [338, 0, 818]⟩, 6, 339⟩,
  ⟨⟨4, 3, [2880, 0, 1821]⟩, 4, 0⟩,
  ⟨⟨3, 2, [2150, 0, 1349]⟩, 4, 1350⟩,
  ⟨⟨2, 2, [0, 768]⟩, 2, 0⟩,
  ⟨⟨2, 1, [2408, 0, 2905]⟩, 2, 0⟩,
  ⟨⟨2, 1, [776, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 510]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2665, 0, 1551]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1805, 0, 2411]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1083, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [468, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 61]⟩, 1, 62⟩,
  ⟨⟨0, 0, [0, 522]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 928]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1287]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1607]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1895]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2154]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2389]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2604]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2800]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_9179 : allRowsOK certifiedTable 285 2839 36 2963 179 rows_9179 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_9179 : List ℕ := [166,18,6,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_9179 := compactAnchor certifiedTable 285 2839 36 2963 179 14745199974193725608906213007625665774414010352884776960 1644405528643732969623241228161934432565109892153850880000 columns_9179 rows_9179
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_9179 : Record (value (fromColumns columns_9179)) :=
  certified_record _ _ _ (pack_9179) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_9179 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_9749 : List RowCertificate := [
  ⟨⟨175, 168, [1731, 1340, 988, 696, 424, 250, 96, 0, 0, 19, 133, 267, 457, 815, 1210, 1624]⟩, 174, 97⟩,
  ⟨⟨16, 15, [990, 0, 88, 512]⟩, 18, 513⟩,
  ⟨⟨7, 6, [539, 0, 579]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 1596]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1170]⟩, 4, 1171⟩,
  ⟨⟨2, 2, [0, 629]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [838, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 416]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1430]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1107, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [508, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 8]⟩, 1, 9⟩,
  ⟨⟨0, 0, [0, 458]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 853]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1203]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1515]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_9749 : allRowsOK certifiedTable 115 1154 87 1790 187 rows_9749 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_9749 : List ℕ := [174,18,7,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
def pack_9749 := compactAnchor certifiedTable 115 1154 87 1790 187 5033028257858125007839987373269560584333315533784670535680 41341962195538308077161662718358085330364256704773120000 columns_9749 rows_9749
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_9749 : Record (value (fromColumns columns_9749)) :=
  certified_record _ _ _ (pack_9749) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_9749 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_10935 : List RowCertificate := [
  ⟨⟨190, 185, [1101, 733, 435, 191, 0, 0, 17, 120, 290, 546, 851, 1206]⟩, 189, 1⟩,
  ⟨⟨18, 16, [572, 120, 0, 809]⟩, 18, 0⟩,
  ⟨⟨7, 6, [913, 0, 189]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 1277]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 911]⟩, 4, 912⟩,
  ⟨⟨2, 2, [0, 415]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [982, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 270]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1197, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [599, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [83, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 365]⟩, 1, 366⟩,
  ⟨⟨0, 0, [0, 760]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1110]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_10935 : allRowsOK certifiedTable 83 844 119 1279 202 rows_10935 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_10935 : List ℕ := [189,18,7,4,4,2,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
def pack_10935 := compactAnchor certifiedTable 83 844 119 1279 202 175917087950394709607360753330450091975929688971793156387373056 114662121822385871048157281976979878052272015360000 columns_10935 rows_10935
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_10935 : Record (value (fromColumns columns_10935)) :=
  certified_record _ _ _ (pack_10935) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_10935 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_11146 : List RowCertificate := [
  ⟨⟨192, 186, [1226, 827, 481, 188, 85, 0, 0, 67, 218, 420, 671, 988]⟩, 191, 1⟩,
  ⟨⟨18, 16, [689, 180, 0, 746]⟩, 18, 0⟩,
  ⟨⟨7, 6, [952, 0, 145]⟩, 8, 146⟩,
  ⟨⟨4, 4, [0, 1238]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 880]⟩, 4, 881⟩,
  ⟨⟨2, 2, [0, 391]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [995, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 253]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1263]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1204, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [607, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [93, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 354]⟩, 1, 355⟩,
  ⟨⟨0, 0, [0, 748]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1096]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_11146 : allRowsOK certifiedTable 49 499 201 1383 204 rows_11146 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_11146 : List ℕ := [191,18,8,4,4,2,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
def pack_11146 := compactAnchor certifiedTable 49 499 201 1383 204 938224469068771784572590684429067157204958341182896834065989632 2607033788350064360583255901069812998154447808481280000 columns_11146 rows_11146
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_11146 : Record (value (fromColumns columns_11146)) :=
  certified_record _ _ _ (pack_11146) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_11146 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_12415 : List RowCertificate := [
  ⟨⟨206, 201, [1053, 685, 365, 142, 0, 0, 15, 62, 156, 266, 422, 609, 811, 1044]⟩, 205, 1⟩,
  ⟨⟨18, 17, [732, 0, 209, 1001]⟩, 19, 210⟩,
  ⟨⟨8, 7, [241, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 957]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 648]⟩, 4, 649⟩,
  ⟨⟨2, 2, [0, 189]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 114]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [718, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [188, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 273]⟩, 1, 274⟩,
  ⟨⟨0, 0, [0, 678]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1038]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_12415 : allRowsOK certifiedTable 248 2559 40 1134 219 rows_12415 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_12415 : List ℕ := [205,19,8,4,4,2,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
def pack_12415 := compactAnchor certifiedTable 248 2559 40 1134 219 23057804551834135377655988660528754455469056192910872594005761196032 222538871488013615498866430303862309505035035842560000 columns_12415 rows_12415
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_12415 : Record (value (fromColumns columns_12415)) :=
  certified_record _ _ _ (pack_12415) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_12415 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_13550 : List RowCertificate := [
  ⟨⟨217, 215, [535, 245, 0, 0, 42, 128, 269, 537]⟩, 217, 0⟩,
  ⟨⟨19, 18, [159, 0, 404]⟩, 19, 0⟩,
  ⟨⟨8, 7, [490, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 464]⟩, 4, 465⟩,
  ⟨⟨2, 2, [0, 45]⟩, 3, 46⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 17]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [243, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 206]⟩, 1, 207⟩,
  ⟨⟨0, 0, [0, 602]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_13550 : allRowsOK certifiedTable 134 1395 72 718 231 rows_13550 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_13550 : List ℕ := [217,19,8,4,4,3,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
def pack_13550 := compactAnchor certifiedTable 134 1395 72 718 231 110185562018364721591358751145780074624534796527190089835888864168771584 814579929282094853004908817143562002977228800000 columns_13550 rows_13550
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_13550 : Record (value (fromColumns columns_13550)) :=
  certified_record _ _ _ (pack_13550) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_13550 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_13559 : List RowCertificate := [
  ⟨⟨217, 213, [1233, 840, 535, 245, 0, 0, 42, 128, 269, 537, 874, 1306]⟩, 217, 0⟩,
  ⟨⟨19, 17, [1229, 159, 0, 404, 1078]⟩, 19, 0⟩,
  ⟨⟨8, 7, [490, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 727]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 464]⟩, 4, 465⟩,
  ⟨⟨2, 2, [0, 45]⟩, 3, 46⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1239, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 17]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1033]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [761, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [243, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 206]⟩, 1, 207⟩,
  ⟨⟨0, 0, [0, 602]⟩, 1, 603⟩,
  ⟨⟨0, 0, [0, 953]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1265]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_13559 : allRowsOK certifiedTable 134 1395 72 1321 231 rows_13559 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_13559 : List ℕ := [217,19,8,4,4,3,2,2,1,1,1,1,1,1,1,1,0,0,0,0]
def pack_13559 := compactAnchor certifiedTable 134 1395 72 1321 231 117072159644512516690818673092391329288568221310139470450631918179319808 2808562442454139252450622943729504548957085953740800000 columns_13559 rows_13559
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_13559 : Record (value (fromColumns columns_13559)) :=
  certified_record _ _ _ (pack_13559) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_13559 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_14056 : List RowCertificate := [
  ⟨⟨223, 218, [815, 519, 266, 69, 0, 0, 96, 220, 358, 523, 729, 990]⟩, 222, 1⟩,
  ⟨⟨19, 18, [358, 0, 208, 688]⟩, 19, 0⟩,
  ⟨⟨8, 7, [634, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 623]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 378]⟩, 4, 379⟩,
  ⟨⟨3, 2, [29, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [34, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 994]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [802, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [279, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 176]⟩, 1, 177⟩,
  ⟨⟨0, 0, [0, 577]⟩, 1, 578⟩,
  ⟨⟨0, 0, [0, 931]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_14056 : allRowsOK certifiedTable 215 2249 45 1135 236 rows_14056 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_14056 : List ℕ := [222,19,8,4,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_14056 := compactAnchor certifiedTable 215 2249 45 1135 236 4162565676249333926784663932173913930260203424360514504911357090820259840 10110244534860074087659081432305312358339298937753600000 columns_14056 rows_14056
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_14056 : Record (value (fromColumns columns_14056)) :=
  certified_record _ _ _ (pack_14056) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_14056 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_15681 : List RowCertificate := [
  ⟨⟨238, 230, [827, 567, 347, 205, 128, 64, 25, 0, 0, 38, 152, 343, 583]⟩, 237, 1⟩,
  ⟨⟨20, 18, [794, 119, 0, 145]⟩, 20, 0⟩,
  ⟨⟨8, 7, [849, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 430]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 224]⟩, 4, 225⟩,
  ⟨⟨3, 2, [152, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [117, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [843, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [328, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 120]⟩, 1, 121⟩,
  ⟨⟨0, 0, [0, 515]⟩, 1, 516⟩]
set_option maxRecDepth 65536 in
theorem rowOK_15681 : allRowsOK certifiedTable 125 1318 76 863 251 rows_15681 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_15681 : List ℕ := [237,20,8,4,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_15681 := compactAnchor certifiedTable 125 1318 76 863 251 204598428119007261169319801594212217500149518714168008945403023727997411655680 3001960811377514920522975114093891377245002588884008362101043200000 columns_15681 rows_15681
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_15681 : Record (value (fromColumns columns_15681)) :=
  certified_record _ _ _ (pack_15681) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_15681 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_16282 : List RowCertificate := [
  ⟨⟨243, 238, [671, 397, 198, 74, 0, 0, 36, 97, 195, 341, 511]⟩, 242, 1⟩,
  ⟨⟨21, 19, [339, 38, 0, 710]⟩, 21, 0⟩,
  ⟨⟨8, 8, [0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 326]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 140]⟩, 4, 141⟩,
  ⟨⟨3, 2, [220, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [164, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [356, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 90]⟩, 1, 91⟩,
  ⟨⟨0, 0, [0, 483]⟩, 1, 484⟩]
set_option maxRecDepth 65536 in
theorem rowOK_16282 : allRowsOK certifiedTable 71 752 133 717 257 rows_16282 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_16282 : List ℕ := [242,21,8,4,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_16282 := compactAnchor certifiedTable 71 752 133 717 257 9820724549712348536127350476522186440007176898280064429379345138943875759472640 76319165872234043335733604497817523631500682119052390400000 columns_16282 rows_16282
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_16282 : Record (value (fromColumns columns_16282)) :=
  certified_record _ _ _ (pack_16282) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_16282 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_17443 : List RowCertificate := [
  ⟨⟨253, 247, [627, 410, 241, 96, 36, 0, 0, 11, 47, 118, 201, 319, 497]⟩, 252, 1⟩,
  ⟨⟨21, 20, [267, 0, 491]⟩, 21, 0⟩,
  ⟨⟨8, 8, [0, 687]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 205]⟩, 5, 206⟩,
  ⟨⟨3, 3, [0, 39]⟩, 4, 40⟩,
  ⟨⟨3, 2, [310, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [225, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [399, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 55]⟩, 1, 56⟩,
  ⟨⟨0, 0, [0, 455]⟩, 1, 456⟩]
set_option maxRecDepth 65536 in
theorem rowOK_17443 : allRowsOK certifiedTable 263 2801 36 759 267 rows_17443 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_17443 : List ℕ := [252,21,8,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_17443 := compactAnchor certifiedTable 263 2801 36 759 267 12570527423631806126243008609948398643209186429798482469605561777848160972124979200 1595954799072132170010392287255459065417582821493304212172800000 columns_17443 rows_17443
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_17443 : Record (value (fromColumns columns_17443)) :=
  certified_record _ _ _ (pack_17443) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_17443 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_19508 : List RowCertificate := [
  ⟨⟨270, 267, [250, 141, 43, 0, 0, 32, 97, 194, 387]⟩, 270, 0⟩,
  ⟨⟨21, 21, [0, 40]⟩, 22, 41⟩,
  ⟨⟨8, 8, [0, 362]⟩, 8, 0⟩,
  ⟨⟨5, 4, [41, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [159, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [336, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [15, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 382]⟩, 1, 383⟩]
set_option maxRecDepth 65536 in
theorem rowOK_19508 : allRowsOK certifiedTable 239 2573 39 424 286 rows_19508 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_19508 : List ℕ := [270,22,8,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_19508 := compactAnchor certifiedTable 239 2573 39 424 286 4942932511410804277736770873569469520888143451179640082768420580038342464815095821107200 64532265338167269362426182780868057728466434613726515200000 columns_19508 rows_19508
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_19508 : Record (value (fromColumns columns_19508)) :=
  certified_record _ _ _ (pack_19508) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_19508 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_20710 : List RowCertificate := [
  ⟨⟨280, 277, [357, 178, 62, 0, 0, 41, 166, 362]⟩, 280, 0⟩,
  ⟨⟨22, 21, [214, 0, 255]⟩, 22, 0⟩,
  ⟨⟨8, 8, [0, 183]⟩, 9, 184⟩,
  ⟨⟨5, 4, [182, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [276, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [405, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [515, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [56, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 346]⟩, 1, 347⟩]
set_option maxRecDepth 65536 in
theorem rowOK_20710 : allRowsOK certifiedTable 268 2903 35 531 296 rows_20710 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_20710 : List ℕ := [280,22,9,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_20710 := compactAnchor certifiedTable 268 2903 35 531 296 6748750522246218107203271166046849052519278525343935259673150231945683578627544161085030400 1685320641825309404867407290269381774519849409401294745600000 columns_20710 rows_20710
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_20710 : Record (value (fromColumns columns_20710)) :=
  certified_record _ _ _ (pack_20710) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_20710 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_22135 : List RowCertificate := [
  ⟨⟨293, 289, [204, 87, 29, 0, 0, 86, 182]⟩, 292, 1⟩,
  ⟨⟨23, 22, [12, 0]⟩, 23, 0⟩,
  ⟨⟨9, 8, [6, 0]⟩, 9, 0⟩,
  ⟨⟨5, 5, [0]⟩, 5, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [96, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 297]⟩, 1, 298⟩]
set_option maxRecDepth 65536 in
theorem rowOK_22135 : allRowsOK certifiedTable 61 665 151 299 308 rows_22135 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_22135 : List ℕ := [292,23,9,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
def pack_22135 := compactAnchor certifiedTable 61 665 151 299 308 41464323208680764050656898044191840578678447259713138235431835025074279907087631325706426777600 164165879072473362278011312231271899081349895373986933657600000 columns_22135 rows_22135
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_22135 : Record (value (fromColumns columns_22135)) :=
  certified_record _ _ _ (pack_22135) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_22135 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_22372 : List RowCertificate := [
  ⟨⟨295, 289, [595, 383, 230, 105, 10, 0, 0, 75, 160, 347, 563, 815]⟩, 294, 1⟩,
  ⟨⟨23, 21, [590, 68, 0, 571]⟩, 23, 0⟩,
  ⟨⟨9, 8, [46, 0]⟩, 9, 0⟩,
  ⟨⟨5, 4, [349, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [407, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [673, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [473, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 533]⟩, 2, 534⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [550, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [104, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 287]⟩, 1, 288⟩,
  ⟨⟨0, 0, [0, 634]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_22372 : allRowsOK certifiedTable 12 131 764 823 311 rows_22372 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_22372 : List ℕ := [294,23,9,5,4,3,2,2,2,2,1,1,1,1,1,1,0,0,0,0]
def pack_22372 := compactAnchor certifiedTable 12 131 764 823 311 182443022118195361822890351394444098546185167942737808235900074110326831591185577833108277821440 1819287749374061453025181864248765267066611272683581564675926118400000 columns_22372 rows_22372
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_22372 : Record (value (fromColumns columns_22372)) :=
  certified_record _ _ _ (pack_22372) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_22372 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_24049 : List RowCertificate := [
  ⟨⟨310, 303, [892, 660, 465, 298, 177, 66, 1, 0, 44, 116, 242, 377, 530, 692, 899]⟩, 309, 2⟩,
  ⟨⟨23, 22, [401, 0, 253]⟩, 24, 254⟩,
  ⟨⟨9, 8, [282, 0]⟩, 9, 0⟩,
  ⟨⟨5, 4, [539, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [565, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [814, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [569, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 467]⟩, 2, 468⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [619, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [159, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 244]⟩, 1, 245⟩,
  ⟨⟨0, 0, [0, 602]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 921]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_24049 : allRowsOK certifiedTable 272 2993 34 969 326 rows_24049 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_24049 : List ℕ := [309,24,9,5,4,3,2,2,2,2,1,1,1,1,1,1,0,0,0,0]
def pack_24049 := compactAnchor certifiedTable 272 2993 34 969 326 8967439423153538424318706551739716331742093374721448750410960442670784426369953521652938071479418880 436095223284189181449410213238321946280072842789784560623045903574732800000 columns_24049 rows_24049
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_24049 : Record (value (fromColumns columns_24049)) :=
  certified_record _ _ _ (pack_24049) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_24049 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_25241 : List RowCertificate := [
  ⟨⟨321, 313, [1104, 868, 650, 441, 276, 164, 60, 25, 0, 0, 17, 43, 112, 215, 394, 674, 971]⟩, 321, 0⟩,
  ⟨⟨23, 22, [609, 0, 33, 859]⟩, 24, 34⟩,
  ⟨⟨9, 8, [429, 0]⟩, 9, 0⟩,
  ⟨⟨5, 4, [648, 0, 890]⟩, 5, 0⟩,
  ⟨⟨4, 3, [652, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [881, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [615, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 408]⟩, 2, 409⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1165, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [644, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [190, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 207]⟩, 1, 208⟩,
  ⟨⟨0, 0, [0, 560]⟩, 1, 561⟩,
  ⟨⟨0, 0, [0, 875]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1158]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_25241 : allRowsOK certifiedTable 163 1803 56 1212 338 rows_25241 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_25241 : List ℕ := [321,24,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0,0]
def pack_25241 := compactAnchor certifiedTable 163 1803 56 1212 338 38891257281780240055774682155686223865098885901850763145311723030425387893376701955554577537296152657920 4938201702399068004399465666990704566390113150878822519098068029080356107673600000 columns_25241 rows_25241
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_25241 : Record (value (fromColumns columns_25241)) :=
  certified_record _ _ _ (pack_25241) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_25241 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_26043 : List RowCertificate := [
  ⟨⟨330, 321, [1584, 1266, 966, 673, 423, 207, 66, 24, 0, 0, 32, 130, 236, 359, 514, 733, 960, 1203, 1479, 1778]⟩, 329, 1⟩,
  ⟨⟨24, 22, [940, 152, 0, 630, 1627]⟩, 24, 0⟩,
  ⟨⟨9, 8, [556, 0, 1552]⟩, 9, 0⟩,
  ⟨⟨5, 4, [742, 0, 777]⟩, 5, 0⟩,
  ⟨⟨4, 3, [727, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [941, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1143]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [656, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 359]⟩, 2, 360⟩,
  ⟨⟨1, 1, [0, 1198]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1785, 0, 1902]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1185, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [668, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [218, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 177]⟩, 1, 178⟩,
  ⟨⟨0, 0, [0, 527]⟩, 1, 528⟩,
  ⟨⟨0, 0, [0, 840]⟩, 1, 841⟩,
  ⟨⟨0, 0, [0, 1120]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1373]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1602]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1812]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_26043 : allRowsOK certifiedTable 161 1789 56 1908 346 rows_26043 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_26043 : List ℕ := [329,24,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_26043 := compactAnchor certifiedTable 161 1789 56 1908 346 10509281967698838201738225222514321826657832279255672885488678934443838150743571017323192507856027029340160 12373871429955192266282722915198848921187660325530479024897712068487147436851200000 columns_26043 rows_26043
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_26043 : Record (value (fromColumns columns_26043)) :=
  certified_record _ _ _ (pack_26043) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_26043 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_27539 : List RowCertificate := [
  ⟨⟨344, 334, [1944, 1618, 1357, 1103, 866, 661, 479, 322, 180, 86, 0, 0, 23, 54, 109, 179, 272, 419, 589, 775, 968, 1184, 1415, 1670, 1969]⟩, 344, 0⟩,
  ⟨⟨24, 22, [1504, 434, 0, 349, 1067, 1963]⟩, 25, 350⟩,
  ⟨⟨9, 8, [756, 0, 1354]⟩, 9, 0⟩,
  ⟨⟨5, 4, [898, 0, 623]⟩, 5, 0⟩,
  ⟨⟨4, 3, [855, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1049, 0, 2015]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1052]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1996, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [730, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 294]⟩, 2, 295⟩,
  ⟨⟨1, 1, [0, 1139]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1843, 0, 1850]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1238, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [717, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [263, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 135]⟩, 1, 136⟩,
  ⟨⟨0, 0, [0, 488]⟩, 1, 489⟩,
  ⟨⟨0, 0, [0, 803]⟩, 1, 804⟩,
  ⟨⟨0, 0, [0, 1086]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1341]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1573]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1784]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1976]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_27539 : allRowsOK certifiedTable 133 1488 68 2074 361 rows_27539 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_27539 : List ℕ := [344,25,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_27539 := compactAnchor certifiedTable 133 1488 68 2074 361 516552227276333295291837246137023946423885772189974833667539546985783532785348002643469558146139440546127544320 9583021017308273916639171681249724769282442546826908045334910221965694218329674362470400000 columns_27539 rows_27539
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_27539 : Record (value (fromColumns columns_27539)) :=
  certified_record _ _ _ (pack_27539) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_27539 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_29142 : List RowCertificate := [
  ⟨⟨361, 349, [2068, 1752, 1490, 1251, 1027, 810, 616, 437, 281, 170, 81, 14, 0, 0, 22, 88, 183, 301, 433, 659, 949, 1276, 1630, 1999]⟩, 360, 15⟩,
  ⟨⟨24, 22, [1965, 668, 0, 107, 578, 1226]⟩, 26, 579⟩,
  ⟨⟨9, 8, [917, 0, 1170]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1019, 0, 485]⟩, 5, 0⟩,
  ⟨⟨4, 3, [953, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1128, 0, 1902]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 961]⟩, 2, 0⟩,
  ⟨⟨2, 1, [2043, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [784, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 234]⟩, 2, 235⟩,
  ⟨⟨1, 1, [0, 1076]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1870, 0, 1782]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1268, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [749, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [298, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 98]⟩, 1, 99⟩,
  ⟨⟨0, 0, [0, 449]⟩, 1, 450⟩,
  ⟨⟨0, 0, [0, 763]⟩, 1, 764⟩,
  ⟨⟨0, 0, [0, 1044]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1298]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1528]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1737]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1929]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2105]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_29142 : allRowsOK certifiedTable 154 1733 58 2142 378 rows_29142 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_29142 : List ℕ := [360,26,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_29142 := compactAnchor certifiedTable 154 1733 58 2142 378 50779150150172668260368768644254002029253666949363286048853807626890464406930850051863631443998091563446522116833280 3661024343818130773731342367192392838175136537611907305360977477371483579494285757423979315200000 columns_29142 rows_29142
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_29142 : Record (value (fromColumns columns_29142)) :=
  certified_record _ _ _ (pack_29142) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_29142 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_30656 : List RowCertificate := [
  ⟨⟨376, 367, [1544, 1238, 995, 787, 607, 441, 296, 158, 41, 0, 0, 6, 68, 157, 259, 402, 591, 815, 1045, 1288, 1558]⟩, 375, 42⟩,
  ⟨⟨25, 23, [1171, 203, 0, 154, 483, 1150]⟩, 27, 484⟩,
  ⟨⟨9, 8, [1123, 0, 933]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1175, 0, 307]⟩, 5, 0⟩,
  ⟨⟨4, 3, [1078, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1229, 0, 1757]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 845]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [852, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 158]⟩, 2, 159⟩,
  ⟨⟨1, 1, [0, 993]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1695]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1306, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [791, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [343, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 50]⟩, 1, 51⟩,
  ⟨⟨0, 0, [0, 399]⟩, 1, 400⟩,
  ⟨⟨0, 0, [0, 710]⟩, 1, 711⟩,
  ⟨⟨0, 0, [0, 989]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1241]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1470]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1678]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_30656 : allRowsOK certifiedTable 56 635 158 1847 393 rows_30656 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_30656 : List ℕ := [375,27,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_30656 := compactAnchor certifiedTable 56 635 158 1847 393 2495896788181286990333645716402372707741876237895104235873262352476920106529465141749201212735394196526523455086589378560 44296114977032170789625208925840062621678105713260408350040711758814892296926008524800000 columns_30656 rows_30656
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_30656 : Record (value (fromColumns columns_30656)) :=
  certified_record _ _ _ (pack_30656) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_30656 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_32096 : List RowCertificate := [
  ⟨⟨389, 378, [1399, 1138, 904, 683, 503, 370, 271, 178, 98, 45, 13, 0, 0, 6, 26, 66, 132, 211, 297, 402, 540, 684, 861, 1064, 1279, 1540]⟩, 388, 14⟩,
  ⟨⟨26, 24, [426, 34, 0, 139, 618, 1260]⟩, 27, 140⟩,
  ⟨⟨9, 8, [1257, 0, 799]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1278, 0, 203]⟩, 6, 204⟩,
  ⟨⟨4, 3, [1163, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1301, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 783]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [901, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 114]⟩, 2, 115⟩,
  ⟨⟨1, 1, [0, 953]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1340, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [823, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [373, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 22]⟩, 1, 23⟩,
  ⟨⟨0, 0, [0, 372]⟩, 1, 373⟩,
  ⟨⟨0, 0, [0, 685]⟩, 1, 686⟩,
  ⟨⟨0, 0, [0, 965]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1218]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1448]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_32096 : allRowsOK certifiedTable 97 1105 91 1555 407 rows_32096 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_32096 : List ℕ := [388,27,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_32096 := compactAnchor certifiedTable 97 1105 91 1555 407 25557983110976378781016532135960296527276812676045867375342206489363661890861723051511820418410436572431600180086675236454400 5635286582275254242573442554064896400102074085528587966726760776530546775028576713122736947200000 columns_32096 rows_32096
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_32096 : Record (value (fromColumns columns_32096)) :=
  certified_record _ _ _ (pack_32096) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_32096 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_33966 : List RowCertificate := [
  ⟨⟨405, 395, [1446, 1189, 953, 750, 554, 390, 253, 129, 51, 6, 0, 0, 19, 51, 90, 180, 315, 463, 630, 822, 1033, 1257]⟩, 404, 7⟩,
  ⟨⟨27, 24, [894, 293, 58, 0, 286, 739]⟩, 28, 287⟩,
  ⟨⟨9, 8, [1423, 0, 671]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1412, 0, 96]⟩, 6, 97⟩,
  ⟨⟨4, 3, [1274, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1401, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 731]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [970, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 69]⟩, 2, 70⟩,
  ⟨⟨1, 1, [0, 927]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1402, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [872, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [412, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [7, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 351]⟩, 1, 352⟩,
  ⟨⟨0, 0, [0, 671]⟩, 1, 672⟩,
  ⟨⟨0, 0, [0, 958]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1217]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1452]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_33966 : allRowsOK certifiedTable 262 2999 34 1485 423 rows_33966 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_33966 : List ℕ := [404,28,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_33966 := compactAnchor certifiedTable 262 2999 34 1485 423 2512451971741421939689049175093440989817419793306012946465640266730405418519270822855817994411419556816316024103240522444413337600 314924252358823317867222596813346078463113942230836906684610540107687511813068424976006758400000 columns_33966 rows_33966
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_33966 : Record (value (fromColumns columns_33966)) :=
  certified_record _ _ _ (pack_33966) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_33966 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_34868 : List RowCertificate := [
  ⟨⟨413, 401, [1582, 1299, 1061, 854, 686, 523, 380, 249, 124, 49, 18, 0, 0, 24, 67, 123, 233, 368, 533, 717, 919, 1144, 1400]⟩, 411, 19⟩,
  ⟨⟨27, 24, [1155, 475, 151, 0, 183, 529, 1192]⟩, 29, 530⟩,
  ⟨⟨9, 8, [1451, 0, 586]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1426, 0, 41]⟩, 6, 42⟩,
  ⟨⟨4, 3, [1282, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1399, 0, 1558]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 680]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [968, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 44]⟩, 2, 45⟩,
  ⟨⟨1, 1, [0, 881]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1584]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1381, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [865, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [416, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [21, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 328]⟩, 1, 329⟩,
  ⟨⟨0, 0, [0, 640]⟩, 1, 641⟩,
  ⟨⟨0, 0, [0, 920]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1172]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1401]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_34868 : allRowsOK certifiedTable 112 1285 78 1606 431 rows_34868 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_34868 : List ℕ := [411,29,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_34868 := compactAnchor certifiedTable 112 1285 78 1606 431 482390778574353012420297441617940670044944600314754485721402931212237840355699997988317054926992554908732676627822180309327360819200 113121008030009821358394056680731742948201880943295431028390984017559939962070679272240351743590400000 columns_34868 rows_34868
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_34868 : Record (value (fromColumns columns_34868)) :=
  certified_record _ _ _ (pack_34868) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_34868 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_36403 : List RowCertificate := [
  ⟨⟨424, 415, [1374, 1096, 874, 675, 508, 358, 226, 119, 41, 0, 0, 12, 41, 89, 142, 278, 420, 590, 784, 990, 1236, 1494]⟩, 423, 42⟩,
  ⟨⟨28, 25, [876, 358, 11, 0, 150, 617]⟩, 30, 618⟩,
  ⟨⟨9, 9, [0, 446, 1478]⟩, 9, 0⟩,
  ⟨⟨6, 5, [65, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1367, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1470, 0, 1481]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 615]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1017, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 838]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1543]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1414, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [896, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [446, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [50, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 300]⟩, 1, 301⟩,
  ⟨⟨0, 0, [0, 612]⟩, 1, 613⟩,
  ⟨⟨0, 0, [0, 893]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1146]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1376]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_36403 : allRowsOK certifiedTable 161 1856 54 1574 443 rows_36403 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_36403 : List ℕ := [423,30,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
def pack_36403 := compactAnchor certifiedTable 161 1856 54 1574 443 2963808943560824908310307481300627476756139624333851560272299609367989291145420787640219985471442257359253565201339475820507304873164800 2198652004099002933014721549473478020568000787655113055601411410099198702120322713529639321600000 columns_36403 rows_36403
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_36403 : Record (value (fromColumns columns_36403)) :=
  certified_record _ _ _ (pack_36403) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_36403 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_40772 : List RowCertificate := [
  ⟨⟨459, 448, [1424, 1180, 970, 776, 594, 445, 313, 203, 104, 27, 10, 0, 0, 5, 43, 157, 277, 413, 565, 733, 912, 1106, 1307]⟩, 459, 0⟩,
  ⟨⟨30, 27, [917, 394, 36, 0, 1004]⟩, 30, 0⟩,
  ⟨⟨9, 9, [0, 91, 776]⟩, 9, 0⟩,
  ⟨⟨6, 5, [347, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1310]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 456]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1166, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [121, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 741]⟩, 2, 742⟩,
  ⟨⟨1, 1, [0, 1466]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1529, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [997, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [534, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [127, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 232]⟩, 1, 233⟩,
  ⟨⟨0, 0, [0, 554]⟩, 1, 555⟩,
  ⟨⟨0, 0, [0, 842]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1103]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1339]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_40772 : allRowsOK certifiedTable 251 2929 35 1530 479 rows_40772 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_40772 : List ℕ := [459,30,9,6,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_40772 := compactAnchor certifiedTable 251 2929 35 1530 479 222186981542156557404654008760267518084886455628630427410992285270384103006507135937279520323120400942145327456194735197839039544308554077411737600 495114146844190576284313886896137583780831662105696393241275945555887656856086723935764347842715057766400000 columns_40772 rows_40772
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_40772 : Record (value (fromColumns columns_40772)) :=
  certified_record _ _ _ (pack_40772) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_40772 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_43038 : List RowCertificate := [
  ⟨⟨479, 468, [1240, 1036, 837, 671, 514, 389, 270, 176, 88, 41, 0, 0, 15, 82, 189, 317, 456, 599, 753, 911, 1125, 1360]⟩, 478, 1⟩,
  ⟨⟨30, 28, [852, 267, 0, 759]⟩, 30, 0⟩,
  ⟨⟨10, 9, [74, 0, 512]⟩, 10, 0⟩,
  ⟨⟨6, 5, [470, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1205]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 374]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1211, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [174, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 682]⟩, 2, 683⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1024, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [564, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [160, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 197]⟩, 1, 198⟩,
  ⟨⟨0, 0, [0, 516]⟩, 1, 517⟩,
  ⟨⟨0, 0, [0, 802]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1061]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1295]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_43038 : allRowsOK certifiedTable 207 2429 42 1399 498 rows_43038 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_43038 : List ℕ := [478,30,10,6,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_43038 := compactAnchor certifiedTable 207 2429 42 1399 498 155319957571698902891428321259870848695585266731497852701939097679785520796100817715045873534890865025540652588471233769872845819475257600184060110438400 7048626911027654642879611068169894120767329005585077444787370516920172075025396840408304486497977548800000 columns_43038 rows_43038
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_43038 : Record (value (fromColumns columns_43038)) :=
  certified_record _ _ _ (pack_43038) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_43038 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_44115 : List RowCertificate := [
  ⟨⟨488, 476, [1511, 1255, 1003, 792, 597, 451, 346, 261, 186, 116, 55, 0, 0, 19, 67, 130, 218, 311, 413, 530, 652, 789, 950, 1115, 1310, 1529]⟩, 487, 1⟩,
  ⟨⟨30, 28, [1082, 386, 0, 621, 1510]⟩, 30, 0⟩,
  ⟨⟨10, 9, [160, 0, 414]⟩, 10, 0⟩,
  ⟨⟨6, 5, [529, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1135]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 326]⟩, 3, 327⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1219, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [199, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 642]⟩, 2, 643⟩,
  ⟨⟨1, 1, [0, 1350]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1544, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1025, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [573, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [175, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 176]⟩, 1, 177⟩,
  ⟨⟨0, 0, [0, 489]⟩, 1, 490⟩,
  ⟨⟨0, 0, [0, 771]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1025]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1256]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1466]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_44115 : allRowsOK certifiedTable 243 2860 35 1638 508 rows_44115 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_44115 : List ℕ := [487,30,10,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_44115 := compactAnchor certifiedTable 243 2860 35 1638 508 90884363744811243749041486268632999465302464647459314952448934870914499025832707051546842571273283306373501857482596217342739496652950732907701458907955200 151819456617207104442702443176652154268980742123690125446727703558812440928869338401849212412452805531648000000 columns_44115 rows_44115
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_44115 : Record (value (fromColumns columns_44115)) :=
  certified_record _ _ _ (pack_44115) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_44115 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_47900 : List RowCertificate := [
  ⟨⟨520, 507, [1432, 1208, 998, 803, 645, 515, 389, 273, 190, 120, 60, 18, 0, 0, 13, 41, 118, 210, 306, 424, 575, 734, 907, 1120, 1338]⟩, 519, 1⟩,
  ⟨⟨30, 29, [711, 0, 290, 846]⟩, 30, 0⟩,
  ⟨⟨10, 9, [392, 0, 179]⟩, 11, 180⟩,
  ⟨⟨6, 5, [706, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1004]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 216]⟩, 3, 217⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1298, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [275, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 568]⟩, 2, 569⟩,
  ⟨⟨1, 1, [0, 1277]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1075, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [622, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [223, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 128]⟩, 1, 129⟩,
  ⟨⟨0, 0, [0, 443]⟩, 1, 444⟩,
  ⟨⟨0, 0, [0, 725]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 980]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1211]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1421]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_47900 : allRowsOK certifiedTable 235 2788 36 1540 540 rows_47900 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_47900 : List ℕ := [519,30,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_47900 := compactAnchor certifiedTable 235 2788 36 1540 540 520460493335643175460290153161349071106479429878711902948442627174149006570900447938056366740905734505889251785177338190213832214895899812983745003388207277644185600 36290119839145517658212550649851485722921025772138698750592140003658891760499292626887938887246073029083785216000000 columns_47900 rows_47900
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_47900 : Record (value (fromColumns columns_47900)) :=
  certified_record _ _ _ (pack_47900) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_47900 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_51287 : List RowCertificate := [
  ⟨⟨547, 535, [1027, 844, 692, 549, 423, 336, 258, 194, 133, 81, 42, 8, 0, 0, 43, 133, 249, 369, 497, 638, 792, 950, 1121]⟩, 546, 9⟩,
  ⟨⟨30, 29, [991, 0, 2, 268, 916]⟩, 31, 3⟩,
  ⟨⟨11, 9, [615, 23, 0]⟩, 11, 0⟩,
  ⟨⟨6, 5, [857, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 887]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 120]⟩, 3, 121⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [340, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 503]⟩, 2, 504⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1115, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [662, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [264, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 87]⟩, 1, 88⟩,
  ⟨⟨0, 0, [0, 401]⟩, 1, 402⟩,
  ⟨⟨0, 0, [0, 683]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 938]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_51287 : allRowsOK certifiedTable 187 2234 45 1127 567 rows_51287 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_51287 : List ℕ := [546,31,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_51287 := compactAnchor certifiedTable 187 2234 45 1127 567 104782537393903752643478247867132434608233172735584040770444705836498009993104993554642315419848698521327486991339669613467198591084803144121454732929176224197701675463475200 2435409497504741391123724099595833907638869193606287890711397827387579096363181766119954553690647629601626112000000 columns_51287 rows_51287
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_51287 : Record (value (fromColumns columns_51287)) :=
  certified_record _ _ _ (pack_51287) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_51287 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_53142 : List RowCertificate := [
  ⟨⟨562, 551, [979, 820, 670, 532, 407, 286, 178, 116, 58, 12, 0, 0, 24, 53, 94, 160, 259, 361, 472, 595, 747, 906, 1070]⟩, 560, 13⟩,
  ⟨⟨31, 30, [159, 0, 101, 580]⟩, 32, 102⟩,
  ⟨⟨11, 9, [840, 138, 0]⟩, 11, 0⟩,
  ⟨⟨6, 5, [939, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 818]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 66]⟩, 3, 67⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [375, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 463]⟩, 2, 464⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [682, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [286, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 63]⟩, 1, 64⟩,
  ⟨⟨0, 0, [0, 376]⟩, 1, 377⟩,
  ⟨⟨0, 0, [0, 657]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 910]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_53142 : allRowsOK certifiedTable 167 2003 50 1087 582 rows_53142 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_53142 : List ℕ := [560,32,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_53142 := compactAnchor certifiedTable 167 2003 50 1087 582 2575135638992578624966121419582646712931938453149713385974449090637775093590548321598889543758201614860144320299163720420569872574500122069928871516467434885882716376190366515200 27682198711885538650505909161936500336707965648575413822156532646749412324478146195812369934552264316928000000 columns_53142 rows_53142
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_53142 : Record (value (fromColumns columns_53142)) :=
  certified_record _ _ _ (pack_53142) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_53142 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_56054 : List RowCertificate := [
  ⟨⟨582, 571, [996, 803, 615, 462, 358, 274, 203, 135, 87, 43, 19, 0, 0, 11, 27, 63, 103, 162, 233, 320, 466, 631, 800, 989]⟩, 582, 0⟩,
  ⟨⟨32, 30, [471, 104, 0, 273, 669]⟩, 33, 274⟩,
  ⟨⟨11, 10, [285, 0]⟩, 11, 0⟩,
  ⟨⟨6, 5, [1055, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 741]⟩, 3, 0⟩,
  ⟨⟨3, 2, [1, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [424, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 420]⟩, 2, 421⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [716, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [318, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 35]⟩, 1, 36⟩,
  ⟨⟨0, 0, [0, 349]⟩, 1, 350⟩,
  ⟨⟨0, 0, [0, 632]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 887]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_56054 : allRowsOK certifiedTable 129 1555 65 1081 604 rows_56054 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_56054 : List ℕ := [582,33,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_56054 := compactAnchor certifiedTable 129 1555 65 1081 604 16201352566753692745514854401961760157955921772699483180469263577987573939220816781213263213414800099021544144812095383822316848228074239997586418275508142017396131241281138554254131200 99564565850580972315010448112564733915482862492121832765941895845102267345193616473236870027109727733495745312768000000 columns_56054 rows_56054
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_56054 : Record (value (fromColumns columns_56054)) :=
  certified_record _ _ _ (pack_56054) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_56054 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_57067 : List RowCertificate := [
  ⟨⟨591, 581, [1197, 1013, 849, 697, 548, 420, 295, 190, 97, 19, 0, 0, 3, 27, 65, 116, 185, 289, 404, 542, 703, 868, 1067]⟩, 590, 20⟩,
  ⟨⟨32, 30, [659, 199, 0, 175, 473]⟩, 34, 474⟩,
  ⟨⟨11, 10, [351, 0, 1132]⟩, 11, 0⟩,
  ⟨⟨6, 5, [1100, 0, 1150]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 699]⟩, 3, 0⟩,
  ⟨⟨3, 2, [33, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [444, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 396]⟩, 2, 397⟩,
  ⟨⟨1, 1, [0, 1103]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1178, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [726, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [330, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 21]⟩, 1, 22⟩,
  ⟨⟨0, 0, [0, 334]⟩, 1, 335⟩,
  ⟨⟨0, 0, [0, 615]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 869]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1099]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_57067 : allRowsOK certifiedTable 97 1172 86 1248 613 rows_57067 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_57067 : List ℕ := [590,34,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_57067 := compactAnchor certifiedTable 97 1172 86 1248 613 6221319385633418014277704090353315900655073960716601541300197213947228392660793643985893073951283238024272951607844627387769669719580508159073184617795126534680114396651957204833586380800 892139252033819593966482659291792903932285573140140350151509931806915350856053484106776904107285084696664064000000 columns_57067 rows_57067
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_57067 : Record (value (fromColumns columns_57067)) :=
  certified_record _ _ _ (pack_57067) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_57067 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_61084 : List RowCertificate := [
  ⟨⟨623, 613, [1020, 837, 660, 528, 398, 291, 195, 127, 74, 31, 0, 0, 29, 61, 101, 151, 205, 269, 344, 437, 540, 665, 810, 987, 1168]⟩, 623, 0⟩,
  ⟨⟨34, 31, [648, 146, 13, 0, 559]⟩, 35, 560⟩,
  ⟨⟨11, 10, [562, 0, 896]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 962]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 571]⟩, 3, 0⟩,
  ⟨⟨3, 2, [133, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [508, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 324]⟩, 2, 325⟩,
  ⟨⟨1, 1, [0, 1023]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [763, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [370, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [22, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 288]⟩, 1, 289⟩,
  ⟨⟨0, 0, [0, 566]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 817]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1045]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_61084 : allRowsOK certifiedTable 23 280 358 1174 646 rows_61084 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_61084 : List ℕ := [623,35,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_61084 := compactAnchor certifiedTable 23 280 358 1174 646 80161089897799027848060000390098762635410982913216977032442621056760983048962265366972233513921013013641707943999249875039329925478959320146841480812000984283898703465476784267455479883781006950400 1104772668379603328355921811587655661970173758186462791414036520682480645381668175224360926989179501467508116277248000000 columns_61084 rows_61084
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_61084 : Record (value (fromColumns columns_61084)) :=
  certified_record _ _ _ (pack_61084) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_61084 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_64319 : List RowCertificate := [
  ⟨⟨651, 639, [1286, 1096, 921, 786, 659, 535, 418, 312, 209, 127, 51, 0, 0, 16, 44, 91, 162, 243, 342, 460, 582, 710, 849, 1001, 1163]⟩, 649, 52⟩,
  ⟨⟨34, 32, [638, 259, 0, 316, 743]⟩, 36, 744⟩,
  ⟨⟨11, 10, [739, 0, 726]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 831]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 480]⟩, 3, 0⟩,
  ⟨⟨3, 2, [214, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [568, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 273]⟩, 2, 274⟩,
  ⟨⟨1, 1, [0, 980]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1258, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [806, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [408, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [56, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 256]⟩, 1, 257⟩,
  ⟨⟨0, 0, [0, 538]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 792]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1022]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1232]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_64319 : allRowsOK certifiedTable 85 1041 97 1327 673 rows_64319 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_64319 : List ℕ := [649,36,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_64319 := compactAnchor certifiedTable 85 1041 97 1327 673 8069279520064753288781506845028627212402115854644102871241973166452563637908671011466074565992951053612067284712347913949047079930146423815900267448056775433261443220961515315843014138363093101826172518400 270064879152244357586833320995746437027088254788306643193248495293664974098838596426923602452309275950759612887382016000000 columns_64319 rows_64319
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_64319 : Record (value (fromColumns columns_64319)) :=
  certified_record _ _ _ (pack_64319) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_64319 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_68869 : List RowCertificate := [
  ⟨⟨687, 674, [1219, 1034, 870, 718, 595, 479, 373, 286, 202, 128, 64, 9, 0, 0, 22, 50, 92, 149, 219, 308, 426, 549, 676, 809, 980, 1170]⟩, 685, 10⟩,
  ⟨⟨34, 32, [1197, 539, 0, 33, 177, 641]⟩, 36, 178⟩,
  ⟨⟨11, 10, [935, 0, 522]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 672]⟩, 7, 673⟩,
  ⟨⟨4, 4, [0, 1233]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 371]⟩, 3, 0⟩,
  ⟨⟨3, 2, [306, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [631, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 211]⟩, 2, 212⟩,
  ⟨⟨1, 1, [0, 919]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [846, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [448, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [96, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 217]⟩, 1, 218⟩,
  ⟨⟨0, 0, [0, 499]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 754]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 984]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1195]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_68869 : allRowsOK certifiedTable 157 1936 52 1291 709 rows_68869 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_68869 : List ℕ := [685,36,11,7,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_68869 := compactAnchor certifiedTable 157 1936 52 1291 709 693145832819213823552500311779961881220854663937990231024879473048466503203530556581400625488742370835851433175821101155699588373285537095612943469741144584741482585035812199122977127886702076914932176867639164928000 42490992493711234190633906916581427647066904309009895233916423006045928431226830466688278235059728026294574177039582009344000000 columns_68869 rows_68869
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_68869 : Record (value (fromColumns columns_68869)) :=
  certified_record _ _ _ (pack_68869) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_68869 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_71903 : List RowCertificate := [
  ⟨⟨708, 695, [1161, 974, 793, 651, 528, 415, 304, 219, 144, 78, 34, 6, 0, 0, 46, 103, 168, 243, 330, 427, 529, 635, 759, 893, 1033, 1175]⟩, 706, 7⟩,
  ⟨⟨36, 33, [922, 189, 38, 0, 287, 889]⟩, 37, 288⟩,
  ⟨⟨11, 10, [1081, 0, 400]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 581]⟩, 7, 582⟩,
  ⟨⟨4, 4, [0, 1170]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 307]⟩, 3, 0⟩,
  ⟨⟨3, 2, [372, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [685, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 175]⟩, 2, 176⟩,
  ⟨⟨1, 1, [0, 898]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [889, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [483, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [123, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 196]⟩, 1, 197⟩,
  ⟨⟨0, 0, [0, 484]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 744]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 979]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1194]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_71903 : allRowsOK certifiedTable 236 2923 35 1250 730 rows_71903 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_71903 : List ℕ := [706,37,11,7,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_71903 := compactAnchor certifiedTable 236 2923 35 1250 730 2180448254382719862736159700774955928689116700280326133461432054993806436189435770693696226817450560724721257181309360896316554734318766036708313435181871272269654529259535437522724594552779551009455766873484815010627584000 10189303453639078994250240698116965911537454998934880445987531365948110834253984685818441591379198861950020774726147729168384000000 columns_71903 rows_71903
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_71903 : Record (value (fromColumns columns_71903)) :=
  certified_record _ _ _ (pack_71903) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_71903 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_74668 : List RowCertificate := [
  ⟨⟨727, 712, [1184, 1037, 899, 767, 638, 528, 427, 332, 241, 158, 109, 70, 33, 3, 0, 0, 6, 30, 57, 93, 136, 217, 308, 408, 513, 631, 764, 944, 1148]⟩, 725, 4⟩,
  ⟨⟨36, 34, [463, 175, 0, 149, 613]⟩, 37, 150⟩,
  ⟨⟨11, 10, [1176, 0, 302]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 505]⟩, 7, 506⟩,
  ⟨⟨4, 4, [0, 1106]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 254]⟩, 4, 255⟩,
  ⟨⟨3, 2, [416, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1219]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [716, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 145]⟩, 2, 146⟩,
  ⟨⟨1, 1, [0, 869]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [909, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [503, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [143, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 178]⟩, 1, 179⟩,
  ⟨⟨0, 0, [0, 466]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 726]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 962]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1177]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_74668 : allRowsOK certifiedTable 223 2771 37 1240 749 rows_74668 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_74668 : List ℕ := [725,37,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_74668 := compactAnchor certifiedTable 223 2771 37 1240 749 1333713330126108669959918313399883442930652885982666899170265170790024920286368051569699375259945439511449768232586709239876016156637603409162682940022071746528331406142493868045899937600368966112919802619659874474340567220224000 2929525880854636904313605200396617408546578974434187083411843471255627884726453425339208634116458726864885674749933454242745548163072000000 columns_74668 rows_74668
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_74668 : Record (value (fromColumns columns_74668)) :=
  certified_record _ _ _ (pack_74668) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_74668 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_78653 : List RowCertificate := [
  ⟨⟨752, 738, [1026, 891, 780, 672, 573, 479, 388, 302, 220, 152, 104, 64, 30, 8, 0, 0, 28, 62, 99, 144, 232, 325, 429, 548, 674, 809, 955]⟩, 751, 9⟩,
  ⟨⟨37, 34, [845, 386, 35, 0, 268, 732]⟩, 38, 269⟩,
  ⟨⟨11, 11, [0, 164]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 389]⟩, 7, 390⟩,
  ⟨⟨4, 4, [0, 990]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 177]⟩, 4, 178⟩,
  ⟨⟨3, 2, [462, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [736, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 102]⟩, 2, 103⟩,
  ⟨⟨1, 1, [0, 806]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [909, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [514, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [163, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 148]⟩, 1, 149⟩,
  ⟨⟨0, 0, [0, 428]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 681]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 911]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_78653 : allRowsOK certifiedTable 79 986 102 1098 776 rows_78653 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_78653 : List ℕ := [751,38,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_78653 := compactAnchor certifiedTable 79 986 102 1098 776 134255979729630194372341565317593233381227418934927448940578557285726832398163071940103912842806964721391163408728272757879574417676393436707152264945592054754018396722618078417289367005047470945038815515364397363533388922897305698304000 796153955133788643526448093974950213407510209273271943358386518667263586218849039198082580420464543587335309927731606043190999887300608000000 columns_78653 rows_78653
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_78653 : Record (value (fromColumns columns_78653)) :=
  certified_record _ _ _ (pack_78653) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_78653 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_81172 : List RowCertificate := [
  ⟨⟨768, 753, [1189, 1027, 871, 718, 574, 472, 376, 292, 221, 159, 106, 64, 30, 13, 2, 0, 0, 8, 22, 45, 70, 109, 152, 216, 289, 389, 496, 618, 760, 941, 1130]⟩, 767, 3⟩,
  ⟨⟨37, 34, [1191, 614, 147, 0, 160, 520, 1171]⟩, 39, 521⟩,
  ⟨⟨11, 11, [0, 88, 1019]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 334]⟩, 7, 335⟩,
  ⟨⟨4, 4, [0, 955]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 138]⟩, 4, 139⟩,
  ⟨⟨3, 2, [506, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1113]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [773, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 79]⟩, 2, 80⟩,
  ⟨⟨1, 1, [0, 796]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [941, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [538, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [182, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 135]⟩, 1, 136⟩,
  ⟨⟨0, 0, [0, 421]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 678]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 911]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1124]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_81172 : allRowsOK certifiedTable 173 2165 47 1214 792 rows_81172 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_81172 : List ℕ := [767,39,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_81172 := compactAnchor certifiedTable 173 2165 47 1214 792 13197899831341566627578665236980685214308180190979107940654634495416090532069022623999975048099295859971636927731624125190593683555260180402059896253211481350539024471420247580733213934064186583781095720422381718424786264676496739366076416000 1031957928920734106927814428545753105862948948175920162368865897022157179822483212311655896435839451284954564539020814990903115267690615994368000000 columns_81172 rows_81172
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_81172 : Record (value (fromColumns columns_81172)) :=
  certified_record _ _ _ (pack_81172) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_81172 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_84935 : List RowCertificate := [
  ⟨⟨791, 779, [955, 777, 617, 496, 382, 295, 213, 155, 107, 68, 34, 7, 0, 0, 8, 29, 52, 89, 142, 205, 280, 359, 451, 553, 670, 801, 962, 1126]⟩, 790, 8⟩,
  ⟨⟨38, 35, [963, 334, 17, 0, 175, 633]⟩, 40, 634⟩,
  ⟨⟨12, 11, [37, 0, 782]⟩, 11, 38⟩,
  ⟨⟨6, 6, [0, 229]⟩, 7, 230⟩,
  ⟨⟨4, 4, [0, 850]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 68]⟩, 4, 69⟩,
  ⟨⟨3, 2, [549, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1031]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [792, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 40]⟩, 2, 41⟩,
  ⟨⟨1, 1, [0, 739]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [942, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [549, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [201, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 108]⟩, 1, 109⟩,
  ⟨⟨0, 0, [0, 387]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 638]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 866]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1073]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_84935 : allRowsOK certifiedTable 44 553 181 1129 816 rows_84935 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_84935 : List ℕ := [790,40,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_84935 := compactAnchor certifiedTable 44 553 181 1129 816 166068012162585774816959117754387107751340972223233309055758488247985070549057689603800774032429207067987429957597385984350223547931685987103244293283289787223473697489727490326578926409503462135298154713651431993347864187233066939730275327803392000 1377651766388226906854919495900492336605882730428776983143203456269301230087748698840665869472778286332409110489237708919656356296704000000 columns_84935 rows_84935
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_84935 : Record (value (fromColumns columns_84935)) :=
  certified_record _ _ _ (pack_84935) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_84935 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_89369 : List RowCertificate := [
  ⟨⟨819, 804, [1105, 973, 842, 717, 602, 495, 393, 302, 233, 177, 129, 88, 50, 20, 2, 0, 0, 12, 32, 60, 96, 141, 194, 260, 333, 409, 492, 583, 681, 792, 913, 1063, 1221]⟩, 817, 21⟩,
  ⟨⟨38, 36, [678, 189, 0, 3, 289, 847]⟩, 41, 848⟩,
  ⟨⟨12, 11, [159, 0, 659]⟩, 11, 160⟩,
  ⟨⟨6, 6, [0, 134, 1156]⟩, 7, 135⟩,
  ⟨⟨4, 4, [0, 772]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 2]⟩, 4, 3⟩,
  ⟨⟨3, 2, [605, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 980]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [832, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 3]⟩, 2, 4⟩,
  ⟨⟨1, 1, [0, 705]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [969, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [574, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [225, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 85]⟩, 1, 86⟩,
  ⟨⟨0, 0, [0, 365]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 617]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 846]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1054]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1245]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_89369 : allRowsOK certifiedTable 103 1300 77 1257 843 rows_89369 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_89369 : List ℕ := [817,41,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_89369 := compactAnchor certifiedTable 103 1300 77 1257 843 33433906928907943951577802980817449452314261367670225333078594414038885120521353459327040082911069740260221572201786228337795841343234988597652125710173223410107101917245790636163102273044128443900620392388178679140492167294483276683765730968339757400064000 14433088478422185206250346878276149940068754917541478657840660725175070314720097783352549238014684999809247724927672624296182868534114243741696000000 columns_89369 rows_89369
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_89369 : Record (value (fromColumns columns_89369)) :=
  certified_record _ _ _ (pack_89369) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_89369 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_94500 : List RowCertificate := [
  ⟨⟨849, 835, [1109, 934, 787, 641, 518, 399, 291, 194, 134, 84, 56, 32, 11, 1, 0, 0, 8, 20, 54, 98, 156, 235, 334, 439, 547, 670, 799, 940, 1084, 1239]⟩, 848, 2⟩,
  ⟨⟨39, 36, [1250, 572, 190, 0, 89, 447, 894]⟩, 42, 895⟩,
  ⟨⟨12, 11, [295, 0, 515]⟩, 11, 296⟩,
  ⟨⟨6, 6, [0, 26, 932]⟩, 7, 27⟩,
  ⟨⟨4, 4, [0, 678]⟩, 4, 0⟩,
  ⟨⟨4, 3, [71, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [664, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 915]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [870, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [38, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 660]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1255]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [991, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [598, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [250, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 59]⟩, 1, 60⟩,
  ⟨⟨0, 0, [0, 337]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 588]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 816]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1023]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1213]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_94500 : allRowsOK certifiedTable 22 279 359 1280 875 rows_94500 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_94500 : List ℕ := [848,42,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_94500 := compactAnchor certifiedTable 22 279 359 1280 875 107698152627875562199970753551606695557867148066404887138892452504458971148705173683099577493438129758094649636740280922620516184470499240152386586732556076780983698943932176881987669388470845523532401444563436072934668435905474855931769861475915252087386651230208000 4486237107885205919070734923558554118288128393683898657627090249555843439434093585381035885816299068725816998392621200285960651356031245037438976000000 columns_94500 rows_94500
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_94500 : Record (value (fromColumns columns_94500)) :=
  certified_record _ _ _ (pack_94500) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_94500 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_97149 : List RowCertificate := [
  ⟨⟨865, 853, [566, 449, 347, 266, 205, 152, 100, 64, 34, 17, 2, 0, 0, 6, 26, 61, 102, 172, 244, 335, 428, 534, 642]⟩, 863, 3⟩,
  ⟨⟨40, 38, [293, 3, 0, 272, 635]⟩, 42, 636⟩,
  ⟨⟨12, 11, [370, 0, 461]⟩, 12, 0⟩,
  ⟨⟨7, 6, [24, 0]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 652]⟩, 4, 0⟩,
  ⟨⟨4, 3, [108, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [59, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 658]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [627, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [270, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 47]⟩, 1, 48⟩,
  ⟨⟨0, 0, [0, 333]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 591]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_97149 : allRowsOK certifiedTable 235 2987 34 687 890 rows_97149 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_97149 : List ℕ := [863,42,12,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
def pack_97149 := compactAnchor certifiedTable 235 2987 34 687 890 4705404087080301896224855536505397600053587610453273789022970511554815422134361508330409273739974181217660639062274033696572099110305758801751204898736530031945698462659692762758629267361883554820146307380606230983897620410334133438896313094457054640532647716681940992000 766700471251243888342794794732037634878677513205332534529478532463726883145786831406269896005314936784551788523884310186718203240503296000000 columns_97149 rows_97149
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_97149 : Record (value (fromColumns columns_97149)) :=
  certified_record _ _ _ (pack_97149) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_97149 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_99503 : List RowCertificate := [
  ⟨⟨878, 866, [725, 598, 486, 380, 302, 227, 170, 116, 73, 33, 5, 0, 0, 2, 9, 25, 60, 102, 150, 202, 267, 351, 444, 541, 646, 785]⟩, 876, 6⟩,
  ⟨⟨40, 38, [460, 89, 0, 183, 456]⟩, 42, 457⟩,
  ⟨⟨12, 11, [426, 0, 394]⟩, 12, 0⟩,
  ⟨⟨7, 6, [71, 0, 818]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 605]⟩, 4, 0⟩,
  ⟨⟨4, 3, [140, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [731, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [77, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 633]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [632, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [279, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 35]⟩, 1, 36⟩,
  ⟨⟨0, 0, [0, 318]⟩, 1, 319⟩,
  ⟨⟨0, 0, [0, 573]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 805]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_99503 : allRowsOK certifiedTable 232 2955 34 818 903 rows_99503 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_99503 : List ℕ := [876,42,12,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0]
def pack_99503 := compactAnchor certifiedTable 232 2955 34 818 903 40575442401433508561972649005318123304883147057719177768080183611217945198025988922360750284713545781615869426524367246360335406222762922214679863716262793707051749269587582223703885219187947453775409000065185520231672954106797074875198523020833885910782579047429958533120000 1804354116504730741608255594233006879577930461885950774068695440525616344426696022737833139862896727072810106654369468764700754412335104000000 columns_99503 rows_99503
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_99503 : Record (value (fromColumns columns_99503)) :=
  certified_record _ _ _ (pack_99503) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_99503 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_107246 : List RowCertificate := [
  ⟨⟨919, 907, [971, 818, 676, 561, 453, 358, 270, 184, 122, 70, 37, 15, 0, 0, 4, 11, 24, 48, 81, 121, 165, 215, 298, 396, 506, 617, 741, 876]⟩, 918, 16⟩,
  ⟨⟨41, 39, [407, 68, 0, 18, 463, 990]⟩, 42, 19⟩,
  ⟨⟨12, 11, [599, 0, 212, 802]⟩, 12, 0⟩,
  ⟨⟨7, 6, [208, 0, 671]⟩, 8, 672⟩,
  ⟨⟨4, 4, [0, 485]⟩, 4, 0⟩,
  ⟨⟨4, 3, [233, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [805, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 791]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [971, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [130, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 576]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [662, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [311, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 2]⟩, 1, 3⟩,
  ⟨⟨0, 0, [0, 283]⟩, 1, 284⟩,
  ⟨⟨0, 0, [0, 537]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 767]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 977]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_107246 : allRowsOK certifiedTable 211 2704 37 994 945 rows_107246 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_107246 : List ℕ := [918,42,12,8,4,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0]
def pack_107246 := compactAnchor certifiedTable 211 2704 37 994 945 223065853612657437174026901407140185178327748754511990868370766484296004292917588709885063151190230861105814043556393305870355969686581301342005639386989724561128790646362307914904503045824033268904772331909163107286760552008194979708724400488940373293320128992315526080494762039705600000 411676777039228956871004734656664804828914786234613751088778449239819703439140599207038681689305892716648816618097065847139428381108124889088000000 columns_107246 rows_107246
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_107246 : Record (value (fromColumns columns_107246)) :=
  certified_record _ _ _ (pack_107246) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_107246 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_111307 : List RowCertificate := [
  ⟨⟨941, 930, [952, 814, 678, 556, 444, 335, 244, 154, 84, 41, 17, 0, 0, 19, 45, 73, 121, 173, 231, 292, 363, 443, 534, 631, 734, 846, 963]⟩, 941, 0⟩,
  ⟨⟨42, 39, [833, 342, 126, 0, 307, 698]⟩, 42, 0⟩,
  ⟨⟨12, 11, [714, 0, 113, 610]⟩, 13, 114⟩,
  ⟨⟨7, 6, [293, 0, 603]⟩, 8, 604⟩,
  ⟨⟨4, 4, [0, 429]⟩, 4, 0⟩,
  ⟨⟨4, 3, [293, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [869, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 764]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [163, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 558]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [697, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [337, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [17, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 270]⟩, 1, 271⟩,
  ⟨⟨0, 0, [0, 530]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 765]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 980]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_111307 : allRowsOK certifiedTable 221 2842 36 989 969 rows_111307 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_111307 : List ℕ := [941,42,13,8,4,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0]
def pack_111307 := compactAnchor certifiedTable 221 2842 36 989 969 2494949338855956104983385943145529886011202106432119096925789278261729781306137103989935359774106106831092160709719345782360686733547484529450612323475756132495041949661866702764574977981631802762400965895509147886787437147547147296459257567648972169241775440834626614137396006405827618406400000 23773620051700221010841614546802093903143667008554747359535088768217323292056071435035512402610878488006193492503183858969542132674608398364672000000 columns_111307 rows_111307
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_111307 : Record (value (fromColumns columns_111307)) :=
  certified_record _ _ _ (pack_111307) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_111307 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_118987 : List RowCertificate := [
  ⟨⟨982, 966, [1210, 1060, 924, 806, 693, 586, 500, 418, 344, 276, 212, 157, 106, 69, 38, 12, 0, 0, 4, 10, 47, 87, 153, 224, 301, 391, 493, 608, 730, 856, 984, 1116]⟩, 982, 0⟩,
  ⟨⟨42, 40, [727, 319, 0, 106, 295, 647, 1079]⟩, 42, 0⟩,
  ⟨⟨13, 11, [868, 27, 0, 350]⟩, 13, 0⟩,
  ⟨⟨7, 6, [395, 0, 485]⟩, 8, 486⟩,
  ⟨⟨4, 4, [0, 334]⟩, 4, 0⟩,
  ⟨⟨4, 3, [363, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [918, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 694]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1053, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [203, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 510]⟩, 2, 511⟩,
  ⟨⟨1, 1, [0, 1118]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1115, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [714, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [359, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [43, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 241]⟩, 1, 242⟩,
  ⟨⟨0, 0, [0, 497]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 729]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 941]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1135]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_118987 : allRowsOK certifiedTable 151 1951 52 1239 1010 rows_118987 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_118987 : List ℕ := [982,42,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_118987 := compactAnchor certifiedTable 151 1951 52 1239 1010 5943655919032362488930022751531953535023503879596348413804934321432765901153629155604309558783536460550591971871269103494775930946429340054260577028033633847176082121697934707494725552256997242048616528660492836896150792093048184120876171180518696958882083595080070625159989430420585370594036193375027200000 3067776390244506999375973686927239744976637905965323244128387037255665776229028191451419924318001082593045033876428018816776579827327059460532681670087610467037184000000 columns_118987 rows_118987
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_118987 : Record (value (fromColumns columns_118987)) :=
  certified_record _ _ _ (pack_118987) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_118987 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_124513 : List RowCertificate := [
  ⟨⟨1010, 997, [1072, 936, 806, 687, 577, 473, 372, 284, 197, 123, 78, 48, 21, 0, 0, 13, 33, 62, 103, 150, 199, 252, 312, 382, 458, 540, 645, 764, 888, 1016]⟩, 1010, 0⟩,
  ⟨⟨43, 41, [544, 60, 0, 21, 203, 465]⟩, 43, 0⟩,
  ⟨⟨13, 12, [145, 0, 229]⟩, 13, 0⟩,
  ⟨⟨7, 6, [484, 0, 390]⟩, 8, 391⟩,
  ⟨⟨4, 4, [0, 256]⟩, 4, 0⟩,
  ⟨⟨4, 3, [423, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [966, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 640]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1083, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [237, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 473]⟩, 2, 474⟩,
  ⟨⟨1, 1, [0, 1079]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [733, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [380, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [64, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 218]⟩, 1, 219⟩,
  ⟨⟨0, 0, [0, 473]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 705]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 916]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_124513 : allRowsOK certifiedTable 147 1907 53 1084 1038 rows_124513 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_124513 : List ℕ := [1010,43,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_124513 := compactAnchor certifiedTable 147 1907 53 1084 1038 2393231980398826955209838414096781968617269351955822323591906359435782632026138052659306687965826122620786250558804942642997055962143907203866754106014999927655618874947148896196859906822438325790094128060174695785427793780387875601689031195564892102024988040113157172165540253565195158613508644673694408166604800000 2046883184907608349721661185433543588287217073055447216813063874864643621491906226949308157584238039327275456106864847912441906758783504284624844487503872000000 columns_124513 rows_124513
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_124513 : Record (value (fromColumns columns_124513)) :=
  certified_record _ _ _ (pack_124513) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_124513 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_126398 : List RowCertificate := [
  ⟨⟨1019, 1004, [1019, 863, 719, 604, 505, 408, 316, 247, 191, 140, 100, 71, 48, 26, 9, 0, 0, 5, 17, 52, 100, 154, 212, 278, 355, 449, 553, 658, 774, 891, 1012]⟩, 1019, 0⟩,
  ⟨⟨44, 41, [644, 121, 19, 0, 140, 360, 1039]⟩, 44, 0⟩,
  ⟨⟨13, 12, [173, 0, 199]⟩, 13, 0⟩,
  ⟨⟨7, 6, [505, 0, 366]⟩, 8, 367⟩,
  ⟨⟨4, 4, [0, 237]⟩, 4, 0⟩,
  ⟨⟨4, 3, [437, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [976, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 626]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [245, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 463]⟩, 2, 464⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [737, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [384, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [70, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 212]⟩, 1, 213⟩,
  ⟨⟨0, 0, [0, 466]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 697]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 908]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_126398 : allRowsOK certifiedTable 209 2714 37 1044 1048 rows_126398 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_126398 : List ℕ := [1019,44,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_126398 := compactAnchor certifiedTable 209 2714 37 1044 1048 1838002160946299101601155902026328551898062862302071544518584084046681061396074024442347536357754462172763840429162195949821738978926520732569667153419519944439515295959410352279188408439632634206792290350214166363208545623337888462097175958193837134355190814806904708223134914738069881815174639109397305471952486400000 29364809707008900949401371212630858807118582115802243981376880194152500288383414619949408054366608170436665006889733698185817135940246619933549213105315297360474112000000 columns_126398 rows_126398
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_126398 : Record (value (fromColumns columns_126398)) :=
  certified_record _ _ _ (pack_126398) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_126398 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_130289 : List RowCertificate := [
  ⟨⟨1040, 1024, [928, 809, 695, 587, 492, 414, 345, 278, 221, 165, 114, 68, 42, 21, 3, 0, 0, 1, 7, 26, 50, 86, 145, 213, 287, 368, 458, 551, 671, 796, 925]⟩, 1038, 4⟩,
  ⟨⟨44, 41, [950, 324, 121, 0, 40, 160, 740]⟩, 45, 41⟩,
  ⟨⟨13, 12, [246, 0, 128, 957]⟩, 13, 0⟩,
  ⟨⟨7, 6, [562, 0, 312]⟩, 8, 313⟩,
  ⟨⟨4, 4, [0, 193]⟩, 4, 0⟩,
  ⟨⟨4, 3, [477, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 599]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [267, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 446]⟩, 2, 447⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [755, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [400, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [83, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 200]⟩, 1, 201⟩,
  ⟨⟨0, 0, [0, 456]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 689]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 901]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_130289 : allRowsOK certifiedTable 173 2252 45 1006 1067 rows_130289 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_130289 : List ℕ := [1038,45,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_130289 := compactAnchor certifiedTable 173 2252 45 1006 1067 1445463715437319895070400238342369615726297372925942728898839118384999480475837287190244257712901557195451012556386884085210209828675141552756228478798019908945456893231951002163626698425997171784516074484699627281350822951652862299024006283154295725245221422870223683497336437267289773295671421784081541736918537784524800000 982380437133398035546337345568677247206621399774278644998373728729274463586515893046468076904594412310485179384314642805109046375359962174650911763498782038306816000000 columns_130289 rows_130289
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_130289 : Record (value (fromColumns columns_130289)) :=
  certified_record _ _ _ (pack_130289) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_130289 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_132318 : List RowCertificate := [
  ⟨⟨1049, 1035, [951, 835, 726, 620, 527, 438, 351, 267, 197, 132, 78, 47, 25, 9, 0, 0, 2, 32, 65, 104, 145, 197, 252, 321, 394, 499, 615, 738, 867]⟩, 1048, 10⟩,
  ⟨⟨45, 42, [436, 183, 12, 0, 66, 586]⟩, 46, 67⟩,
  ⟨⟨13, 12, [279, 0, 89, 869]⟩, 13, 0⟩,
  ⟨⟨7, 6, [583, 0, 279]⟩, 8, 280⟩,
  ⟨⟨4, 4, [0, 167]⟩, 4, 0⟩,
  ⟨⟨4, 3, [490, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 576]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [275, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 429]⟩, 2, 430⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [752, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [402, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [89, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 190]⟩, 1, 191⟩,
  ⟨⟨0, 0, [0, 443]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 673]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 882]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_132318 : allRowsOK certifiedTable 59 769 131 978 1078 rows_132318 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_132318 : List ℕ := [1048,46,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_132318 := compactAnchor certifiedTable 59 769 131 978 1078 2220232266911723358828134766093879729755592764814248031588616885839359202010886073124215179847016791852212755286610253954882882296845017425033566943433758580140221788004276739323330608782331655861016690408498627504154864053738796491300873650924998233976660105528663577851908767642557091782151303860349248107906874037030092800000 27263833182206204426265180702133626282460165634695292607095198660867828332608037203788395564524525044622752099595872933806808050422846303351643028198936133513216000000 columns_132318 rows_132318
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_132318 : Record (value (fromColumns columns_132318)) :=
  certified_record _ _ _ (pack_132318) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_132318 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_135903 : List RowCertificate := [
  ⟨⟨1067, 1054, [755, 634, 525, 418, 325, 237, 181, 135, 97, 64, 40, 18, 0, 0, 8, 25, 55, 88, 129, 183, 241, 301, 371, 447, 537, 632, 735, 841]⟩, 1066, 1⟩,
  ⟨⟨46, 42, [749, 401, 135, 28, 0, 426]⟩, 46, 0⟩,
  ⟨⟨13, 12, [347, 0, 22, 737]⟩, 14, 23⟩,
  ⟨⟨7, 6, [636, 0, 227]⟩, 8, 228⟩,
  ⟨⟨4, 4, [0, 124]⟩, 4, 0⟩,
  ⟨⟨4, 3, [527, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 549]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [296, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 411]⟩, 2, 412⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [768, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [416, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [102, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 179]⟩, 1, 180⟩,
  ⟨⟨0, 0, [0, 433]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 664]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_135903 : allRowsOK certifiedTable 219 2861 35 844 1096 rows_135903 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_135903 : List ℕ := [1066,46,14,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_135903 := compactAnchor certifiedTable 219 2861 35 844 1096 776027423169742410902190080163885343836066812985954981323688513228630638202588958337432352141088493177741947362470877883665091062432186997157332497092665612309704400526124162070900238811514066125373812387260618944598896910004404089887434963130776982730103448938274646603214362646520648357520361865556524394665519450084288862617600000 183850750799332498895503805986922679538557367521466424729004883084911632647425931866536853639332610425011348084822196014948189648800589621245824861491756437504000000 columns_135903 rows_135903
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_135903 : Record (value (fromColumns columns_135903)) :=
  certified_record _ _ _ (pack_135903) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_135903 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_145044 : List RowCertificate := [
  ⟨⟨1116, 1106, [547, 449, 357, 291, 230, 173, 122, 81, 50, 24, 0, 0, 2, 9, 19, 32, 58, 94, 133, 176, 228, 287, 367, 457, 552]⟩, 1116, 0⟩,
  ⟨⟨46, 44, [589, 255, 0, 202]⟩, 46, 0⟩,
  ⟨⟨14, 12, [647, 137, 0, 556]⟩, 14, 0⟩,
  ⟨⟨7, 7, [0, 104]⟩, 8, 105⟩,
  ⟨⟨4, 4, [0, 23]⟩, 5, 24⟩,
  ⟨⟨4, 3, [616, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 486]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [346, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 368]⟩, 2, 369⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [450, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [133, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 151]⟩, 1, 152⟩,
  ⟨⟨0, 0, [0, 408]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 641]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_145044 : allRowsOK certifiedTable 214 2811 36 650 1146 rows_145044 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_145044 : List ℕ := [1116,46,14,8,5,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_145044 := compactAnchor certifiedTable 214 2811 36 650 1146 1048475044144961440679964258833637584793382833738153906021659979360344042198131896040285583984557237796440620363677447989572799162223103795437666474376093149062966675616402286490656228184909777915859265643806419707474570819501619921142995480888838322723073904991019895565088407225145289988143653542947975420291979274186053420326991887023871098880000 46545396870625720242137359435600285244914171595248480028501973784388972424220580084826300120173929235258841325752021571837932909247842181979487641726976000000 columns_145044 rows_145044
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_145044 : Record (value (fromColumns columns_145044)) :=
  certified_record _ _ _ (pack_145044) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_145044 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_150959 : List RowCertificate := [
  ⟨⟨1151, 1141, [487, 401, 326, 255, 195, 136, 91, 63, 38, 15, 0, 0, 6, 16, 38, 63, 90, 121, 171, 226, 293, 364, 441, 525]⟩, 1150, 16⟩,
  ⟨⟨46, 45, [409, 0, 45, 521]⟩, 47, 46⟩,
  ⟨⟨14, 13, [247, 0, 444]⟩, 14, 0⟩,
  ⟨⟨7, 7, [0, 18]⟩, 8, 19⟩,
  ⟨⟨5, 4, [46, 0]⟩, 5, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 439]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [377, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 336]⟩, 2, 337⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [469, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [153, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 131]⟩, 1, 132⟩,
  ⟨⟨0, 0, [0, 387]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_150959 : allRowsOK certifiedTable 157 2070 49 550 1181 rows_150959 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_150959 : List ℕ := [1150,47,14,8,5,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_150959 := compactAnchor certifiedTable 157 2070 49 550 1181 27018996151648594025408942964836115188424037128679058722666122473908275963296522674724990890283608232254845418007677592447736728477546576742109509084005652476850569499061730769941946657797405621155431514072349745590719010528372259481987587179360121645162576519164649750824340890284374776085079318301496515157395434522433498757680230684949118846055093370880000 1497285565592506489388731211072826419156822310924610748857971252571751394002860497164229113369402282198935082536287654820571328359618544461905764175872000000 columns_150959 rows_150959
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_150959 : Record (value (fromColumns columns_150959)) :=
  certified_record _ _ _ (pack_150959) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_150959 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_155085 : List RowCertificate := [
  ⟨⟨1177, 1160, [761, 675, 593, 516, 448, 384, 322, 268, 216, 167, 120, 91, 63, 39, 19, 5, 0, 0, 11, 30, 59, 93, 133, 177, 250, 333, 427, 525, 626, 733, 841]⟩, 1176, 1⟩,
  ⟨⟨47, 45, [538, 43, 0, 382]⟩, 47, 0⟩,
  ⟨⟨14, 13, [308, 0, 376]⟩, 14, 0⟩,
  ⟨⟨8, 7, [30, 0]⟩, 8, 0⟩,
  ⟨⟨5, 4, [86, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [700, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 409]⟩, 3, 410⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [393, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 315]⟩, 2, 316⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [830, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [478, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [163, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 118]⟩, 1, 119⟩,
  ⟨⟨0, 0, [0, 373]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 604]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 814]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_155085 : allRowsOK certifiedTable 211 2788 36 846 1207 rows_155085 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_155085 : List ℕ := [1176,47,14,8,5,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_155085 := compactAnchor certifiedTable 211 2788 36 846 1207 2039865905427197481272678960037311591026818467249407632900841346822460795107252248332415107439441784573629688810362934820850415121605175306283263883003462395712756518939467045075230559422553212555824798381594830891942431957233489865818092367421299761822255556203490607952667653282699656694989545451246320711193037410785256444319998001090486921504716722225398415360000 60010040898516168070399414483297186422482134613374597600794080148774208056553538983189328569617879425370586302691264994254956715180920017363981298271197081882126936546135427338240000000 columns_155085 rows_155085
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_155085 : Record (value (fromColumns columns_155085)) :=
  certified_record _ _ _ (pack_155085) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_155085 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_163854 : List RowCertificate := [
  ⟨⟨1231, 1220, [740, 636, 536, 449, 367, 286, 213, 146, 92, 43, 21, 0, 0, 1, 20, 42, 67, 99, 140, 182, 229, 280, 336, 408, 486, 564, 651, 743]⟩, 1231, 0⟩,
  ⟨⟨47, 46, [290, 0, 132, 399, 734]⟩, 48, 133⟩,
  ⟨⟨14, 13, [480, 0, 198]⟩, 14, 0⟩,
  ⟨⟨8, 7, [166, 0]⟩, 8, 0⟩,
  ⟨⟨5, 4, [196, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [787, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 333]⟩, 3, 334⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [442, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 264]⟩, 2, 265⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [508, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [195, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 86]⟩, 1, 87⟩,
  ⟨⟨0, 0, [0, 340]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 570]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 780]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
theorem rowOK_163854 : allRowsOK certifiedTable 215 2858 35 819 1262 rows_163854 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_163854 : List ℕ := [1231,48,14,8,5,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0]
def pack_163854 := compactAnchor certifiedTable 215 2858 35 819 1262 110240871978812472129745576892836642216909679895962592796142622574740506252393749023945990946459216964878757327758417106151497607166104270618493788121364268247652969539195147908247167800239255257574590644493402582855208468010528738184405838765155030107496250077273794791497668799155556651782520740039991879258675538157084427459422203655359733668188498617097341280711699384206622720000 318772381693573181072619603782038766926363071143511041958293776663642276456291731217489209560895468103339885503383354176562577354427895195354220052075140382863360000000 columns_163854 rows_163854
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem record_163854 : Record (value (fromColumns columns_163854)) :=
  certified_record _ _ _ (pack_163854) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_163854 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure
/-- The positive certificates used to establish chain minimality wherever two prime extensions
survive the local comparisons. Widths are in increasing exponent order, padded to 20. -/
def witnessedAnchors : List {ws : List ℕ // Record (value (fromColumns ws))} := [
  ⟨columns_3,record_3⟩,
  ⟨columns_6,record_6⟩,
  ⟨columns_8,record_8⟩,
  ⟨columns_14,record_14⟩,
  ⟨columns_21,record_21⟩,
  ⟨columns_23,record_23⟩,
  ⟨columns_37,record_37⟩,
  ⟨columns_50,record_50⟩,
  ⟨columns_80,record_80⟩,
  ⟨columns_99,record_99⟩,
  ⟨columns_107,record_107⟩,
  ⟨columns_109,record_109⟩,
  ⟨columns_143,record_143⟩,
  ⟨columns_166,record_166⟩,
  ⟨columns_221,record_221⟩,
  ⟨columns_253,record_253⟩,
  ⟨columns_304,record_304⟩,
  ⟨columns_357,record_357⟩,
  ⟨columns_398,record_398⟩,
  ⟨columns_485,record_485⟩,
  ⟨columns_584,record_584⟩,
  ⟨columns_704,record_704⟩,
  ⟨columns_793,record_793⟩,
  ⟨columns_943,record_943⟩,
  ⟨columns_949,record_949⟩,
  ⟨columns_1192,record_1192⟩,
  ⟨columns_1197,record_1197⟩,
  ⟨columns_1609,record_1609⟩,
  ⟨columns_2082,record_2082⟩,
  ⟨columns_2444,record_2444⟩,
  ⟨columns_2624,record_2624⟩,
  ⟨columns_2982,record_2982⟩,
  ⟨columns_3338,record_3338⟩,
  ⟨columns_3571,record_3571⟩,
  ⟨columns_3970,record_3970⟩,
  ⟨columns_4337,record_4337⟩,
  ⟨columns_4814,record_4814⟩,
  ⟨columns_4992,record_4992⟩,
  ⟨columns_5236,record_5236⟩,
  ⟨columns_5878,record_5878⟩,
  ⟨columns_6661,record_6661⟩,
  ⟨columns_7060,record_7060⟩,
  ⟨columns_8055,record_8055⟩,
  ⟨columns_9179,record_9179⟩,
  ⟨columns_9749,record_9749⟩,
  ⟨columns_10935,record_10935⟩,
  ⟨columns_11146,record_11146⟩,
  ⟨columns_12415,record_12415⟩,
  ⟨columns_13550,record_13550⟩,
  ⟨columns_13559,record_13559⟩,
  ⟨columns_14056,record_14056⟩,
  ⟨columns_15681,record_15681⟩,
  ⟨columns_16282,record_16282⟩,
  ⟨columns_17443,record_17443⟩,
  ⟨columns_19508,record_19508⟩,
  ⟨columns_20710,record_20710⟩,
  ⟨columns_22135,record_22135⟩,
  ⟨columns_22372,record_22372⟩,
  ⟨columns_24049,record_24049⟩,
  ⟨columns_25241,record_25241⟩,
  ⟨columns_26043,record_26043⟩,
  ⟨columns_27539,record_27539⟩,
  ⟨columns_29142,record_29142⟩,
  ⟨columns_30656,record_30656⟩,
  ⟨columns_32096,record_32096⟩,
  ⟨columns_33966,record_33966⟩,
  ⟨columns_34868,record_34868⟩,
  ⟨columns_36403,record_36403⟩,
  ⟨columns_40772,record_40772⟩,
  ⟨columns_43038,record_43038⟩,
  ⟨columns_44115,record_44115⟩,
  ⟨columns_47900,record_47900⟩,
  ⟨columns_51287,record_51287⟩,
  ⟨columns_53142,record_53142⟩,
  ⟨columns_56054,record_56054⟩,
  ⟨columns_57067,record_57067⟩,
  ⟨columns_61084,record_61084⟩,
  ⟨columns_64319,record_64319⟩,
  ⟨columns_68869,record_68869⟩,
  ⟨columns_71903,record_71903⟩,
  ⟨columns_74668,record_74668⟩,
  ⟨columns_78653,record_78653⟩,
  ⟨columns_81172,record_81172⟩,
  ⟨columns_84935,record_84935⟩,
  ⟨columns_89369,record_89369⟩,
  ⟨columns_94500,record_94500⟩,
  ⟨columns_97149,record_97149⟩,
  ⟨columns_99503,record_99503⟩,
  ⟨columns_107246,record_107246⟩,
  ⟨columns_111307,record_111307⟩,
  ⟨columns_118987,record_118987⟩,
  ⟨columns_124513,record_124513⟩,
  ⟨columns_126398,record_126398⟩,
  ⟨columns_130289,record_130289⟩,
  ⟨columns_132318,record_132318⟩,
  ⟨columns_135903,record_135903⟩,
  ⟨columns_145044,record_145044⟩,
  ⟨columns_150959,record_150959⟩,
  ⟨columns_155085,record_155085⟩,
  ⟨columns_163854,record_163854⟩]
def anchorWidths : List (List ℕ) := witnessedAnchors.map Subtype.val
theorem anchorWidths_sound (ws : List ℕ) (hw : ws ∈ anchorWidths) : Record (value (fromColumns ws)) := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
  exact w.property
end HCNAnchors
end

section
namespace HCNStructure
open HCNEnvelope
def block0 := expandChunk 0 [0,33,16777216,34,35,17592193875968,39582418599969,17592210653184,36,37,23058430096438329344,137197659048214790178,23058431664095002624,38,41911002535639900028928,41911002535639900028928,41911002537675714461729,41911002535639916806144,41911002535468101271587,41911002575054848393249,39,68908771719093795798810624,68908771719093795798810624,40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check0 : block0.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links0 : linked block0 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block1 := expandChunk 309636199371819598603100171 [23985088261155245585128292352,23985088261154986096030908450,23985088261154856022308847616,23985088261154856022308847616,23985088261154856022308847616,41,20599322253708728738829438943232,18222477378280798800138811211809,7764359926397905793584259268608,7764359926397905793584259268608,20837006741251520787102058938404,7764359926398454524656965681152,7764359926398454523402835230720,18222477378280797646515108577317,20916234904071309325113104039936,18222477378588627690310797885473,7764359926400210928868761567232,7764359926400210928868761567232,7764359926400210928868761567232,21233147553960040134117993480227,19410899816017822006928644112384,19410899816017822006928644112384,7685131763906699216251395375104,7685131764020838445204396572706]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check1 : block1.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links1 : linked block1 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block2 := expandChunk 634134936313522566744758038555 [396140812594380137304380440576,396140812594380137304380440576,396140812594380137304380440576,7685131763906699217900656394273,396140812573627550218403741696,396140812573627550218403741696,7685131763885946630814679695393,7764359926400211637065912188928,7764359926400211637065912188928,7764359926400211637065912188928,7764359926400211637065912188928,42,43,3136147302555036153958160156349136896,4153837486827862369150137436876275712,4153837486827862369150137436876275712,4153837486827862357620922304908460032,4153837486827862357620922304908460032,4153837486827862357620922304908460032,4153837486827862357620091074111340577,44,2243736856884937993565389870236919889920,2243736856884937993565389870236919889920,2243736856884937993565389870236919889920]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check2 : block2.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links2 : linked block2 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block3 := expandChunk 5447177625434934817180231032397692422189 [2243736856884937993565389870236919889920,2243736856884937993565389870236916809728,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621870494786544205860,850705917302346158833995840717428457472,850705917302346158833995839334448988160,850705917302346158833995839334448988160,850705917302346158833995839334448988160,850705917302346158834094918526251139072,850705917302346158834094918525949149184,850705917302346158890588072251684651008,850705917302346158890588072251684651008,850705917302346158890588072251684651008,850705917302346158890588072251679047713,2477680984143083187196794815409727504384,850705917302346158762534973626585743360,850705917302346158762534973626585743360,850705917302346158762534973626585743360,850705917302346158762534973629823746048,850705917302346158890588072251679047713]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check3 : block3.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links3 : linked block3 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block4 := expandChunk 5447177625434934817180231049989878470722 [2477680984143083187196794815409727504384,2477680984143083187196794815409727504384,2892400118827976939670835718222013005858,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387262140085218681290790,467888254516290488793523871382558801920,467888254516290488793523871382558801920,467888254516290488793523871382558801920,1573805947009340495049491345535805489152,1573805947009340495049540885131706564608,1573805947009340393518107559371927978023,1573805947009396306337751125945103024128,1573805947009396306337424614972118663168,1573805947009396306337424614972118663168,1573805947009422902705456135599873327139,850705917302402071478150568245982035968,850705917302402071478150568245982035968,850705917302402071477754251478773432320,850705917302402071477754251478773432320,850705917302402071477754251478773432320]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check4 : block4.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links4 : linked block4 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block5 := expandChunk 5447177625434934968369745478121957644374 [850705917302356736759518701748177862689,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,45,381116250951451081496831726826801684021248,1105237127759208180406157130930428719923200,1105237127759208180406157130930428719923200,1105237127759208180406156808923055362932736,1105237127759208180406156808923055362932736,1105237127759208180406156808923055362932736,1105237127759208180406156808923054621065250,1350240431942283865032842883508551901282304,1350240431942283865032842883508551901282304,1491797896581394234401535405874581931556897,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409163769842008064,381116250951451081496831404818542838677537,381116250951451081496831818991997357686784,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check5 : block5.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links5 : linked block5 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block6 := expandChunk 11155819776890746505736228881802302714835049 [381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831404819161313968161,381116250951451081496831440689628663840768,381116250951451081496831440689628663840768,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440691071767576576,381116250951451081496831440849401441943585,381116250951451081496831440821570059173888,381116250951451081496831440821570059173888,381116250951451081496831441432898524217344]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check6 : block6.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links6 : linked block6 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block7 := expandChunk 11155819776890746505736228881802302714839167 [381116250951451081496831441432898524217344,381116250951451081496831441432898524217344,381116250951451081496831441432898524217344,381116250951451081496831441432898524217344,381116250951451081496831440495418810564644,266781375666015757773137952954893356826624,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625726255104,266781375666015757773137536369625726255104,266781375666015757773137536369625726255104,266781375666015757773137536369625720160289,266781375666015757773137585910174384979968]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check7 : block7.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links7 : linked block7 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block8 := expandChunk 11155819776890746505736228881819894900885653 [266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585909220902240256,266781375666015757773137585909220902240256,266781375666015757773137585909220902240256,266781375666015757773137585909220902240256,266781375666015757773137536369625001164800,266781375666015757773137536369625001164800,266781375666015757773137536369625001164800,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369624998740001,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710812839936]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check8 : block8.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links8 : linked block8 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block9 := expandChunk 11155819776890746505736228881819894900887724 [947346109507892684699886800772757330100224,947346109507892684699886800772757330100224,947346109507892733359151040261581587873826,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,46,345661550577224658696221485158014057260285952,345661550577224658696221485158014057260285952,345661550577224658744880749730770430770282530,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check9 : block9.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links9 : linked block9 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block10 := expandChunk 22847118903072248843438311740073742077033222337 [365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238916796208757342241,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check10 : block10.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links10 : linked block10 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block11 := expandChunk 22847118903072248843438311740073742077033224408 [345661550577224658696221485158014057258713088,345661550577224658696221484865278861692108837,47,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735890337767697007822080311336,401056601650374726585424967762378912373458337792,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check11 : block11.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links11 : linked block11 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block12 := expandChunk 46790899513491965631361662443670987744932618344685 [155569998504949627043399781016664927775695568929,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454054945,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,403911097035786646363944245221813694036602519587,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check12 : block12.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links12 : linked block12 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block13 := expandChunk 46790899513491965631361662443670987744941208283394 [266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215430481858304933921,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,189823943129892664188798644194590074814527045632,189823943129892664188798644194590074814527045632,189823943129892664188798644194590074814527045632,189823943129892664188798644329977288960004587554]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check13 : block13.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links13 : linked block13 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block14 := expandChunk 46790899513491965631361662443670987744941212479768 [178405961588244985139558643914463246784678363136,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113875207202844555274700718113,178405961588244985139558643914440729061419417600,178405961588244985139558643914440729061419417600,178405961588244985132285746181186892047843328041,178405961588244985528426558898078637789271851008,178405961588244985528426558898078637789271851008,178405961588244985528426558898078637789271851008,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check14 : block14.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links14 : linked block14 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block15 := expandChunk 46790899513491965631995487743785102445689564084526 [142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595995790960360974504865347472982049,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,48,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check15 : block15.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links15 : linked block15 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block16 := expandChunk 95827762203631545613028684684638109078616884700561732 [76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,49,4863877449037244911782734633067736264337456387293184,4863877449037244911782734633067736264337456387293184,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911800481741470798889985560833392640,4863877449037244911800481741470798889985560833392640,94284393627491209059174734546383859165287040853999649,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check16 : block16.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links16 : linked block16 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block17 := expandChunk 196255256993037405415481448159924213612277224524201642330 [4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603366215713,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473542454174810701824]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check17 : block17.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links17 : linked block17 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block18 := expandChunk 196255256993037405415481448159924213612277224524201644401 [4863877449037244911782734633067473542454174810701824,4863877449037244911782734633067473542454174810701824,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603366215713,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,94284393627491209059179012867159499397170673542496291,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check18 : block18.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links18 : linked block18 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block19 := expandChunk 196255256993037405415481448159924213612277224532791581063 [4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043830410843500102811681,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290359841,4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473398431345710170112]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check19 : block19.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links19 : linked block19 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block20 := expandChunk 196255256993037405415481448159924213612277224532791585181 [4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473397824415291637760,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290359841,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473780630383618129920,4863877449037244911782734633067473780630383618129920,4863877449037244911782734633067473397824415291637760,4863877449037244911782734633067473397824415291637760,4863877449037244911782734633067473397824415291637760]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check20 : block20.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links20 : linked block20 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block21 := expandChunk 196255256993037405415481448159924213612277224532791587252 [4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911781863123279789889414943503024170]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check21 : block21.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links21 : linked block21 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block22 := expandChunk 196255256993037405415482746234138847319184357156873892299 [2619010934096978031043595988519796079991411704168448,2619010934096978031043595988519796079991411704168448,2619010934096978031043595988519796079991411704168448,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500902384528439738368,28434975855910047179694383184290500902384528355491874,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check22 : block22.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links22 : linked block22 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block23 := expandChunk 196255256993037405415482746234138847319184357156878086626 [20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871580210357809115562022,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,28434975855910047179694383184360014723590886015631360,28434975855910047179694383184360014723590886015631360]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check23 : block23.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links23 : linked block23 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block24 := expandChunk 196255256993037405415482746234138847392971333451716293113 [28434975855910047179694383184371820639798060128665600,28434975855910047179694383184371820639798060128665600,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765899639969021952,28434975855910047179694383184371820765899639969021952,28434975855910047179694383184371820765899639969021952,28434975855910047179694383184371820766453793829421056,28434975855910047179694383184371820766453793829421056,28434975855910047179694383184371820766453792686211106,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check24 : block24.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links24 : linked block24 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block25 := expandChunk 196255256993037405415482746234138847392971333451720487440 [20203798634462401943478804183968979231039687787315200,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,108501881555446232659245924370190388365810716897181729,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check25 : block25.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links25 : linked block25 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block26 := expandChunk 196255256993037405415482746234138847392971333451720489511 [2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951934245966708769,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check26 : block26.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links26 : linked block26 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block27 := expandChunk 196255256993037405415482746234138847392971333451720491582 [2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021727147604049953,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021727147604049953,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check27 : block27.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links27 : linked block27 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block28 := expandChunk 196255256993037405415482746234138847392971333451720495700 [2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check28 : block28.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links28 : linked block28 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block29 := expandChunk 196255256993037405415482746234138847392971333451720495724 [2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021727147604049953,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check29 : block29.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links29 : linked block29 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block30 := expandChunk 196255256993037405415482746234138847392971333451720497795 [2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150198305,2619010934096978030313429242961209346881807041953792,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check30 : block30.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links30 : linked block30 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block31 := expandChunk 196255256993037405415482746234138847392971333451720499866 [2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978039724467298925719345314416395288576,2619010934096978039724467298925719345314390607921187,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check31 : block31.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links31 : linked block31 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block32 := expandChunk 196255256993037405415482746234138847392971333460310434481 [2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942888993,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check32 : block32.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links32 : linked block32 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block33 := expandChunk 196255256993037405415482746234138847392971333460310436552 [2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697402842849464025125,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584096210418488525700792320,6360455125664089500428084584096210418488525700792320,6360455125664089500428084584096210418488525700792320]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check33 : block33.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links33 : linked block33 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block34 := expandChunk 196255256993037405415482746234138847393007362257329400543 [6360455125664089500428084584096210418488525700792320,22448665149402668824014247222637053898861031133872128,22448665149402668824014247222637053898861031133872128,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572430515966836769,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check34 : block34.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links34 : linked block34 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block35 := expandChunk 196255256993037405415482746234138847393007362257329402614 [6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222637053898861031133872128,22448665149402668824014247222637053898861031133872128,22448665149402668824014247222637053898812652622184481,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check35 : block35.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links35 : linked block35 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block36 := expandChunk 196255256993037405415482746234138847393007362257329404685 [6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629243224459051041,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,22448665149402668824014247222604587629383566811693056]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check36 : block36.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links36 : linked block36 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block37 := expandChunk 196255256993037405415482746234138847393007362257329406756 [22448665149402668824014247222604587629383566811693056,22448665149402668824014247222604587629383961948684288,22448665149402668824014247222604587629383961948684288,22448665149402668824014247222604587629383961948684288,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961947406369,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check37 : block37.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links37 : linked block37 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block38 := expandChunk 196255256993037405415482746234138847393007362257329408827 [12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146854306054144,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854304776225,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check38 : block38.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links38 : linked block38 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block39 := expandChunk 196255256993037405415482746234138847393007362257329410898 [12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459151007778,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,71087439639775117942319656285966274773706087252131840]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check39 : block39.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links39 : linked block39 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block40 := expandChunk 196255256993037405415482746234138847393007362257333605225 [71087439639775117942319656285966274773706087252131840,71087439639775117942319656285966274773706087252131840,71087439639775117942319656285966274773706087252131840,50,12259964326927110866867506383948254516239141141615149056,12259964326927110866867506383948254516239141141615149056,12259964326927110866867506383948254516239141141615149056,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check40 : block40.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links40 : linked block40 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block41 := expandChunk 401930766321740606290906005831524789477943755807955542430592 [12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021738373120,12259964326927110866867506383948236217069020021738373120,12259964326927110866867506383948236217069020021738373120,12259964326927110866867506383948236217069019875686481955,19730880088648319051363961363475534835025589602804596736]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check41 : block41.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links41 : linked block41 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block42 := expandChunk 401930766321740606290906005831524789477943755807964132365207 [19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408666472448,19730880088648319051363961363475534835025578023555432482,16282765121700069120057680552387339171883391058511429632]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check42 : block42.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links42 : linked block42 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block43 := expandChunk 401930766321740606290906005831524789477943755807964136559534 [16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check43 : block43.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links43 : linked block43 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block44 := expandChunk 401930766321740606290906005831524789477943755807964136559558 [16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287329615014907030306816,16282765121700069120057680552387287329615014907030306816,16282765121700069120057680552387287329615014907030306816,16282765121700069120057680552387287329615014907030306816,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935700813368915560088836785309745195,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check44 : block44.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links44 : linked block44 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block45 := expandChunk 401930766321740606290908664287516359309689563422084697248733 [5363734393030611005251135591864805681424334721382940672,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570021028991860769,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check45 : block45.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links45 : linked block45 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block46 := expandChunk 401930766321740606290908664287516359309689563422084697250804 [6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481302986766755561505,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check46 : block46.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links46 : linked block46 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block47 := expandChunk 401930766321740606290908664287516359309689563422084697252875 [6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481302986766755561505,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481302986766755889152,6129982163463555434139540481362000481302986766755889152,6129982163463555434139540481362000481302986766755561505,31990844415575429921719717680698159168677522726092865536,31990844415575429921719717680698159168677522726092865536,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check47 : block47.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links47 : linked block47 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block48 := expandChunk 401930766321740606290908664287516359309689563422084697256993 [31990844415575429921719717680698159168676484787116244992,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724771782690,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check48 : block48.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links48 : linked block48 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block49 := expandChunk 401930766321740606290908664287516359309689563422084701451320 [5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check49 : block49.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links49 : linked block49 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block50 := expandChunk 401930766321740606290908664287516359309689563422084701451344 [5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,56510773069429651658111726106672895351085495421367222308,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check50 : block50.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links50 : linked block50 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block51 := expandChunk 401930766321740606290908664287516359309689563439676887495783 [6129982163463555434638000979781333891738696976213344256,6129982163463555434638000979781333891738696976213344256,6129982163463555434638000979781333891738696976213344256,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433634858340364320801]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check51 : block51.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links51 : linked block51 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block52 := expandChunk 401930766321740606290908664287516359309689563439676887497854 [5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check52 : block52.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links52 : linked block52 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block53 := expandChunk 401930766321740606290908664287516359309689563439676887497878 [5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206162152484662076021669927,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check53 : block53.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links53 : linked block53 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block54 := expandChunk 401930766321740606290908664287516359460805290891505534336173 [5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081255313408,5172172450422374897748650339140165425215149081255313408,5172172450422374897748650339140165425215149081255313408,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check54 : block54.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links54 : linked block54 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block55 := expandChunk 401930766321740606290908664287516359460805290891505534336197 [5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,6129982163463555434222617231109108664976860671136235553,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check55 : block55.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links55 : linked block55 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block56 := expandChunk 401930766321740606290908664287516359460805290891505534338268 [5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check56 : block56.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links56 : linked block56 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block57 := expandChunk 401930766321740606290908664287516359460805290891505534338292 [5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011831016020]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check57 : block57.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem links57 : linked block57 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
open OMA.S_oeis_a351627
def pathPackets : List ℕ := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41,block42,block43,block44,block45,block46,block47,block48,block49,block50,block51,block52,block53,block54,block55,block56,block57].flatten
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem all_checked : pathPackets.all checkedRow = true := by
  simp only [pathPackets, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47, check48, check49, check50, check51, check52, check53, check54, check55, check56, check57, Bool.and_self]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem all_linked : linked pathPackets = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem all_covered : covered HCNAnchors.anchorWidths pathPackets = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem disproof : ¬ (∀ k : ℕ, 1 ≤ k → Nat.Prime (a k)) :=
  refute_by_packet_list pathPackets 1373 HCNAnchors.anchorWidths (by decide +kernel) (by rfl)
    all_checked all_linked (by decide +kernel) all_covered HCNAnchors.anchorWidths_sound
end HCNStructure
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351627.main) := HCNStructure.disproof
end
