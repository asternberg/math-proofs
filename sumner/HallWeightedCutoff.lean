import HallDeficitBandComplete

/-!
# Weighted Hall counting with two signs

A large total weight permits a maximum-weight anchor that defeats all sign-wise support
bounds arising from the master Hall criterion.
-/

namespace SumnerHallWeighted

open Finset

private lemma sum_le_card_mul {α : Type*} (S : Finset α) (w : α → ℕ) {b : ℕ}
    (h : ∀ i ∈ S, w i ≤ b) : ∑ i ∈ S, w i ≤ S.card * b := by
  calc
    ∑ i ∈ S, w i ≤ ∑ _i ∈ S, b := Finset.sum_le_sum h
    _ = S.card * b := by simp

private lemma sign_partition_card {α : Type*} (S : Finset α) (sign : α → Bool) :
    (S.filter (fun i => sign i = true)).card + (S.filter (fun i => sign i = false)).card = S.card := by
  simpa only [Bool.not_eq_true] using S.card_filter_add_card_filter_not (fun i => sign i = true)

private lemma sign_partition_sum {α : Type*} (S : Finset α) (sign : α → Bool) (w : α → ℕ) :
    (∑ i ∈ S.filter (fun i => sign i = true), w i) +
      (∑ i ∈ S.filter (fun i => sign i = false), w i) = ∑ i ∈ S, w i := by
  simpa only [Bool.not_eq_true] using S.sum_filter_add_sum_filter_not (fun i => sign i = true) w

private lemma twice_bound {a m : ℕ} (ha : m < a) :
    2 * (2 * (a - m) - 1) * m ≤ a * (a - 1) := by
  have ha1 : 1 ≤ a := by omega
  have ham : m ≤ a := by omega
  have hdiff : 1 ≤ 2 * (a - m) := by omega
  zify [ha1, ham, hdiff]
  let x : ℤ := (a : ℤ) - 2 * m
  have hx : 0 ≤ x * (x - 1) := by
    rcases le_or_gt x 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  dsimp [x] at hx
  nlinarith

private lemma shortfall_bound {a m : ℕ} (ha : m < a) :
    (2 * (2 * (a - m) - 1) + 1) * m ≤ a * (a - 1) + (2 * (a - m) - 1) := by
  have ha1 : 1 ≤ a := by omega
  have ham : m ≤ a := by omega
  have hdiff : 1 ≤ 2 * (a - m) := by omega
  have hz : (m : ℤ) + 1 ≤ a := by exact_mod_cast ha
  zify [ha1, ham, hdiff]
  nlinarith [sq_nonneg ((a : ℤ) - 2 * m)]

/-- There is a signed category whose exclusion makes the Hall weight threshold impossible. -/
theorem exists_heavy_anchor_excluding {α : Type*} [DecidableEq α]
    (S : Finset α) (sign : α → Bool) (w : α → ℕ)
    (hpos : ∀ x ∈ S, 0 < w x) {a k : ℕ} (hak : a ≤ k) (ha : 1 ≤ a)
    (hsum : ∑ x ∈ S, w x = k) (hk : a * (a - 1) < k) :
    ∃ x ∈ S, ∀ d, d < a → ∀ B ⊆ S.erase x,
      (B.filter (fun i => sign i = true)).card ≤ 2 * (a - d) - 1 →
      (B.filter (fun i => sign i = false)).card ≤ 2 * (a - d) - 1 →
      (∑ i ∈ B, w i) < k - d := by
  by_contra! hbad
  have hS : S.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hsum
    omega
  obtain ⟨x₀, hx₀, hmax⟩ := S.exists_max_image w hS
  let m := w x₀
  have hm : 1 ≤ m := hpos x₀ hx₀
  have hle : ∀ i ∈ S, w i ≤ m := hmax
  have hm_lt_a : m < a := by
    obtain ⟨d, hd, B, hB, _, _, hlarge⟩ := hbad x₀ hx₀
    have hsumB := Finset.sum_le_sum_of_subset hB (f := w)
    have herase := S.sum_erase_add w hx₀
    omega
  let t := 2 * (a - m) - 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hk_weight : 2 * t * m < k := lt_of_le_of_lt (twice_bound hm_lt_a) hk
  have hcount_large : 2 * t + 1 ≤ S.card := by
    have htotal := sum_le_card_mul S w hle
    rw [hsum] at htotal
    by_contra! h
    exact (not_le_of_gt hk_weight) (htotal.trans (Nat.mul_le_mul_right m (by omega)))
  have hmax_anchor : ∀ x ∈ S, w x = m →
      ((S.erase x).filter (fun i => sign i = true)).card = t ∧
      ((S.erase x).filter (fun i => sign i = false)).card = t := by
    intro x hx hw
    obtain ⟨d, hd, B, hB, hplus, hminus, hlarge⟩ := hbad x hx
    have hsumB := Finset.sum_le_sum_of_subset hB (f := w)
    have herase := S.sum_erase_add w hx
    have hmd : m ≤ d := by omega
    let t' := 2 * (a - d) - 1
    have hcardB : B.card ≤ 2 * t' := by
      have hpart := sign_partition_card B sign
      change _ ≤ t' at hplus hminus
      omega
    have hweightB := sum_le_card_mul B w
      (fun i hi => hle i (Finset.mem_of_mem_erase (hB hi)))
    have hk_bound : k ≤ d + 2 * t' * m := by
      have hmul := Nat.mul_le_mul_right m hcardB
      omega
    have hd_eq : d = m := by
      by_contra! hd_ne
      let e := d - m
      have he : 1 ≤ e := by dsimp [e]; omega
      have hd' : d = m + e := by dsimp [e]; omega
      have ht' : t = t' + 2 * e := by dsimp [t, t', e]; omega
      have hem : e ≤ e * m := by simpa using Nat.mul_le_mul_left e hm
      have hme : m ≤ e * m := by simpa using Nat.mul_le_mul_right m he
      have hde : d ≤ 4 * (e * m) := by omega
      have hcalc : d + 2 * t' * m ≤ 2 * t * m := by
        rw [ht']
        nlinarith only [hde]
      exact (not_le_of_gt hk_weight) (hk_bound.trans hcalc)
    have hB_eq : B = S.erase x := by
      apply Finset.Subset.antisymm hB
      intro i hi
      by_contra! hnot
      have hstrict := Finset.sum_lt_sum_of_subset hB hi hnot
        (hpos i (Finset.mem_of_mem_erase hi)) (fun _ _ _ => Nat.zero_le _)
      omega
    subst B
    have hpart := sign_partition_card (S.erase x) sign
    have hsize := S.card_erase_of_mem hx
    rw [hd_eq] at hplus hminus
    change _ ≤ t at hplus hminus
    exact ⟨by omega, by omega⟩
  let P := S.filter (fun i => sign i = true)
  let Q := S.filter (fun i => sign i = false)
  have hPpart : P.card + Q.card = S.card := sign_partition_card S sign
  have hsum_PQ : (∑ i ∈ P, w i) + (∑ i ∈ Q, w i) = k :=
    (sign_partition_sum S sign w).trans hsum
  have hx₀_count := hmax_anchor x₀ hx₀ rfl
  obtain ⟨hpos₀, hneg₀⟩ := hx₀_count
  rw [Finset.filter_erase] at hpos₀ hneg₀
  change (P.erase x₀).card = t at hpos₀
  change (Q.erase x₀).card = t at hneg₀
  have hP : t ≤ P.card := hpos₀ ▸ Finset.card_le_card (Finset.erase_subset _ _)
  have hQ : t ≤ Q.card := hneg₀ ▸ Finset.card_le_card (Finset.erase_subset _ _)
  have hS_card : S.card = 2 * t + 1 := by
    have hparts := sign_partition_card (S.erase x₀) sign
    rw [Finset.filter_erase, Finset.filter_erase, S.card_erase_of_mem hx₀] at hparts
    change (P.erase x₀).card + (Q.erase x₀).card = _ at hparts
    omega
  have hshort : (2 * t + 1) * m < k + t :=
    lt_of_le_of_lt (shortfall_bound hm_lt_a) (Nat.add_lt_add_right hk t)
  have hPweight : ∃ x ∈ P, w x = m := by
    by_contra! h
    have hwP := sum_le_card_mul P w (b := m - 1) fun i hi => by
      have := hle i (Finset.mem_of_mem_filter i hi)
      have := h i hi
      omega
    have hwQ := sum_le_card_mul Q w fun i hi => hle i (Finset.mem_of_mem_filter i hi)
    have hbound : k + P.card ≤ (P.card + Q.card) * m := by
      rw [Nat.add_mul]
      have hmul : P.card * (m - 1) + P.card = P.card * m := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hPpart, hS_card] at hbound
    omega
  have hQweight : ∃ x ∈ Q, w x = m := by
    by_contra! h
    have hwP := sum_le_card_mul P w fun i hi => hle i (Finset.mem_of_mem_filter i hi)
    have hwQ := sum_le_card_mul Q w (b := m - 1) fun i hi => by
      have := hle i (Finset.mem_of_mem_filter i hi)
      have := h i hi
      omega
    have hbound : k + Q.card ≤ (P.card + Q.card) * m := by
      rw [Nat.add_mul]
      have hmul : Q.card * (m - 1) + Q.card = Q.card * m := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hPpart, hS_card] at hbound
    omega
  obtain ⟨xp, hxp, hwxp⟩ := hPweight
  obtain ⟨xq, hxq, hwxq⟩ := hQweight
  have hpc := (hmax_anchor xp (Finset.mem_of_mem_filter _ hxp) hwxp).1
  have hqc := (hmax_anchor xq (Finset.mem_of_mem_filter _ hxq) hwxq).1
  rw [Finset.filter_erase] at hpc hqc
  change (P.erase xp).card = t at hpc
  change (P.erase xq).card = t at hqc
  have hxq_not : xq ∉ P := by
    intro h
    have hp := (Finset.mem_filter.mp h).2
    have hq := (Finset.mem_filter.mp hxq).2
    rw [hq] at hp
    contradiction
  rw [Finset.card_erase_of_mem hxp] at hpc
  rw [Finset.erase_eq_of_notMem hxq_not] at hqc
  omega

end SumnerHallWeighted

namespace SumnerHallMaster

open Finset Digraph SumnerUniversalTournamentConjecture

private lemma card_bound_of_hall_score {a d s e : ℕ} (hd : d < a)
    (hscore : s * (s - 1) + 2 * e ≤ 2 * s * (a - d - 1)) :
    s ≤ 2 * (a - d) - 1 := by
  by_cases hs : s = 0
  · simp [hs]
  have hmul : s * (s - 1) ≤ s * (2 * (a - d - 1)) := by
    have hcomm : 2 * s * (a - d - 1) = s * (2 * (a - d - 1)) := by ring
    omega
  have hle := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

private lemma sum_filter_pos {α : Type*} (S : Finset α) (w : α → ℕ) :
    ∑ i ∈ S.filter (fun i => 0 < w i), w i = ∑ i ∈ S, w i := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

/-- Every tree with `k > a * (a - 1)` leaves and at least two nonleaves embeds in a
`(2*n-2)`-vertex tournament of minimum semidegree at least `n-1-a`, provided `1 ≤ a ≤ k`. -/
theorem embeds_of_hall_weighted_cutoff {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hak : a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hk : a * (a - 1) < (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  classical
  let L := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let C := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp (x : W) := (L.filter (fun l => D.Adj x l)).card
  let km (x : W) := (L.filter (fun l => D.Adj l x)).card
  let w (p : W × Bool) := if p.2 = true then kp p.1 else km p.1
  let S := (C ×ˢ (Finset.univ : Finset Bool)).filter (fun p => 0 < w p)
  have hpart : L.card = ∑ x ∈ C, (kp x + km x) := leaf_partition_sum D hW hD hcore2
  have hsum : ∑ x ∈ S, w x = L.card := by
    dsimp only [S]
    rw [sum_filter_pos, Finset.sum_product, hpart]
    apply Finset.sum_congr rfl
    intro p _
    simp [w, Fintype.univ_bool]
  obtain ⟨⟨p, s⟩, hp, hpin⟩ := SumnerHallWeighted.exists_heavy_anchor_excluding
    S Prod.snd w (fun x hx => (Finset.mem_filter.mp hx).2) hak ha hsum hk
  have hpC : p ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hp_core : (Finset.univ.filter (fun z : W => D.Adj p z ∨ D.Adj z p)).card ≠ 1 :=
    (Finset.mem_filter.mp hpC).2
  apply embeds_of_master_hall_criterion hn ha D hW hD G hV hG hSemi hak hcore2 p hp_core s
  dsimp only
  intro d hd _ Aplus Aminus hp_sub hm_sub _ hp_avoid hm_avoid _ _ hp_score hm_score
  change Aplus ⊆ C at hp_sub
  change Aminus ⊆ C at hm_sub
  change (∑ x ∈ Aplus, kp x) + (∑ x ∈ Aminus, km x) < L.card - d
  let Bplus := Aplus ×ˢ ({true} : Finset Bool)
  let Bminus := Aminus ×ˢ ({false} : Finset Bool)
  let B := (Bplus ∪ Bminus).filter (fun p => 0 < w p)
  have hp_embed : Bplus ⊆ C ×ˢ Finset.univ :=
    Finset.product_subset_product hp_sub (Finset.subset_univ _)
  have hm_embed : Bminus ⊆ C ×ˢ Finset.univ :=
    Finset.product_subset_product hm_sub (Finset.subset_univ _)
  have hB : B ⊆ S.erase (p, s) := by
    intro q hq
    have ⟨hside, hweight⟩ := Finset.mem_filter.mp hq
    have hqs : q ∈ S := Finset.mem_filter.mpr
      ⟨(Finset.mem_union.mp hside).elim (fun h => hp_embed h) (fun h => hm_embed h), hweight⟩
    apply Finset.mem_erase.mpr ⟨?_, hqs⟩
    rintro rfl
    rcases Finset.mem_union.mp hside with h | h
    · have ⟨hqA, hqsign⟩ := Finset.mem_product.mp h
      exact hp_avoid (by simpa using hqsign) hqA
    · have ⟨hqA, hqsign⟩ := Finset.mem_product.mp h
      exact hm_avoid (by simpa using hqsign) hqA
  have hp_card : (B.filter (fun q => q.2 = true)).card ≤ Aplus.card := by
    calc
      (B.filter (fun q => q.2 = true)).card ≤ Bplus.card := by
        apply Finset.card_le_card
        intro q hq
        have ⟨hqB, hqsign⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hqB).1 with h | h
        · exact h
        · have := (Finset.mem_product.mp h).2
          simp [hqsign] at this
      _ = Aplus.card := by simp [Bplus]
  have hm_card : (B.filter (fun q => q.2 = false)).card ≤ Aminus.card := by
    calc
      (B.filter (fun q => q.2 = false)).card ≤ Bminus.card := by
        apply Finset.card_le_card
        intro q hq
        have ⟨hqB, hqsign⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hqB).1 with h | h
        · have := (Finset.mem_product.mp h).2
          simp [hqsign] at this
        · exact h
      _ = Aminus.card := by simp [Bminus]
  have hweights : ∑ q ∈ B, w q = (∑ x ∈ Aplus, kp x) + (∑ x ∈ Aminus, km x) := by
    have hdisj : Disjoint Bplus Bminus :=
      Finset.disjoint_product.mpr (Or.inr (by simp))
    dsimp only [B]
    rw [sum_filter_pos, Finset.sum_union hdisj]
    dsimp only [Bplus, Bminus]
    rw [Finset.sum_product, Finset.sum_product]
    simp [w]
  rw [← hweights]
  exact hpin d hd B hB (hp_card.trans (card_bound_of_hall_score hd hp_score))
    (hm_card.trans (card_bound_of_hall_score hd hm_score))

end SumnerHallMaster
