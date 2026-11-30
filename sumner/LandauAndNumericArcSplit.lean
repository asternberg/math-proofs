import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib

/-!
# Landau score window, numeric Hall on the four arc classes, and an arc in few 3-cycles

Self-contained: only the statement file of Sumner's conjecture and Mathlib are imported.

* `landau_score_window_weak`, `landau_score_window` (Lemma 2): in a tournament on `2n - 2`
  vertices some out-degree lies in `[lo, hi]` once the window is wide enough
  (`lo + n ≤ hi + 2` in general, `lo + n ≤ hi + 3` for strong tournaments).
* `exists_disjoint_arc_regions_of_numeric` (Lemma A2): for an arc `x → y`, the numeric conditions
  (S) and (P) give four pairwise disjoint sets of prescribed sizes inside the out- and
  in-neighbourhoods of `x` and of `y`, by Hall's marriage theorem on slots.
* `sum_three_cycles_arc_identity`, `exists_arc_few_three_cycles` (Lemma A4): the count of 3-cycles
  through arcs in terms of the out-degrees, and an arc lying in at most `(n - 1) / 2` 3-cycles.
-/

namespace SumnerLandauNumeric

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

/- ## Counting inside a tournament-like relation -/

section Rel

variable {V : Type*} [DecidableEq V] {r : V → V → Prop} [DecidableRel r]

/-- Inside a set `S`, every `u ∈ S` beats or is beaten by each of the other `#S - 1` vertices. -/
lemma card_inside_out_add_in (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) {u : V} (hu : u ∈ S) :
    #{v ∈ S | r u v} + #{v ∈ S | r v u} = #S - 1 := by
  rw [← card_erase_of_mem hu, ← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hv, h⟩ | ⟨hv, h⟩)
      · exact ⟨by rintro rfl; exact hirr _ h, hv⟩
      · exact ⟨by rintro rfl; exact hirr _ h, hv⟩
    · rintro ⟨hne, hv⟩
      by_cases h : r u v
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, not_not.mp fun h' => h ((htot u v (Ne.symm hne)).mpr h')⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_filter] at h1 h2
    have hne : u ≠ v := by rintro rfl; exact hirr _ h1.2
    exact (htot u v hne).mp h1.2 h2.2

omit [DecidableEq V] in
lemma sum_inside_comm (S : Finset V) :
    ∑ u ∈ S, #{v ∈ S | r u v} = ∑ u ∈ S, #{v ∈ S | r v u} := by
  simp only [card_filter]
  exact sum_comm

/-- The number of arcs inside `S` is `#S * (#S - 1) / 2`. -/
lemma two_mul_sum_inside (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) : 2 * ∑ u ∈ S, #{v ∈ S | r u v} = #S * (#S - 1) := by
  have h : ∑ u ∈ S, (#{v ∈ S | r u v} + #{v ∈ S | r v u}) = ∑ _u ∈ S, (#S - 1) :=
    sum_congr rfl fun u hu => card_inside_out_add_in hirr htot S hu
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  have h' := sum_inside_comm (r := r) S
  linarith

variable [Fintype V]

lemma card_mul_pred_le (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) : #S * (#S - 1) ≤ 2 * ∑ u ∈ S, #{v | r u v} := by
  rw [← two_mul_sum_inside hirr htot S]
  exact Nat.mul_le_mul_left 2
    (sum_le_sum fun u _ => card_le_card (filter_subset_filter _ (subset_univ S)))

lemma card_mul_pred_add_two_le (hirr : ∀ u, ¬ r u u)
    (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) (harc : ∃ u ∈ S, ∃ v, v ∉ S ∧ r u v) :
    #S * (#S - 1) + 2 ≤ 2 * ∑ u ∈ S, #{v | r u v} := by
  rw [← two_mul_sum_inside hirr htot S]
  obtain ⟨u, hu, v, hv, huv⟩ := harc
  have hlt : ∑ u ∈ S, #{v ∈ S | r u v} < ∑ u ∈ S, #{v | r u v} := by
    apply sum_lt_sum
      (fun u _ => card_le_card (filter_subset_filter _ (subset_univ S)))
    refine ⟨u, hu, card_lt_card ?_⟩
    rw [Finset.ssubset_iff_of_subset (filter_subset_filter _ (subset_univ S))]
    exact ⟨v, by simp [huv], by simp [hv]⟩
  omega

lemma size_bound_aux (m k X : ℕ) (h1 : (m + 1) * m ≤ 2 * X) (h2 : X + (m + 1) ≤ (m + 1) * k) :
    m + 2 ≤ 2 * k := by
  by_contra hc
  push Not at hc
  have h3 : (m + 1) * (2 * k) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

lemma size_bound_aux' (m k X : ℕ) (h1 : (m + 1) * m + 2 ≤ 2 * X)
    (h2 : X + (m + 1) ≤ (m + 1) * k) : m + 3 ≤ 2 * k := by
  by_contra hc
  push Not at hc
  have h3 : (m + 1) * (2 * k) ≤ (m + 1) * (m + 2) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

omit [DecidableEq V] in
lemma sum_add_card_le (S : Finset V) (k : ℕ) (hk : ∀ u ∈ S, #{v | r u v} + 1 ≤ k) :
    ∑ u ∈ S, #{v | r u v} + #S ≤ #S * k := by
  have h := sum_le_sum hk
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at h
  exact h

/-- A nonempty set all of whose scores are below `k` has at most `2k - 1` vertices. -/
lemma card_add_one_le (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) (hS : S.Nonempty) (k : ℕ) (hk : ∀ u ∈ S, #{v | r u v} + 1 ≤ k) :
    #S + 1 ≤ 2 * k := by
  have h1 := card_mul_pred_le hirr htot S
  have h2 := sum_add_card_le S k hk
  obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by have := hS.card_pos; omega⟩
  rw [hm] at h1 h2 ⊢
  rw [Nat.add_sub_cancel] at h1
  exact size_bound_aux m k _ h1 h2

/-- If moreover some arc leaves the set, it has at most `2k - 2` vertices. -/
lemma card_add_two_le (hirr : ∀ u, ¬ r u u) (htot : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (S : Finset V) (harc : ∃ u ∈ S, ∃ v, v ∉ S ∧ r u v) (k : ℕ)
    (hk : ∀ u ∈ S, #{v | r u v} + 1 ≤ k) :
    #S + 2 ≤ 2 * k := by
  have h1 := card_mul_pred_add_two_le hirr htot S harc
  have h2 := sum_add_card_le S k hk
  have hS : S.Nonempty := by obtain ⟨u, hu, -⟩ := harc; exact ⟨u, hu⟩
  obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by have := hS.card_pos; omega⟩
  rw [hm] at h1 h2 ⊢
  rw [Nat.add_sub_cancel] at h1
  exact size_bound_aux' m k _ h1 h2

end Rel

/- ## Basic tournament facts -/

lemma adj_asymm {V : Type*} {G : Digraph V} (hG : G.IsTournament) {a b : V} (h : G.Adj a b) :
    ¬ G.Adj b a :=
  (hG.2 a b (by rintro rfl; exact hG.1 _ h)).mp h

lemma adj_or {V : Type*} {G : Digraph V} (hG : G.IsTournament) {a b : V} (hne : a ≠ b) :
    G.Adj a b ∨ G.Adj b a := by
  by_cases h : G.Adj a b
  · exact Or.inl h
  · exact Or.inr (not_not.mp fun h' => h ((hG.2 a b hne).mpr h'))

section Tournament

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]

lemma out_add_in (hG : G.IsTournament) (v : V) :
    #{u | G.Adj v u} + #{u | G.Adj u v} = Fintype.card V - 1 := by
  have h := card_inside_out_add_in (r := G.Adj) hG.1 hG.2 univ (mem_univ v)
  rw [card_univ] at h
  exact h

/- ## 1. Lemma 2: the Landau score window -/

/-- **Lemma 2, general version.** In any tournament on `2n - 2` vertices, a window `[lo, hi]`
with `lo ≤ n - 1`, `n - 2 ≤ hi` and `n - 2 ≤ hi - lo` contains some out-degree. -/
theorem landau_score_window_weak (hG : G.IsTournament) {n : ℕ} (hn : 3 ≤ n)
    (hV : Fintype.card V = 2 * n - 2) (lo hi : ℕ) (hlo : lo ≤ n - 1) (hhi : n - 2 ≤ hi)
    (hgap : lo + n ≤ hi + 2) :
    ∃ v : V, lo ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ hi := by
  by_contra hno
  push Not at hno
  have key : ∀ L H : Finset V, (∀ v, v ∈ L ↔ #{u | G.Adj v u} < lo) →
      (∀ v, v ∈ H ↔ hi < #{u | G.Adj v u}) → False := by
    intro L H hLm hHm
    have hflip : ∀ u v : V, u ≠ v → (G.Adj v u ↔ ¬ G.Adj u v) := fun u v h => hG.2 v u h.symm
    have hout : ∀ v ∈ L, #{u | G.Adj v u} + 1 ≤ lo := fun v hv => (hLm v).mp hv
    have hin : ∀ v ∈ H, #{u | G.Adj u v} + 1 ≤ 2 * n - 3 - hi := by
      intro v hv
      have h1 := out_add_in hG v
      have h2 := (hHm v).mp hv
      omega
    have hcov : 2 * n - 2 ≤ #L + #H := by
      rw [← hV, ← card_univ]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro v _
      rw [mem_union, hLm, hHm]
      by_cases h : #{u | G.Adj v u} < lo
      · exact Or.inl h
      · exact Or.inr (hno v (by omega))
    have hLb : #L = 0 ∨ #L + 1 ≤ 2 * lo := by
      rcases L.eq_empty_or_nonempty with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (card_add_one_le (r := G.Adj) hG.1 hG.2 L h lo hout)
    have hHb : #H = 0 ∨ #H + 1 ≤ 2 * (2 * n - 3 - hi) := by
      rcases H.eq_empty_or_nonempty with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (card_add_one_le (r := fun a b => G.Adj b a) hG.1 hflip H h _ hin)
    omega
  exact key {v | #{u | G.Adj v u} < lo} {v | hi < #{u | G.Adj v u}} (fun v => by simp)
    (fun v => by simp)

/-- **Lemma 2 (Landau gap).** In a strongly connected tournament on `2n - 2` vertices, a window
`[lo, hi]` with `lo ≤ n - 1`, `n - 2 ≤ hi` and `n - 3 ≤ hi - lo` contains some out-degree. -/
theorem landau_score_window (hG : G.IsTournament) {n : ℕ} (hn : 3 ≤ n)
    (hV : Fintype.card V = 2 * n - 2)
    (hstrong : ∀ V1 : Finset V, V1.Nonempty → V1 ≠ Finset.univ → ∃ u ∈ V1, ∃ v ∉ V1, G.Adj u v)
    (lo hi : ℕ) (_hle : lo ≤ hi) (hlo : lo ≤ n - 1) (hhi : n - 2 ≤ hi)
    (hgap : lo + n ≤ hi + 3) :
    ∃ v : V, lo ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ hi := by
  by_contra hno
  push Not at hno
  have key : ∀ L H : Finset V, (∀ v, v ∈ L ↔ #{u | G.Adj v u} < lo) →
      (∀ v, v ∈ H ↔ hi < #{u | G.Adj v u}) → False := by
    intro L H hLm hHm
    have hflip : ∀ u v : V, u ≠ v → (G.Adj v u ↔ ¬ G.Adj u v) := fun u v h => hG.2 v u h.symm
    have hout : ∀ v ∈ L, #{u | G.Adj v u} + 1 ≤ lo := fun v hv => (hLm v).mp hv
    have hin : ∀ v ∈ H, #{u | G.Adj u v} + 1 ≤ 2 * n - 3 - hi := by
      intro v hv
      have h1 := out_add_in hG v
      have h2 := (hHm v).mp hv
      omega
    have hcov : 2 * n - 2 ≤ #L + #H := by
      rw [← hV, ← card_univ]
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro v _
      rw [mem_union, hLm, hHm]
      by_cases h : #{u | G.Adj v u} < lo
      · exact Or.inl h
      · exact Or.inr (hno v (by omega))
    rcases L.eq_empty_or_nonempty with hL | hL
    · have hL0 : #L = 0 := by simp [hL]
      have hHb : #H = 0 ∨ #H + 1 ≤ 2 * (2 * n - 3 - hi) := by
        rcases H.eq_empty_or_nonempty with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (card_add_one_le (r := fun a b => G.Adj b a) hG.1 hflip H h _ hin)
      omega
    · rcases H.eq_empty_or_nonempty with hH | hH
      · have hH0 : #H = 0 := by simp [hH]
        have hLb : #L + 1 ≤ 2 * lo := card_add_one_le (r := G.Adj) hG.1 hG.2 L hL lo hout
        omega
      · obtain ⟨w, hw⟩ := hH
        have hLne : L ≠ Finset.univ := by
          intro e
          have h1 := (hLm w).mp (e ▸ mem_univ w)
          have h2 := (hHm w).mp hw
          omega
        obtain ⟨u, hu, v, hv, huv⟩ := hstrong L hL hLne
        have hvH : v ∈ H := by
          rw [hHm]
          have h1 : ¬ #{u | G.Adj v u} < lo := fun h => hv ((hLm v).mpr h)
          exact hno v (by omega)
        have huH : u ∉ H := by
          intro h
          have h1 := (hLm u).mp hu
          have h2 := (hHm u).mp h
          omega
        have hLb : #L + 2 ≤ 2 * lo :=
          card_add_two_le (r := G.Adj) hG.1 hG.2 L ⟨u, hu, v, hv, huv⟩ lo hout
        have hHb : #H + 2 ≤ 2 * (2 * n - 3 - hi) :=
          card_add_two_le (r := fun a b => G.Adj b a) hG.1 hflip H ⟨v, hvH, u, huH, huv⟩ _ hin
        omega
  exact key {v | #{u | G.Adj v u} < lo} {v | hi < #{u | G.Adj v u}} (fun v => by simp)
    (fun v => by simp)

/- ## 2. Lemma A2: numeric Hall on the four arc classes -/

omit [Fintype V] [DecidableRel G.Adj] in
lemma card_four_le {U A B C D : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    #(A ∩ U) + #(B ∩ U) + #(C ∩ U) + #(D ∩ U) ≤ #U := by
  have h1 : Disjoint (A ∩ U) (B ∩ U) := hAB.mono inter_subset_left inter_subset_left
  have h2 : Disjoint (A ∩ U) (C ∩ U) := hAC.mono inter_subset_left inter_subset_left
  have h3 : Disjoint (A ∩ U) (D ∩ U) := hAD.mono inter_subset_left inter_subset_left
  have h4 : Disjoint (B ∩ U) (C ∩ U) := hBC.mono inter_subset_left inter_subset_left
  have h5 : Disjoint (B ∩ U) (D ∩ U) := hBD.mono inter_subset_left inter_subset_left
  have h6 : Disjoint (C ∩ U) (D ∩ U) := hCD.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint h1, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨h2, h4⟩),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h3, h5⟩, h6⟩)]
  exact card_le_card (union_subset (union_subset (union_subset inter_subset_right
    inter_subset_right) inter_subset_right) inter_subset_right)

omit [Fintype V] [DecidableRel G.Adj] in
lemma card_le_inter_of_union_subset {X Y U : Finset V} (h : X ∪ Y ⊆ U) :
    #X ≤ #(X ∩ U) ∧ #Y ≤ #(Y ∩ U) :=
  ⟨card_le_card (subset_inter Subset.rfl (union_subset_left h)),
    card_le_card (subset_inter Subset.rfl (union_subset_right h))⟩

/-- The out- and in-neighbourhoods of the ends of an arc `x → y`, counted through the four classes
`A` (`x → z`, `y → z`), `M` (`x → z → y`), `B` (`z → x`, `z → y`), `C` (`y → z → x`). -/
lemma arc_cells_card (hG : G.IsTournament) {x y : V} (hxy : G.Adj x y) :
    #{z | G.Adj x z} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj x z ∧ G.Adj z y} + 1 ∧
    #{z | G.Adj y z} = #{z | G.Adj x z ∧ G.Adj y z} + #{z | G.Adj y z ∧ G.Adj z x} ∧
    #{z | G.Adj z x} = #{z | G.Adj z x ∧ G.Adj z y} + #{z | G.Adj y z ∧ G.Adj z x} := by
  refine ⟨?_, ?_, ?_⟩
  · have hset : ({z | G.Adj x z} : Finset V) =
        insert y (({z | G.Adj x z ∧ G.Adj y z} : Finset V) ∪ ({z | G.Adj x z ∧ G.Adj z y} : Finset V)) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
      constructor
      · intro h
        by_cases hz : z = y
        · exact Or.inl hz
        · rcases adj_or hG hz with h' | h'
          · exact Or.inr (Or.inr ⟨h, h'⟩)
          · exact Or.inr (Or.inl ⟨h, h'⟩)
      · rintro (rfl | ⟨h, -⟩ | ⟨h, -⟩)
        · exact hxy
        · exact h
        · exact h
    have hy : y ∉ (({z | G.Adj x z ∧ G.Adj y z} : Finset V) ∪ ({z | G.Adj x z ∧ G.Adj z y} : Finset V)) := by
      simp [hG.1 y]
    have hd : Disjoint ({z | G.Adj x z ∧ G.Adj y z} : Finset V) ({z | G.Adj x z ∧ G.Adj z y} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.2 h2.2
    rw [hset, card_insert_of_notMem hy, card_union_of_disjoint hd]
  · have hset : ({z | G.Adj y z} : Finset V) =
        ({z | G.Adj x z ∧ G.Adj y z} : Finset V) ∪ ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hne : x ≠ z := by rintro rfl; exact adj_asymm hG hxy h
        rcases adj_or hG hne with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact h
    have hd : Disjoint ({z | G.Adj x z ∧ G.Adj y z} : Finset V) ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.1 h2.2
    rw [hset, card_union_of_disjoint hd]
  · have hset : ({z | G.Adj z x} : Finset V) =
        ({z | G.Adj z x ∧ G.Adj z y} : Finset V) ∪ ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hne : z ≠ y := by rintro rfl; exact adj_asymm hG hxy h
        rcases adj_or hG hne with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h', h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact h
    have hd : Disjoint ({z | G.Adj z x ∧ G.Adj z y} : Finset V) ({z | G.Adj y z ∧ G.Adj z x} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.2 h2.1
    rw [hset, card_union_of_disjoint hd]

omit [Fintype V] [DecidableRel G.Adj] in
lemma disjoint_image_of_injective_ne {ι α β : Type*} [Fintype α] [Fintype β] {f : ι → V}
    (hf : Function.Injective f) (g : α → ι) (h : β → ι) (hne : ∀ a b, g a ≠ h b) :
    Disjoint (univ.image fun a => f (g a)) (univ.image fun b => f (h b)) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨a, -, rfl⟩ := mem_image.mp h1
  obtain ⟨b, -, hb⟩ := mem_image.mp h2
  exact hne a b (hf hb).symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma card_image_comp_fin {ι : Type*} {k : ℕ} {f : ι → V}
    (hf : Function.Injective f) (g : Fin k → ι) (hg : Function.Injective g) :
    #(univ.image fun a => f (g a)) = k := by
  have h := card_image_of_injective (univ : Finset (Fin k)) (hf.comp hg)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **Lemma A2 (numeric Hall on the four arc classes).** Let `x → y` be an arc of a tournament on
`2n - 2` vertices, `s = d⁺(x)`, `t = d⁺(y)` and `c` the number of 3-cycles through the arc. If the
sizes `φ1, φ2, φ3, φ4` satisfy (S) and (P), there are pairwise disjoint sets `R1 ⊆ N⁺(x)`,
`R2 ⊆ N⁻(x)`, `R3 ⊆ N⁺(y)`, `R4 ⊆ N⁻(y)` of these sizes, avoiding `x` and `y`. -/
theorem exists_disjoint_arc_regions_of_numeric (hG : G.IsTournament) {n : ℕ}
    (hV : Fintype.card V = 2 * n - 2) {x y : V} (hxy : G.Adj x y) (φ1 φ2 φ3 φ4 : ℕ)
    (hsum : φ1 + φ2 + φ3 + φ4 ≤ 2 * n - 4)
    (hS1 : φ1 + 1 ≤ #{z | G.Adj x z}) (hS2 : #{z | G.Adj x z} + φ2 ≤ 2 * n - 3)
    (hS3 : φ3 ≤ #{z | G.Adj y z}) (hS4 : #{z | G.Adj y z} + φ4 ≤ 2 * n - 4)
    (hP1 : φ1 + φ3 + 1 ≤ #{z | G.Adj x z} + #{z | G.Adj y z ∧ G.Adj z x})
    (hP2 : φ2 + φ4 + #{z | G.Adj y z} ≤ 2 * n - 4 + #{z | G.Adj y z ∧ G.Adj z x})
    (hP3 : #{z | G.Adj y z ∧ G.Adj z x} + φ1 + φ4 ≤ 2 * n - 4)
    (hP4 : #{z | G.Adj y z ∧ G.Adj z x} + #{z | G.Adj x z} + φ2 + φ3 ≤
      2 * n - 3 + #{z | G.Adj y z}) :
    ∃ R1 R2 R3 R4 : Finset V,
      (Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R1 R4 ∧
        Disjoint R2 R3 ∧ Disjoint R2 R4 ∧ Disjoint R3 R4) ∧
      (x ∉ R1 ∧ x ∉ R2 ∧ x ∉ R3 ∧ x ∉ R4) ∧ (y ∉ R1 ∧ y ∉ R2 ∧ y ∉ R3 ∧ y ∉ R4) ∧
      (#R1 = φ1 ∧ ∀ z ∈ R1, G.Adj x z) ∧ (#R2 = φ2 ∧ ∀ z ∈ R2, G.Adj z x) ∧
      (#R3 = φ3 ∧ ∀ z ∈ R3, G.Adj y z) ∧ (#R4 = φ4 ∧ ∀ z ∈ R4, G.Adj z y) := by
  classical
  obtain ⟨e1, e2, e3⟩ := arc_cells_card hG hxy
  have e4 := out_add_in hG x
  have key : ∀ cA cM cB cC : Finset V,
      (∀ z, z ∈ cA ↔ G.Adj x z ∧ G.Adj y z) → (∀ z, z ∈ cM ↔ G.Adj x z ∧ G.Adj z y) →
      (∀ z, z ∈ cB ↔ G.Adj z x ∧ G.Adj z y) → (∀ z, z ∈ cC ↔ G.Adj y z ∧ G.Adj z x) →
      #{z | G.Adj x z} = #cA + #cM + 1 → #{z | G.Adj y z} = #cA + #cC →
      #{z | G.Adj z x} = #cB + #cC → φ1 + φ3 + 1 ≤ #{z | G.Adj x z} + #cC →
      φ2 + φ4 + #{z | G.Adj y z} ≤ 2 * n - 4 + #cC → #cC + φ1 + φ4 ≤ 2 * n - 4 →
      #cC + #{z | G.Adj x z} + φ2 + φ3 ≤ 2 * n - 3 + #{z | G.Adj y z} →
      ∃ R1 R2 R3 R4 : Finset V,
        (Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R1 R4 ∧
          Disjoint R2 R3 ∧ Disjoint R2 R4 ∧ Disjoint R3 R4) ∧
        (x ∉ R1 ∧ x ∉ R2 ∧ x ∉ R3 ∧ x ∉ R4) ∧ (y ∉ R1 ∧ y ∉ R2 ∧ y ∉ R3 ∧ y ∉ R4) ∧
        (#R1 = φ1 ∧ ∀ z ∈ R1, G.Adj x z) ∧ (#R2 = φ2 ∧ ∀ z ∈ R2, G.Adj z x) ∧
        (#R3 = φ3 ∧ ∀ z ∈ R3, G.Adj y z) ∧ (#R4 = φ4 ∧ ∀ z ∈ R4, G.Adj z y) := by
    intro cA cM cB cC mA mM mB mC e1 e2 e3 hP1 hP2 hP3 hP4
    have dAM : Disjoint cA cM := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mA z).mp h1).2 ((mM z).mp h2).2
    have dAB : Disjoint cA cB := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mA z).mp h1).1 ((mB z).mp h2).1
    have dAC : Disjoint cA cC := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mA z).mp h1).1 ((mC z).mp h2).2
    have dMB : Disjoint cM cB := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mM z).mp h1).1 ((mB z).mp h2).1
    have dMC : Disjoint cM cC := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mM z).mp h1).1 ((mC z).mp h2).2
    have dBC : Disjoint cB cC := Finset.disjoint_left.mpr fun z h1 h2 =>
      adj_asymm hG ((mB z).mp h1).2 ((mC z).mp h2).1
    let t : Fin φ1 ⊕ Fin φ2 ⊕ Fin φ3 ⊕ Fin φ4 → Finset V :=
      Sum.elim (fun _ => cA ∪ cM) (Sum.elim (fun _ => cB ∪ cC)
        (Sum.elim (fun _ => cA ∪ cC) (fun _ => cB ∪ cM)))
    have hall : ∀ s : Finset (Fin φ1 ⊕ Fin φ2 ⊕ Fin φ3 ⊕ Fin φ4), #s ≤ #(s.biUnion t) := by
      intro s
      have hU := card_four_le (U := s.biUnion t) dAM dAB dAC dMB dMC dBC
      have c1 := Finset.card_toLeft_add_card_toRight (u := s)
      have c2 := Finset.card_toLeft_add_card_toRight (u := s.toRight)
      have c3 := Finset.card_toLeft_add_card_toRight (u := s.toRight.toRight)
      have b1 : #s.toLeft ≤ φ1 := by simpa using card_le_univ s.toLeft
      have b2 : #s.toRight.toLeft ≤ φ2 := by simpa using card_le_univ s.toRight.toLeft
      have b3 : #s.toRight.toRight.toLeft ≤ φ3 := by
        simpa using card_le_univ s.toRight.toRight.toLeft
      have b4 : #s.toRight.toRight.toRight ≤ φ4 := by
        simpa using card_le_univ s.toRight.toRight.toRight
      have q1 : #s.toLeft = 0 ∨
          (#cA ≤ #(cA ∩ s.biUnion t) ∧ #cM ≤ #(cM ∩ s.biUnion t)) := by
        rcases s.toLeft.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toLeft.mp hi)
      have q2 : #s.toRight.toLeft = 0 ∨
          (#cB ≤ #(cB ∩ s.biUnion t) ∧ #cC ≤ #(cC ∩ s.biUnion t)) := by
        rcases s.toRight.toLeft.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toRight.mp (mem_toLeft.mp hi))
      have q3 : #s.toRight.toRight.toLeft = 0 ∨
          (#cA ≤ #(cA ∩ s.biUnion t) ∧ #cC ≤ #(cC ∩ s.biUnion t)) := by
        rcases s.toRight.toRight.toLeft.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toRight.mp (mem_toRight.mp (mem_toLeft.mp hi)))
      have q4 : #s.toRight.toRight.toRight = 0 ∨
          (#cB ≤ #(cB ∩ s.biUnion t) ∧ #cM ≤ #(cM ∩ s.biUnion t)) := by
        rcases s.toRight.toRight.toRight.eq_empty_or_nonempty with h | ⟨i, hi⟩
        · exact Or.inl (by simp [h])
        · refine Or.inr (card_le_inter_of_union_subset ?_)
          exact subset_biUnion_of_mem t (mem_toRight.mp (mem_toRight.mp (mem_toRight.mp hi)))
      omega
    obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
    have step : ∃ R1 R2 R3 R4 : Finset V,
        (Disjoint R1 R2 ∧ Disjoint R1 R3 ∧ Disjoint R1 R4 ∧
          Disjoint R2 R3 ∧ Disjoint R2 R4 ∧ Disjoint R3 R4) ∧
        (R1 ⊆ cA ∪ cM ∧ R2 ⊆ cB ∪ cC ∧ R3 ⊆ cA ∪ cC ∧ R4 ⊆ cB ∪ cM) ∧
        (#R1 = φ1 ∧ #R2 = φ2 ∧ #R3 = φ3 ∧ #R4 = φ4) := by
      refine ⟨univ.image fun i : Fin φ1 => f (Sum.inl i),
        univ.image fun i : Fin φ2 => f (Sum.inr (Sum.inl i)),
        univ.image fun i : Fin φ3 => f (Sum.inr (Sum.inr (Sum.inl i))),
        univ.image fun i : Fin φ4 => f (Sum.inr (Sum.inr (Sum.inr i))),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ1 => Sum.inl i)
          (fun i : Fin φ2 => Sum.inr (Sum.inl i)) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ1 => Sum.inl i)
          (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ1 => Sum.inl i)
          (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ2 => Sum.inr (Sum.inl i))
          (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj (fun i : Fin φ2 => Sum.inr (Sum.inl i))
          (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i))) (fun a b => by simp)
      · exact disjoint_image_of_injective_ne hinj
          (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i)))
          (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i))) (fun a b => by simp)
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inl i)
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inr (Sum.inl i))
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inr (Sum.inr (Sum.inl i)))
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact hmem (Sum.inr (Sum.inr (Sum.inr i)))
      · exact card_image_comp_fin hinj (fun i : Fin φ1 => Sum.inl i)
          (fun a b h => by simpa using h)
      · exact card_image_comp_fin hinj (fun i : Fin φ2 => Sum.inr (Sum.inl i))
          (fun a b h => by simpa using h)
      · exact card_image_comp_fin hinj (fun i : Fin φ3 => Sum.inr (Sum.inr (Sum.inl i)))
          (fun a b h => by simpa using h)
      · exact card_image_comp_fin hinj (fun i : Fin φ4 => Sum.inr (Sum.inr (Sum.inr i)))
          (fun a b h => by simpa using h)
    obtain ⟨R1, R2, R3, R4, hd, ⟨s1, s2, s3, s4⟩, ⟨k1, k2, k3, k4⟩⟩ := step
    have xA : x ∉ cA := fun h => hG.1 x ((mA x).mp h).1
    have xM : x ∉ cM := fun h => hG.1 x ((mM x).mp h).1
    have xB : x ∉ cB := fun h => hG.1 x ((mB x).mp h).1
    have xC : x ∉ cC := fun h => hG.1 x ((mC x).mp h).2
    have yA : y ∉ cA := fun h => hG.1 y ((mA y).mp h).2
    have yM : y ∉ cM := fun h => hG.1 y ((mM y).mp h).2
    have yB : y ∉ cB := fun h => hG.1 y ((mB y).mp h).2
    have yC : y ∉ cC := fun h => hG.1 y ((mC y).mp h).1
    refine ⟨R1, R2, R3, R4, hd, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨k1, ?_⟩, ⟨k2, ?_⟩, ⟨k3, ?_⟩, ⟨k4, ?_⟩⟩
    · intro h; rcases mem_union.mp (s1 h) with h' | h'
      · exact xA h'
      · exact xM h'
    · intro h; rcases mem_union.mp (s2 h) with h' | h'
      · exact xB h'
      · exact xC h'
    · intro h; rcases mem_union.mp (s3 h) with h' | h'
      · exact xA h'
      · exact xC h'
    · intro h; rcases mem_union.mp (s4 h) with h' | h'
      · exact xB h'
      · exact xM h'
    · intro h; rcases mem_union.mp (s1 h) with h' | h'
      · exact yA h'
      · exact yM h'
    · intro h; rcases mem_union.mp (s2 h) with h' | h'
      · exact yB h'
      · exact yC h'
    · intro h; rcases mem_union.mp (s3 h) with h' | h'
      · exact yA h'
      · exact yC h'
    · intro h; rcases mem_union.mp (s4 h) with h' | h'
      · exact yB h'
      · exact yM h'
    · intro z hz; rcases mem_union.mp (s1 hz) with h | h
      · exact ((mA z).mp h).1
      · exact ((mM z).mp h).1
    · intro z hz; rcases mem_union.mp (s2 hz) with h | h
      · exact ((mB z).mp h).1
      · exact ((mC z).mp h).2
    · intro z hz; rcases mem_union.mp (s3 hz) with h | h
      · exact ((mA z).mp h).2
      · exact ((mC z).mp h).1
    · intro z hz; rcases mem_union.mp (s4 hz) with h | h
      · exact ((mB z).mp h).2
      · exact ((mM z).mp h).2
  exact key {z | G.Adj x z ∧ G.Adj y z} {z | G.Adj x z ∧ G.Adj z y}
    {z | G.Adj z x ∧ G.Adj z y} {z | G.Adj y z ∧ G.Adj z x}
    (fun z => by simp) (fun z => by simp) (fun z => by simp) (fun z => by simp)
    e1 e2 e3 hP1 hP2 hP3 hP4

/- ## 3. Lemma A4: 3-cycles through arcs -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma mul_pred_add_self (s : ℕ) : s * (s - 1) + s = s * s := by
  cases s with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel]; ring

/-- **Lemma A5 (local version).** For a vertex `x` with out-degree `s`, the out-degrees of its
out-neighbours sum to the number of 3-cycles through the arcs leaving `x` plus `s (s - 1) / 2`. -/
lemma sum_out_scores_local (hG : G.IsTournament) (x : V) :
    2 * ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z} + #{y | G.Adj x y} =
      2 * ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} +
        #{y | G.Adj x y} * #{y | G.Adj x y} := by
  have hsplit : ∀ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z} =
      #{z | G.Adj y z ∧ G.Adj z x} + #{z ∈ ({y | G.Adj x y} : Finset V) | G.Adj y z} := by
    intro y hy
    have hxy : G.Adj x y := (mem_filter.mp hy).2
    rw [← card_union_of_disjoint]
    · congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have hne : x ≠ z := by rintro rfl; exact adj_asymm hG hxy h
        rcases adj_or hG hne with h' | h'
        · exact Or.inr ⟨h', h⟩
        · exact Or.inl ⟨h, h'⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h
        · exact h
    · rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact adj_asymm hG h1.2 h2.1
  have h2 := two_mul_sum_inside (r := G.Adj) hG.1 hG.2 ({y | G.Adj x y} : Finset V)
  have h3 := mul_pred_add_self #{y | G.Adj x y}
  rw [sum_congr rfl hsplit, sum_add_distrib]
  linarith

/-- **Lemma A4, as an exact identity without subtraction.** With `c(x, y)` the number of 3-cycles
through the arc `x → y`: `2 Σ_{x → y} c(x, y) + Σ_v d⁺(v)² = 2 Σ_v d⁺(v) d⁻(v) + Σ_v d⁺(v)`. -/
theorem sum_three_cycles_arc_identity_add (hG : G.IsTournament) :
    2 * ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} +
        ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj v u} =
      2 * ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v} + ∑ v : V, #{u | G.Adj v u} := by
  have hT : ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z} =
      ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v} := by
    have h := Finset.sum_comm' (s := (univ : Finset V))
      (t := fun x => ({y | G.Adj x y} : Finset V)) (t' := (univ : Finset V))
      (s' := fun y => ({x | G.Adj x y} : Finset V)) (f := fun _ y => #{z | G.Adj y z})
      (by simp)
    rw [h]
    exact sum_congr rfl fun y _ => by rw [sum_const, smul_eq_mul, mul_comm]
  have hloc := sum_congr rfl
    (fun x (_ : x ∈ (univ : Finset V)) => sum_out_scores_local hG x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hloc
  linarith

/-- **Lemma A4.** `2 Σ_{x → y} c(x, y) + Σ_v d⁺(v) (d⁺(v) - 1) = 2 Σ_v d⁺(v) d⁻(v)`, where
`c(x, y)` is the number of 3-cycles through the arc `x → y`. -/
theorem sum_three_cycles_arc_identity (hG : G.IsTournament) :
    2 * ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} +
        ∑ v : V, #{u | G.Adj v u} * (#{u | G.Adj v u} - 1) =
      2 * ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v} := by
  have h := sum_three_cycles_arc_identity_add hG
  have h' : ∑ v : V, #{u | G.Adj v u} * #{u | G.Adj v u} =
      ∑ v : V, #{u | G.Adj v u} * (#{u | G.Adj v u} - 1) + ∑ v : V, #{u | G.Adj v u} := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (mul_pred_add_self _).symm
  linarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma key_ineq (q d e : ℤ) (h : d + e = 2 * q + 1) :
    2 * (d * e) + 2 * q * d + d ≤ d * d + (3 * q * q + 3 * q) := by
  have he : e = 2 * q + 1 - d := by linarith
  subst he
  have h0 : 0 ≤ (d - q) * (d - q - 1) := by
    rcases le_or_gt d q with h1 | h1
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by omega)
  nlinarith [h0]

/-- **Lemma A4, consequence.** Every tournament on `2n - 2` vertices has an arc lying in at most
`(n - 1) / 2` directed 3-cycles. -/
theorem exists_arc_few_three_cycles (hG : G.IsTournament) {n : ℕ} (hn : 2 ≤ n)
    (hV : Fintype.card V = 2 * n - 2) :
    ∃ x y : V, G.Adj x y ∧ #{z | G.Adj y z ∧ G.Adj z x} ≤ (n - 1) / 2 := by
  by_contra hno
  push Not at hno
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  have hN : Fintype.card V = 2 * q + 2 := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = (q + 2 - 1) / 2 := ⟨_, rfl⟩
  rw [← hk] at hno
  have hqk : 3 * q + 2 ≤ 2 * k + 2 + 2 * q := by omega
  have hid := sum_three_cycles_arc_identity_add hG
  have hSd : 2 * ∑ v : V, #{u | G.Adj v u} = (2 * q + 2) * (2 * q + 1) := by
    have h := two_mul_sum_inside (r := G.Adj) hG.1 hG.2 (univ : Finset V)
    rw [card_univ, hN, show 2 * q + 2 - 1 = 2 * q + 1 by omega] at h
    exact h
  have hpv : ∀ v : V, 2 * (#{u | G.Adj v u} * #{u | G.Adj u v}) + 2 * q * #{u | G.Adj v u} +
      #{u | G.Adj v u} ≤ #{u | G.Adj v u} * #{u | G.Adj v u} + (3 * q * q + 3 * q) := by
    intro v
    have h := out_add_in hG v
    rw [hN, show 2 * q + 2 - 1 = 2 * q + 1 by omega] at h
    have h' := key_ineq (q : ℤ) (#{u | G.Adj v u} : ℤ) (#{u | G.Adj u v} : ℤ)
      (by exact_mod_cast h)
    exact_mod_cast h'
  have hsum := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hpv v)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, hN] at hsum
  have hC : (k + 1) * ∑ v : V, #{u | G.Adj v u} ≤
      ∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V), #{z | G.Adj y z ∧ G.Adj z x} := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    calc (k + 1) * #{u | G.Adj x u}
        = ∑ _y ∈ ({y | G.Adj x y} : Finset V), (k + 1) := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun y hy => hno x y (mem_filter.mp hy).2
  have hm := Nat.mul_le_mul_right (∑ v : V, #{u | G.Adj v u}) hqk
  have hSd' : (3 * q + 2) * (2 * ∑ v : V, #{u | G.Adj v u}) =
      (3 * q + 2) * ((2 * q + 2) * (2 * q + 1)) := by rw [hSd]
  generalize (∑ v : V, #{u | G.Adj v u}) = Sd at *
  generalize (∑ v : V, #{u | G.Adj v u} * #{u | G.Adj v u}) = Sdd at *
  generalize (∑ v : V, #{u | G.Adj v u} * #{u | G.Adj u v}) = Sde at *
  generalize (∑ x : V, ∑ y ∈ ({y | G.Adj x y} : Finset V),
    #{z | G.Adj y z ∧ G.Adj z x}) = C at *
  nlinarith [Nat.zero_le (q * q), Nat.zero_le q]

end Tournament

end SumnerLandauNumeric
