import Mathlib

/-!
# Packing the components across an almost dominant cut

Combinatorial packing ingredient for an oriented-tree embedding across an almost dominant cut
whose wrong arcs form a matching.

There are `c` components (a finite nonempty type `ι`) with positive sizes `s i` summing to `z`
and forbidden cardinalities `e i ≥ 1`, `e i ≤ p`, `∑ e = p + c - 1`, `1 ≤ p ≤ c`, `3 ≤ z`.
The last side of the cut offers `M = 2z - 2 + g` host vertices (`g ≥ 0`, and `g ≥ 1` when `c = p`).

* `MatchingCutPacking.Data.exists_order` : there is an ordering of the components such that before
  each component `i`, `M - (sizes already placed) - e i ≥ max (s i) (2 * s i - 2)`.
* `MatchingCutPacking.Data.nonsingleton_fits`, `singleton_fits`, `exceptional_*` : the stronger
  construction (a non-singleton fits even when every other job is already placed, a singleton
  fits when `e i ≤ z - 2 + g`, at most one exceptional singleton, with its rigid shape).
* `MatchingCutPacking.exists_embedding` : the general embedding, with an abstract per-component
  embedding oracle on any host subset of size `≥ max (s i) (2 * s i - 2)` (this is the
  Sumner-type hypothesis) and per-component forbidden vertex sets, into any digraph (in
  particular a tournament) on at least `M` vertices.
-/

open Finset

namespace MatchingCutPacking

section Numeric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The numerical hypotheses of the abstract packing lemma. -/
structure Data (s e : ι → ℕ) (p z g : ℕ) : Prop where
  s_pos : ∀ i, 1 ≤ s i
  e_pos : ∀ i, 1 ≤ e i
  e_le : ∀ i, e i ≤ p
  sum_s : ∑ i, s i = z
  sum_e : ∑ i, e i = p + Fintype.card ι - 1
  p_pos : 1 ≤ p
  p_le : p ≤ Fintype.card ι
  z_ge : 3 ≤ z
  g_pos : Fintype.card ι = p → 1 ≤ g

variable {s e : ι → ℕ} {p z g : ℕ}

/-- Sum over the other components is at least their number. -/
theorem sum_erase_ge (f : ι → ℕ) (hf : ∀ i, 1 ≤ f i) (i : ι) :
    Fintype.card ι - 1 ≤ ∑ j ∈ univ.erase i, f j := by
  have h : ∑ j ∈ univ.erase i, (1 : ℕ) ≤ ∑ j ∈ univ.erase i, f j :=
    Finset.sum_le_sum fun j _ => hf j
  simpa [Finset.card_erase_of_mem] using h

omit [DecidableEq ι] in
theorem Data.card_pos (h : Data s e p z g) : 1 ≤ Fintype.card ι := h.p_pos.trans h.p_le

omit [DecidableEq ι] in
theorem Data.nonempty (h : Data s e p z g) : Nonempty ι :=
  Fintype.card_pos_iff.mp h.card_pos

omit [DecidableEq ι] in
/-- The number of components is at most `z`. -/
theorem Data.card_le_z (h : Data s e p z g) : Fintype.card ι ≤ z := by
  have : ∑ _i : ι, (1 : ℕ) ≤ ∑ i, s i := Finset.sum_le_sum fun i _ => h.s_pos i
  simpa [h.sum_s] using this

/-- `s i + c ≤ z + 1`: the other `c - 1` jobs have size at least one. -/
theorem Data.s_add_card_le (h : Data s e p z g) (i : ι) :
    s i + Fintype.card ι ≤ z + 1 := by
  have h1 := sum_erase_ge s h.s_pos i
  have h2 := Finset.add_sum_erase univ s (mem_univ i)
  have h3 := h.sum_s
  have := h.card_pos
  omega

/-- The sum of all sizes except `i` is `z - s i`; hence a prefix not containing `i` is bounded. -/
theorem Data.e_sum_erase (h : Data s e p z g) (i : ι) :
    e i + ∑ j ∈ univ.erase i, e j = p + Fintype.card ι - 1 := by
  rw [Finset.add_sum_erase univ e (mem_univ i)]
  exact h.sum_e

/-- Strong fit for non-singleton jobs: they fit as soon as every other job may already be placed. -/
theorem Data.nonsingleton_fits (h : Data s e p z g) {i : ι} (hi : 2 ≤ s i) {used : ℕ}
    (hused : used + s i ≤ z) :
    max (s i) (2 * s i - 2) ≤ (2 * z - 2 + g) - used - e i := by
  have h1 := h.s_add_card_le i
  have h2 := h.e_le i
  have h3 := h.p_le
  have h4 := h.g_pos
  have h5 := h.z_ge
  have : e i + s i ≤ z + g := by
    by_cases hc : Fintype.card ι = p
    · have := h4 hc
      omega
    · omega
  refine max_le_iff.mpr ⟨?_, ?_⟩ <;> omega

omit [DecidableEq ι] in
/-- Strong fit for singletons whose forbidden set is not too large. -/
theorem Data.singleton_fits (h : Data s e p z g) {i : ι} (hi : s i = 1) (he : e i ≤ z - 2 + g)
    {used : ℕ} (hused : used + s i ≤ z) :
    max (s i) (2 * s i - 2) ≤ (2 * z - 2 + g) - used - e i := by
  have h5 := h.z_ge
  refine max_le_iff.mpr ⟨?_, ?_⟩ <;> omega

/-- An exceptional singleton: its forbidden set is too large for the strong construction. -/
def Exceptional (s e : ι → ℕ) (z g : ℕ) (i : ι) : Prop := s i = 1 ∧ z - 2 + g < e i

/-- Rigid shape of an exceptional singleton. -/
theorem Data.exceptional_shape (h : Data s e p z g) {i : ι} (hi : Exceptional s e z g i) :
    (g = 1 ∧ e i = z ∧ Fintype.card ι = z ∧ p = z ∧ ∀ j, j ≠ i → e j = 1) ∨
    (g = 0 ∧ e i = z - 1 ∧ Fintype.card ι = z ∧ p = z - 1 ∧ ∀ j, j ≠ i → e j = 1) := by
  obtain ⟨-, hbig⟩ := hi
  have h1 := h.e_le i
  have h2 := h.p_le
  have h3 := h.card_le_z
  have h4 := h.g_pos
  have h5 := h.z_ge
  have hsum := h.e_sum_erase i
  have hge := sum_erase_ge e h.e_pos i
  have hcard : (univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ i)]; simp
  -- if the other jobs have total weight exactly their number, each has weight one
  have hall : ∑ j ∈ univ.erase i, e j = Fintype.card ι - 1 → ∀ j, j ≠ i → e j = 1 := by
    intro hs j hj
    by_contra hne
    have hlt : 1 < e j := by have := h.e_pos j; omega
    have : ∑ _k ∈ univ.erase i, (1 : ℕ) < ∑ k ∈ univ.erase i, e k :=
      Finset.sum_lt_sum (fun k _ => h.e_pos k) ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hlt⟩
    simp only [sum_const, smul_eq_mul, mul_one, hcard] at this
    omega
  have hpc := h.card_pos
  by_cases hg : g = 0
  · right
    have hcp : Fintype.card ι ≠ p := fun hc => by have := h4 hc; omega
    have hp : p ≤ Fintype.card ι - 1 := by omega
    have hei : e i = z - 1 := by omega
    have hpz : p = z - 1 := by omega
    have hcz : Fintype.card ι = z := by omega
    refine ⟨hg, hei, hcz, hpz, hall ?_⟩
    omega
  · left
    have hg1 : g = 1 := by omega
    have hei : e i = z := by omega
    have hpz : p = z := by omega
    have hcz : Fintype.card ι = z := by omega
    refine ⟨hg1, hei, hcz, hpz, hall ?_⟩
    omega

/-- At most one exceptional singleton remains. -/
theorem Data.exceptional_unique (h : Data s e p z g) {i j : ι}
    (hi : Exceptional s e z g i) (hj : Exceptional s e z g j) : i = j := by
  by_contra hne
  have h5 := h.z_ge
  have hjb := hj.2
  rcases h.exceptional_shape hi with ⟨hg, -, -, -, hall⟩ | ⟨hg, -, -, -, hall⟩ <;>
    have := hall j (Ne.symm hne) <;> omega

omit [DecidableEq ι] in
/-- Exceptional singleton: it fits when placed first (nothing used yet). -/
theorem Data.exceptional_fits_first (h : Data s e p z g) {i : ι} (hi : Exceptional s e z g i) :
    max (s i) (2 * s i - 2) ≤ (2 * z - 2 + g) - 0 - e i := by
  have h1 := h.e_le i
  have h2 := h.p_le
  have h3 := h.card_le_z
  have h5 := h.z_ge
  have := hi.1
  refine max_le_iff.mpr ⟨?_, ?_⟩ <;> omega

/-- Every job that is not exceptional fits after any set of other jobs. -/
theorem Data.fits_of_not_exceptional (h : Data s e p z g) {i : ι}
    (hi : ¬ Exceptional s e z g i) {used : ℕ} (hused : used + s i ≤ z) :
    max (s i) (2 * s i - 2) ≤ (2 * z - 2 + g) - used - e i := by
  by_cases h2 : 2 ≤ s i
  · exact h.nonsingleton_fits h2 hused
  · have h1 : s i = 1 := by have := h.s_pos i; omega
    refine h.singleton_fits h1 ?_ hused
    by_contra hcon
    exact hi ⟨h1, by omega⟩

/-- The ordering of the components: an exceptional singleton (if any) first. -/
theorem Data.exists_order (h : Data s e p z g) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      ∀ pre i post, l = pre ++ i :: post →
        max (s i) (2 * s i - 2) ≤ (2 * z - 2 + g) - (pre.map s).sum - e i := by
  have := h.nonempty
  -- a distinguished element containing the (unique) exceptional singleton, if any
  obtain ⟨i0, hi0⟩ : ∃ i0 : ι, ∀ j, Exceptional s e z g j → j = i0 := by
    by_cases hex : ∃ j, Exceptional s e z g j
    · obtain ⟨j, hj⟩ := hex
      exact ⟨j, fun k hk => h.exceptional_unique hk hj⟩
    · push Not at hex
      exact ⟨Classical.arbitrary ι, fun j hj => absurd hj (hex j)⟩
  have hnd0 : (i0 :: (univ.erase i0).toList).Nodup :=
    List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
  refine ⟨i0 :: (univ.erase i0).toList, hnd0, ?_, ?_⟩
  · intro i
    by_cases hi : i = i0
    · simp [hi]
    · simp [hi]
  · intro pre i post hl
    have hnd : (pre ++ i :: post).Nodup := hl ▸ hnd0
    -- the used size plus own size is at most `z`
    have hbound : (pre.map s).sum + s i ≤ z := by
      have hfin : ∑ j ∈ (pre ++ i :: post).toFinset, s j = ((pre ++ i :: post).map s).sum :=
        List.sum_toFinset s hnd
      have hle : ∑ j ∈ (pre ++ i :: post).toFinset, s j ≤ ∑ j, s j :=
        Finset.sum_le_sum_of_subset (subset_univ _)
      rw [h.sum_s, hfin] at hle
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hle
      omega
    by_cases hex : Exceptional s e z g i
    · have hii : i = i0 := hi0 i hex
      -- the exceptional job is first
      have hpre : pre = [] := by
        cases pre with
        | nil => rfl
        | cons a pre' =>
          exfalso
          have hcons : a :: (pre' ++ i :: post) = i0 :: (univ.erase i0).toList := hl.symm
          have hmem : i ∈ (univ.erase i0).toList := by
            rw [← (List.cons.inj hcons).2]; simp
          simp [hii] at hmem
      subst hpre
      simpa using h.exceptional_fits_first hex
    · exact h.fits_of_not_exceptional hex hbound

end Numeric

section Embedding

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

omit [Fintype ι] in
/-- Greedy construction along an admissible ordering: a partial embedding of the components in
`l`, each avoiding its forbidden set, pairwise disjoint, preserving the arcs of the components. -/
private theorem build [Nonempty V] (α : ι → Type*) [∀ i, Fintype (α i)]
    (D : ∀ i, α i → α i → Prop) (arc : V → V → Prop) (s : ι → ℕ)
    (hcard : ∀ i, Fintype.card (α i) = s i)
    (F : ι → Finset V) (need : ι → ℕ)
    (host : ∀ i (W : Finset V), need i ≤ W.card →
      ∃ f : α i → V, Function.Injective f ∧ (∀ a, f a ∈ W) ∧
        ∀ a b, D i a b → arc (f a) (f b))
    (l : List ι) (hnd : l.Nodup)
    (hfit : ∀ pre i post, l = pre ++ i :: post →
      need i + (pre.map s).sum + (F i).card ≤ Fintype.card V) :
    ∃ f : ∀ i, α i → V,
      (∀ i ∈ l, Function.Injective (f i)) ∧
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ a b, f i a ≠ f j b) ∧
      (∀ i ∈ l, ∀ a, f i a ∉ F i) ∧
      (∀ i ∈ l, ∀ a b, D i a b → arc (f i a) (f i b)) := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ _ => Classical.arbitrary V, by simp, by simp, by simp, by simp⟩
  | append_singleton l' i ih =>
    have hnd2 : l'.Nodup ∧ i ∉ l' := by
      have h1 := List.nodup_reverse.mpr hnd
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.nodup_cons,
        List.nodup_reverse, List.mem_reverse] at h1
      exact ⟨h1.2, h1.1⟩
    obtain ⟨hnd', hil⟩ := hnd2
    obtain ⟨f', hinj, hdisj, hF, harc⟩ := ih hnd' (fun pre j post hl =>
      hfit pre j (post ++ [i]) (by rw [hl]; simp))
    have hne_i : ∀ k ∈ l', k ≠ i := fun k hk h => hil (h ▸ hk)
    have hmem : ∀ j, j ∈ l' ++ [i] → j ∈ l' ∨ j = i := fun j hj => by simpa using hj
    -- the vertices already used
    let U : Finset V := l'.toFinset.biUnion (fun j => univ.image (f' j))
    have hmemU : ∀ j ∈ l', ∀ a, f' j a ∈ U := fun j hj a =>
      Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, Finset.mem_image_of_mem _ (mem_univ a)⟩
    have hUcard : U.card = (l'.map s).sum := by
      rw [← List.sum_toFinset s hnd']
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.card_image_of_injective _ (hinj j (List.mem_toFinset.mp hj)),
          Finset.card_univ, hcard]
      · intro j hj k hk hjk
        refine Finset.disjoint_left.mpr ?_
        intro v hv1 hv2
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hv2
        have hj' : j ∈ l' := by simpa using hj
        have hk' : k ∈ l' := by simpa using hk
        exact hdisj k hk' j hj' hjk.symm b a hb
    -- room for the new component
    have hroom : need i ≤ ((U ∪ F i)ᶜ).card := by
      have h1 := hfit l' i [] (by simp)
      have h2 : (U ∪ F i).card ≤ U.card + (F i).card := Finset.card_union_le _ _
      rw [Finset.card_compl]
      omega
    obtain ⟨g, ginj, gW, garc⟩ := host i _ hroom
    have hgU : ∀ b, g b ∉ U := fun b hb =>
      (Finset.mem_compl.mp (gW b)) (Finset.mem_union_left _ hb)
    have hgF : ∀ b, g b ∉ F i := fun b hb =>
      (Finset.mem_compl.mp (gW b)) (Finset.mem_union_right _ hb)
    obtain ⟨f, hfi, hfj⟩ : ∃ f : ∀ j, α j → V,
        (∀ a, f i a = g a) ∧ ∀ j, j ≠ i → f j = f' j :=
      ⟨Function.update f' i g, fun a => by simp, fun j hj => by simp [hj]⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases hmem j hj with hj' | hj'
      · rw [hfj j (hne_i j hj')]
        exact hinj j hj'
      · subst hj'
        intro a b hab
        rw [hfi, hfi] at hab
        exact ginj hab
    · intro j hj k hk hjk a b
      rcases hmem j hj with hj' | hj' <;> rcases hmem k hk with hk' | hk'
      · rw [hfj j (hne_i j hj'), hfj k (hne_i k hk')]
        exact hdisj j hj' k hk' hjk a b
      · subst hk'
        rw [hfj j (hne_i j hj'), hfi]
        intro hab
        exact hgU b (hab ▸ hmemU j hj' a)
      · subst hj'
        rw [hfi, hfj k (hne_i k hk')]
        intro hab
        exact hgU a (hab ▸ hmemU k hk' b)
      · exact absurd (hj'.trans hk'.symm) hjk
    · intro j hj a
      rcases hmem j hj with hj' | hj'
      · rw [hfj j (hne_i j hj')]
        exact hF j hj' a
      · subst hj'
        rw [hfi]
        exact hgF a
    · intro j hj a b hab
      rcases hmem j hj with hj' | hj'
      · rw [hfj j (hne_i j hj')]
        exact harc j hj' a b hab
      · subst hj'
        rw [hfi, hfi]
        exact garc a b hab

variable {s e : ι → ℕ} {p z g : ℕ}

/-- **Packing theorem.**  Components `α i` (finite, of size `s i`, with arc relations `D i`) are
embedded into a digraph `arc` (for example a tournament) on at least `2 * z - 2 + g` vertices, the
`i`-th component avoiding the vertex set `F i` of size at most `e i`, all components pairwise
disjoint.  The only input about the individual components is the oracle `host`: inside any set of
at least `max (s i) (2 * s i - 2)` vertices the `i`-th component embeds. -/
theorem exists_embedding (α : ι → Type*) [∀ i, Fintype (α i)]
    (D : ∀ i, α i → α i → Prop) (arc : V → V → Prop)
    (h : Data s e p z g) (hcard : ∀ i, Fintype.card (α i) = s i)
    (hV : 2 * z - 2 + g ≤ Fintype.card V)
    (F : ι → Finset V) (hF : ∀ i, (F i).card ≤ e i)
    (host : ∀ i (W : Finset V), max (s i) (2 * s i - 2) ≤ W.card →
      ∃ f : α i → V, Function.Injective f ∧ (∀ a, f a ∈ W) ∧
        ∀ a b, D i a b → arc (f a) (f b)) :
    ∃ f : ∀ i, α i → V,
      (∀ i, Function.Injective (f i)) ∧
      (∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b) ∧
      (∀ i a, f i a ∉ F i) ∧
      (∀ i a b, D i a b → arc (f i a) (f i b)) := by
  have hz := h.z_ge
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l, hnd, hall, hord⟩ := h.exists_order
  obtain ⟨f, h1, h2, h3, h4⟩ := build α D arc s hcard F (fun i => max (s i) (2 * s i - 2))
    host l hnd (fun pre i post hl => by
      have hi := hord pre i post hl
      have hFi := hF i
      have hm : s i ≤ max (s i) (2 * s i - 2) := le_max_left _ _
      have hs := h.s_pos i
      omega)
  exact ⟨f, fun i => h1 i (hall i), fun i j hij => h2 i (hall i) j (hall j) hij,
    fun i => h3 i (hall i), fun i => h4 i (hall i)⟩

/-- The same embedding as a single injective map on the disjoint union of the components. -/
theorem exists_sigma_embedding (α : ι → Type*) [∀ i, Fintype (α i)]
    (D : ∀ i, α i → α i → Prop) (arc : V → V → Prop)
    (h : Data s e p z g) (hcard : ∀ i, Fintype.card (α i) = s i)
    (hV : 2 * z - 2 + g ≤ Fintype.card V)
    (F : ι → Finset V) (hF : ∀ i, (F i).card ≤ e i)
    (host : ∀ i (W : Finset V), max (s i) (2 * s i - 2) ≤ W.card →
      ∃ f : α i → V, Function.Injective f ∧ (∀ a, f a ∈ W) ∧
        ∀ a b, D i a b → arc (f a) (f b)) :
    ∃ f : (Σ i, α i) → V, Function.Injective f ∧ (∀ x, f x ∉ F x.1) ∧
      ∀ i a b, D i a b → arc (f ⟨i, a⟩) (f ⟨i, b⟩) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_embedding α D arc h hcard hV F hF host
  refine ⟨fun x => f x.1 x.2, ?_, fun x => h3 x.1 x.2, fun i a b hab => h4 i a b hab⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  by_cases hij : i = j
  · subst hij
    exact congrArg (Sigma.mk i) (h1 i (show f i a = f i b from hab))
  · exact absurd hab (h2 i j hij a b)

end Embedding

end MatchingCutPacking
