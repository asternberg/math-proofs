import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib

/-!
# Odd-parity matchings in tournaments, and pendant extension of embedded trees

Self-contained: only the statement file of the conjecture and Mathlib are imported.

* `exists_universal_matching_set`: a tournament on `2 * s + 1` vertices has a set `R` of `s`
  vertices such that, for every choice of signs `σ : V → Bool`, the vertices of `R` can be matched
  injectively into the vertices outside `R`, with the arc of the matching leaving `r` when
  `σ r = true` and entering `r` when `σ r = false`.
  The proof is a parity count: the number of matchings with all arcs outward, summed over all
  `R`, is odd (a recurrence on one vertex, mod 2), so one `R` has an odd number of them; flipping
  the sign of one vertex of `R` preserves the parity of the number of matchings of `R`.
* `embeds_of_induced_core_pendant_extension`: if a digraph `D` is a core `C₀` that embeds in every
  tournament on `n - 2` vertices, with pendant vertices attached to distinct vertices of the core,
  then `D` embeds in every tournament on `2 * n - 2` vertices.
* `embeds_of_distinct_leaf_parents_core_bound`: the same for an oriented tree, where the pendant
  vertices are leaves with distinct parents.
-/

namespace SumnerMatchingParity

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

/- # Part 1: parity of matchings -/

section Tournament

variable {V : Type*} {G : Digraph V}

lemma adj_asymm (hG : G.IsTournament) {a b : V} (h : G.Adj a b) : ¬ G.Adj b a :=
  (hG.2 a b (by rintro rfl; exact hG.1 _ h)).mp h

lemma adj_or (hG : G.IsTournament) {a b : V} (hne : a ≠ b) : G.Adj a b ∨ G.Adj b a := by
  by_cases h : G.Adj a b
  · exact Or.inl h
  · exact Or.inr (not_not.mp fun h' => h ((hG.2 a b hne).mpr h'))

end Tournament

section Matchings

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The functions `g` that are the identity outside `R`, map `R` injectively to the outside of
`R`, and satisfy the relation `P r (g r)` for `r ∈ R`. -/
noncomputable def MatchSet (R : Finset V) (P : V → V → Prop) : Finset (V → V) :=
  (Finset.univ : Finset (V → V)).filter (fun g =>
    (∀ x, x ∉ R → g x = x) ∧ (∀ r ∈ R, g r ∉ R) ∧
    (∀ r₁ ∈ R, ∀ r₂ ∈ R, g r₁ = g r₂ → r₁ = r₂) ∧ ∀ r ∈ R, P r (g r))

lemma mem_MatchSet {R : Finset V} {P : V → V → Prop} {g : V → V} :
    g ∈ MatchSet R P ↔ (∀ x, x ∉ R → g x = x) ∧ (∀ r ∈ R, g r ∉ R) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, g r₁ = g r₂ → r₁ = r₂) ∧ ∀ r ∈ R, P r (g r) := by
  simp [MatchSet]

open scoped Classical in
/-- Matchings of `R.erase r₀` into the outside of `R`. -/
noncomputable def PartialSet (R : Finset V) (r₀ : V) (P : V → V → Prop) : Finset (V → V) :=
  (Finset.univ : Finset (V → V)).filter (fun f =>
    (∀ x, x ∉ R.erase r₀ → f x = x) ∧ (∀ r ∈ R.erase r₀, f r ∉ R) ∧
    (∀ r₁ ∈ R.erase r₀, ∀ r₂ ∈ R.erase r₀, f r₁ = f r₂ → r₁ = r₂) ∧
    ∀ r ∈ R.erase r₀, P r (f r))

lemma mem_PartialSet {R : Finset V} {r₀ : V} {P : V → V → Prop} {f : V → V} :
    f ∈ PartialSet R r₀ P ↔ (∀ x, x ∉ R.erase r₀ → f x = x) ∧ (∀ r ∈ R.erase r₀, f r ∉ R) ∧
      (∀ r₁ ∈ R.erase r₀, ∀ r₂ ∈ R.erase r₀, f r₁ = f r₂ → r₁ = r₂) ∧
      ∀ r ∈ R.erase r₀, P r (f r) := by
  simp [PartialSet]

open scoped Classical in
/-- The vertices outside `R` that are not used by the partial matching `f`. -/
noncomputable def UnusedSet (R : Finset V) (r₀ : V) (f : V → V) : Finset V :=
  (Finset.univ \ R) \ (R.erase r₀).image f

lemma card_UnusedSet {R : Finset V} {r₀ : V} (hr₀ : r₀ ∈ R) {f : V → V}
    (hf1 : ∀ r ∈ R.erase r₀, f r ∉ R)
    (hf2 : ∀ r₁ ∈ R.erase r₀, ∀ r₂ ∈ R.erase r₀, f r₁ = f r₂ → r₁ = r₂)
    (hcard : Fintype.card V = 2 * R.card + 1) : (UnusedSet R r₀ f).card = 2 := by
  classical
  have hsub : (R.erase r₀).image f ⊆ Finset.univ \ R := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    simpa using hf1 r hr
  have himg : ((R.erase r₀).image f).card = R.card - 1 := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab => hf2 a ha b hb hab),
      Finset.card_erase_of_mem hr₀]
  have hR : 1 ≤ R.card := Finset.card_pos.2 ⟨r₀, hr₀⟩
  have h1 : (Finset.univ \ R : Finset V).card = Fintype.card V - R.card := Finset.card_univ_sdiff R
  have h2 := Finset.card_sdiff_of_subset hsub
  unfold UnusedSet
  omega

open scoped Classical in
/-- The fiber over a partial matching `f`: the matchings that agree with `f` off `r₀` correspond
to the unused vertices `y` that satisfy `P r₀ y`. -/
lemma fiber_eq {R : Finset V} {r₀ : V} (hr₀ : r₀ ∈ R) {P : V → V → Prop} {f : V → V}
    (hf : f ∈ PartialSet R r₀ P) :
    (MatchSet R P).filter (fun g => Function.update g r₀ r₀ = f) =
      ((UnusedSet R r₀ f).filter (fun y => P r₀ y)).image (Function.update f r₀) := by
  classical
  obtain ⟨hf0, hf1, hf2, hf3⟩ := mem_PartialSet.1 hf
  have hfr₀ : f r₀ = r₀ := hf0 r₀ (by simp)
  ext g
  simp only [Finset.mem_filter, Finset.mem_image, mem_MatchSet, UnusedSet, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hg0, hg1, hg2, hg3⟩, hπ⟩
    refine ⟨g r₀, ⟨⟨hg1 r₀ hr₀, ?_⟩, hg3 r₀ hr₀⟩, ?_⟩
    · intro hmem
      obtain ⟨r, hr, hrg⟩ := hmem
      have hrne : r ≠ r₀ := (Finset.mem_erase.1 hr).1
      have hrR : r ∈ R := (Finset.mem_erase.1 hr).2
      have : f r = g r := by
        rw [← hπ]; simp [Function.update_of_ne hrne]
      rw [this] at hrg
      exact hrne (hg2 r hrR r₀ hr₀ hrg)
    · rw [← hπ]
      funext x
      by_cases hx : x = r₀
      · subst hx; simp
      · simp [Function.update_of_ne hx]
  · rintro ⟨y, ⟨⟨hyR, hyimg⟩, hPy⟩, rfl⟩
    have hyne : ∀ r ∈ R.erase r₀, f r ≠ y := fun r hr h => hyimg ⟨r, hr, h⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      have hxr : x ≠ r₀ := fun h => hx (h ▸ hr₀)
      rw [Function.update_of_ne hxr]
      exact hf0 x (fun h => hx (Finset.mem_of_mem_erase h))
    · intro r hr
      by_cases h : r = r₀
      · subst h; simpa using hyR
      · rw [Function.update_of_ne h]; exact hf1 r (Finset.mem_erase.2 ⟨h, hr⟩)
    · intro r₁ h₁ r₂ h₂ h
      by_cases e1 : r₁ = r₀ <;> by_cases e2 : r₂ = r₀
      · rw [e1, e2]
      · exfalso
        subst e1
        rw [Function.update_self, Function.update_of_ne e2] at h
        exact hyne r₂ (Finset.mem_erase.2 ⟨e2, h₂⟩) h.symm
      · exfalso
        subst e2
        rw [Function.update_self, Function.update_of_ne e1] at h
        exact hyne r₁ (Finset.mem_erase.2 ⟨e1, h₁⟩) h
      · rw [Function.update_of_ne e1, Function.update_of_ne e2] at h
        exact hf2 r₁ (Finset.mem_erase.2 ⟨e1, h₁⟩) r₂ (Finset.mem_erase.2 ⟨e2, h₂⟩) h
    · intro r hr
      by_cases h : r = r₀
      · subst h; simpa using hPy
      · rw [Function.update_of_ne h]; exact hf3 r (Finset.mem_erase.2 ⟨h, hr⟩)
    · rw [Function.update_idem]
      conv_rhs => rw [← Function.update_eq_self r₀ f]
      rw [hfr₀]

lemma project_mem {R : Finset V} {r₀ : V} {P : V → V → Prop} {g : V → V}
    (hg : g ∈ MatchSet R P) : Function.update g r₀ r₀ ∈ PartialSet R r₀ P := by
  obtain ⟨hg0, hg1, hg2, hg3⟩ := mem_MatchSet.1 hg
  refine mem_PartialSet.2 ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x = r₀
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hg0 x (fun hxR => hx (Finset.mem_erase.2 ⟨h, hxR⟩))
  · intro r hr
    rw [Function.update_of_ne (Finset.mem_erase.1 hr).1]
    exact hg1 r (Finset.mem_erase.1 hr).2
  · intro r₁ h₁ r₂ h₂ h
    rw [Function.update_of_ne (Finset.mem_erase.1 h₁).1,
      Function.update_of_ne (Finset.mem_erase.1 h₂).1] at h
    exact hg2 r₁ (Finset.mem_erase.1 h₁).2 r₂ (Finset.mem_erase.1 h₂).2 h
  · intro r hr
    rw [Function.update_of_ne (Finset.mem_erase.1 hr).1]
    exact hg3 r (Finset.mem_erase.1 hr).2

lemma PartialSet_congr {R : Finset V} {r₀ : V} {P P' : V → V → Prop}
    (hPP' : ∀ r ∈ R, r ≠ r₀ → ∀ y, P' r y ↔ P r y) :
    PartialSet R r₀ P' = PartialSet R r₀ P := by
  ext f
  rw [mem_PartialSet, mem_PartialSet]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall₂_congr (fun r hr => ?_)
  exact hPP' r (Finset.mem_erase.1 hr).2 (Finset.mem_erase.1 hr).1 _

/-- Flipping the relation of one row `r₀` to its complement: the numbers of matchings add up to
twice the number of partial matchings. -/
lemma flip_card_add {R : Finset V} {r₀ : V} (hr₀ : r₀ ∈ R) {P P' : V → V → Prop}
    (hPP' : ∀ r ∈ R, r ≠ r₀ → ∀ y, P' r y ↔ P r y)
    (hcomp : ∀ y, y ∉ R → (P' r₀ y ↔ ¬ P r₀ y))
    (hcard : Fintype.card V = 2 * R.card + 1) :
    (MatchSet R P).card + (MatchSet R P').card = 2 * (PartialSet R r₀ P).card := by
  classical
  have hPart : PartialSet R r₀ P' = PartialSet R r₀ P := PartialSet_congr hPP'
  have hA : (MatchSet R P).card = ∑ f ∈ PartialSet R r₀ P,
      ((MatchSet R P).filter (fun g => Function.update g r₀ r₀ = f)).card :=
    Finset.card_eq_sum_card_fiberwise (fun g hg => project_mem hg)
  have hB : (MatchSet R P').card = ∑ f ∈ PartialSet R r₀ P,
      ((MatchSet R P').filter (fun g => Function.update g r₀ r₀ = f)).card := by
    rw [← hPart]
    exact Finset.card_eq_sum_card_fiberwise (fun g hg => project_mem hg)
  rw [hA, hB, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  have hf' : f ∈ PartialSet R r₀ P' := by rw [hPart]; exact hf
  rw [fiber_eq hr₀ hf, fiber_eq hr₀ hf',
    Finset.card_image_of_injective _ (Function.update_injective f r₀),
    Finset.card_image_of_injective _ (Function.update_injective f r₀)]
  obtain ⟨_, hf1, hf2, _⟩ := mem_PartialSet.1 hf
  have hU := card_UnusedSet hr₀ hf1 hf2 hcard
  have : (UnusedSet R r₀ f).filter (fun y => P' r₀ y) =
      (UnusedSet R r₀ f).filter (fun y => ¬ P r₀ y) := by
    refine Finset.filter_congr (fun y hy => ?_)
    have hyR : y ∉ R := by
      simp only [UnusedSet, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
      exact hy.1
    exact hcomp y hyR
  rw [this, Finset.card_filter_add_card_filter_not, hU]

/-- Parity of the number of matchings is unchanged when one row is flipped. -/
lemma odd_iff_of_flip {R : Finset V} {r₀ : V} (hr₀ : r₀ ∈ R) {P P' : V → V → Prop}
    (hPP' : ∀ r ∈ R, r ≠ r₀ → ∀ y, P' r y ↔ P r y)
    (hcomp : ∀ y, y ∉ R → (P' r₀ y ↔ ¬ P r₀ y))
    (hcard : Fintype.card V = 2 * R.card + 1) :
    Odd (MatchSet R P).card ↔ Odd (MatchSet R P').card := by
  have h := flip_card_add hr₀ hPP' hcomp hcard
  simp only [Nat.odd_iff]
  omega

/- ## Counting outward matchings inside a vertex set -/

section Count

variable {G : Digraph V}

/-- `g` is an outward matching with tails `R` and heads inside `A`. -/
def Good (G : Digraph V) (A R : Finset V) (g : V → V) : Prop :=
  R ⊆ A ∧ (∀ x, x ∉ R → g x = x) ∧ (∀ r ∈ R, g r ∈ A ∧ g r ∉ R) ∧
    (∀ r₁ ∈ R, ∀ r₂ ∈ R, g r₁ = g r₂ → r₁ = r₂) ∧ ∀ r ∈ R, G.Adj r (g r)

open scoped Classical in
/-- All pairs `(R, g)` with `#R = k` and `g` an outward matching of tails `R` inside `A`. -/
noncomputable def TSet (G : Digraph V) (A : Finset V) (k : ℕ) : Finset (Finset V × (V → V)) :=
  (((Finset.univ : Finset V).powersetCard k) ×ˢ (Finset.univ : Finset (V → V))).filter
    (fun p => Good G A p.1 p.2)

lemma mem_TSet {A : Finset V} {k : ℕ} {p : Finset V × (V → V)} :
    p ∈ TSet G A k ↔ p.1.card = k ∧ Good G A p.1 p.2 := by
  simp [TSet, Finset.mem_powersetCard]

omit [Fintype V] in
lemma Good.two_mul_le {A R : Finset V} {g : V → V} (h : Good G A R g) :
    2 * R.card ≤ A.card := by
  have hdisj : Disjoint R (R.image g) := by
    refine Finset.disjoint_left.2 ?_
    intro x hx hx'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx'
    exact (h.2.2.1 r hr).2 hx
  have hcard : (R.image g).card = R.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => h.2.2.2.1 a ha b hb hab)
  have hsub : R ∪ R.image g ⊆ A := by
    refine Finset.union_subset h.1 ?_
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    exact (h.2.2.1 r hr).1
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcard] at this
  omega

lemma TSet_card_eq_zero {A : Finset V} {k : ℕ} (h : A.card < 2 * k) : (TSet G A k).card = 0 := by
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem (fun p hp => ?_)
  obtain ⟨hk, hgood⟩ := mem_TSet.1 hp
  have := hgood.two_mul_le
  omega

lemma TSet_zero_card (A : Finset V) : (TSet G A 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(∅, id), ?_⟩
  ext ⟨R, g⟩
  simp only [mem_TSet, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hR, hgood⟩
    have hR' : R = ∅ := Finset.card_eq_zero.1 hR
    refine ⟨hR', ?_⟩
    funext x
    exact hgood.2.1 x (by simp [hR'])
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [Good]

/-- Matchings with `u` matched to `v` along the arc `u → v` correspond to matchings of
the remaining vertices. -/
lemma card_edge (A : Finset V) (k : ℕ) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hadj : G.Adj u v) :
    ((TSet G A (k + 1)).filter (fun p => u ∈ p.1 ∧ p.2 u = v)).card =
      (TSet G ((A.erase u).erase v) k).card := by
  classical
  refine Finset.card_nbij' (fun p => (p.1.erase u, Function.update p.2 u u))
    (fun q => (insert u q.1, Function.update q.2 u v)) ?_ ?_ ?_ ?_
  · rintro ⟨R, g⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, mem_TSet] at hp
    obtain ⟨⟨hk, hRA, hg0, hg1, hg2, hg3⟩, huR, hgu⟩ := hp
    have hvR : v ∉ R := hgu ▸ (hg1 u huR).2
    dsimp only
    rw [Finset.mem_coe, mem_TSet]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Finset.card_erase_of_mem huR, hk]
    · intro x hx
      have hxu : x ≠ u := (Finset.mem_erase.1 hx).1
      have hxR : x ∈ R := (Finset.mem_erase.1 hx).2
      simp only [Finset.mem_erase]
      exact ⟨fun h => hvR (h ▸ hxR), hxu, hRA hxR⟩
    · intro x hx
      by_cases h : x = u
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact hg0 x (fun hxR => hx (Finset.mem_erase.2 ⟨h, hxR⟩))
    · intro r hr
      have hru : r ≠ u := (Finset.mem_erase.1 hr).1
      have hrR : r ∈ R := (Finset.mem_erase.1 hr).2
      simp only [Function.update_of_ne hru]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_erase]
        refine ⟨?_, ?_, (hg1 r hrR).1⟩
        · intro h
          exact hru (hg2 r hrR u huR (h.trans hgu.symm))
        · intro h
          exact (hg1 r hrR).2 (h ▸ huR)
      · intro h
        exact (hg1 r hrR).2 (Finset.mem_of_mem_erase h)
    · intro r₁ h₁ r₂ h₂ h
      rw [Function.update_of_ne (Finset.mem_erase.1 h₁).1,
        Function.update_of_ne (Finset.mem_erase.1 h₂).1] at h
      exact hg2 r₁ (Finset.mem_erase.1 h₁).2 r₂ (Finset.mem_erase.1 h₂).2 h
    · intro r hr
      rw [Function.update_of_ne (Finset.mem_erase.1 hr).1]
      exact hg3 r (Finset.mem_erase.1 hr).2
  · rintro ⟨R, g⟩ hq
    simp only [Finset.mem_coe, mem_TSet] at hq
    obtain ⟨hk, hRA, hg0, hg1, hg2, hg3⟩ := hq
    have huR : u ∉ R := fun h => by simpa using hRA h
    have hRu : ∀ x ∈ R, x ≠ u ∧ x ≠ v ∧ x ∈ A := fun x hx => by
      have := hRA hx
      simp only [Finset.mem_erase] at this
      exact ⟨this.2.1, this.1, this.2.2⟩
    simp only [Finset.mem_coe, Finset.mem_filter, mem_TSet]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by simp⟩
    · simp [Finset.card_insert_of_notMem huR, hk]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h
      · exact hu
      · exact (hRu x h).2.2
    · intro x hx
      have hxu : x ≠ u := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hxu]
      exact hg0 x (fun h => hx (Finset.mem_insert_of_mem h))
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · simp only [Function.update_self]
        refine ⟨hv, ?_⟩
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact huv h.symm
        · exact (hRu v h).2.1 rfl
      · have hru := (hRu r hr).1
        rw [Function.update_of_ne hru]
        have h1 := hg1 r hr
        have h1' := h1.1
        simp only [Finset.mem_erase] at h1'
        refine ⟨h1'.2.2, ?_⟩
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact h1'.2.1 h
        · exact h1.2 h
    · intro r₁ h₁ r₂ h₂ h
      rcases Finset.mem_insert.1 h₁ with e1 | h₁ <;> rcases Finset.mem_insert.1 h₂ with e2 | h₂
      · rw [e1, e2]
      · exfalso
        rw [e1, Function.update_self, Function.update_of_ne (hRu r₂ h₂).1] at h
        have := (hg1 r₂ h₂).1
        simp only [Finset.mem_erase] at this
        exact this.1 h.symm
      · exfalso
        rw [e2, Function.update_self, Function.update_of_ne (hRu r₁ h₁).1] at h
        have := (hg1 r₁ h₁).1
        simp only [Finset.mem_erase] at this
        exact this.1 h
      · rw [Function.update_of_ne (hRu r₁ h₁).1, Function.update_of_ne (hRu r₂ h₂).1] at h
        exact hg2 r₁ h₁ r₂ h₂ h
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · simpa using hadj
      · rw [Function.update_of_ne (hRu r hr).1]
        exact hg3 r hr
  · rintro ⟨R, g⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    obtain ⟨_, huR, hgu⟩ := hp
    simp only [Prod.mk.injEq]
    refine ⟨Finset.insert_erase huR, ?_⟩
    rw [Function.update_idem]
    exact Function.update_eq_self_iff.2 hgu.symm
  · rintro ⟨R, g⟩ hq
    simp only [Finset.mem_coe, mem_TSet] at hq
    obtain ⟨hk, hRA, hg0, hg1, hg2, hg3⟩ := hq
    have huR : u ∉ R := fun h => by simpa using hRA h
    simp only [Prod.mk.injEq]
    refine ⟨Finset.erase_insert huR, ?_⟩
    rw [Function.update_idem]
    exact Function.update_eq_self_iff.2 (hg0 u huR).symm

/-- Recurrence on one vertex `x₀`: either it is unmatched, or it is matched to one `y`. -/
lemma TSet_rec (hG : G.IsTournament) {A : Finset V} {x₀ : V} (hx₀ : x₀ ∈ A) (k : ℕ) :
    (TSet G A (k + 1)).card = (TSet G (A.erase x₀) (k + 1)).card +
      ∑ y ∈ A.erase x₀, (TSet G ((A.erase x₀).erase y) k).card := by
  classical
  let T := TSet G A (k + 1)
  let cov : Finset V × (V → V) → Prop := fun p => x₀ ∈ p.1 ∨ ∃ r ∈ p.1, p.2 r = x₀
  let C : V → Finset V × (V → V) → Prop := fun y p =>
    (x₀ ∈ p.1 ∧ p.2 x₀ = y) ∨ (y ∈ p.1 ∧ p.2 y = x₀)
  have h1 : T.filter (fun p => ¬ cov p) = TSet G (A.erase x₀) (k + 1) := by
    ext ⟨R, g⟩
    simp only [T, cov, Finset.mem_filter, mem_TSet]
    constructor
    · rintro ⟨⟨hk, hRA, hg0, hg1, hg2, hg3⟩, hn⟩
      refine ⟨hk, ?_, hg0, ?_, hg2, hg3⟩
      · intro x hx
        exact Finset.mem_erase.2 ⟨fun h => hn (Or.inl (h ▸ hx)), hRA hx⟩
      · intro r hr
        exact ⟨Finset.mem_erase.2 ⟨fun h => hn (Or.inr ⟨r, hr, h⟩), (hg1 r hr).1⟩, (hg1 r hr).2⟩
    · rintro ⟨hk, hRA, hg0, hg1, hg2, hg3⟩
      refine ⟨⟨hk, hRA.trans (Finset.erase_subset _ _), hg0, ?_, hg2, hg3⟩, ?_⟩
      · intro r hr
        exact ⟨Finset.mem_of_mem_erase (hg1 r hr).1, (hg1 r hr).2⟩
      · rintro (h | ⟨r, hr, h⟩)
        · simpa using hRA h
        · have := (hg1 r hr).1
          rw [h] at this
          simp at this
  have h2 : T.filter cov = (A.erase x₀).biUnion (fun y => T.filter (C y)) := by
    ext ⟨R, g⟩
    simp only [T, cov, C, Finset.mem_filter, Finset.mem_biUnion, mem_TSet]
    constructor
    · rintro ⟨⟨hk, hRA, hg0, hg1, hg2, hg3⟩, hc⟩
      rcases hc with h | ⟨r, hr, hgr⟩
      · refine ⟨g x₀, Finset.mem_erase.2 ⟨?_, (hg1 x₀ h).1⟩, ⟨hk, hRA, hg0, hg1, hg2, hg3⟩,
          Or.inl ⟨h, rfl⟩⟩
        intro e
        exact (hg1 x₀ h).2 (by rw [e]; exact h)
      · refine ⟨r, Finset.mem_erase.2 ⟨?_, hRA hr⟩, ⟨hk, hRA, hg0, hg1, hg2, hg3⟩,
          Or.inr ⟨hr, hgr⟩⟩
        intro e
        exact (hg1 r hr).2 (by rw [hgr, ← e]; exact hr)
    · rintro ⟨y, _, hp, hC⟩
      refine ⟨hp, ?_⟩
      rcases hC with ⟨h, _⟩ | ⟨h, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, h, e⟩
  have h3 : ∀ y ∈ A.erase x₀, ∀ y' ∈ A.erase x₀, y ≠ y' →
      Disjoint (T.filter (C y)) (T.filter (C y')) := by
    intro y _ y' _ hne
    refine Finset.disjoint_left.2 ?_
    rintro ⟨R, g⟩ h h'
    simp only [T, C, Finset.mem_filter, mem_TSet] at h h'
    obtain ⟨⟨_, _, _, hg1, hg2, _⟩, hC⟩ := h
    obtain ⟨_, hC'⟩ := h'
    rcases hC with ⟨hx, e⟩ | ⟨hy, e⟩ <;> rcases hC' with ⟨hx', e'⟩ | ⟨hy', e'⟩
    · exact hne (e.symm.trans e')
    · exact (hg1 y' hy').2 (by rw [e']; exact hx)
    · exact (hg1 y hy).2 (by rw [e]; exact hx')
    · exact hne (hg2 y hy y' hy' (e.trans e'.symm))
  have h4 : ∀ y ∈ A.erase x₀, (T.filter (C y)).card = (TSet G ((A.erase x₀).erase y) k).card := by
    intro y hy
    have hyx : y ≠ x₀ := (Finset.mem_erase.1 hy).1
    have hyA : y ∈ A := (Finset.mem_erase.1 hy).2
    rcases adj_or hG (Ne.symm hyx) with hadj | hadj
    · rw [← card_edge A k hx₀ hyA (Ne.symm hyx) hadj]
      congr 1
      refine Finset.filter_congr (fun p hp => ?_)
      obtain ⟨R, g⟩ := p
      simp only [T, mem_TSet] at hp
      simp only [C]
      constructor
      · rintro (h | ⟨hyR, e⟩)
        · exact h
        · exfalso
          have := hp.2.2.2.2.2 y hyR
          rw [e] at this
          exact adj_asymm hG hadj this
      · exact Or.inl
    · rw [Finset.erase_right_comm, ← card_edge A k hyA hx₀ hyx hadj]
      congr 1
      refine Finset.filter_congr (fun p hp => ?_)
      obtain ⟨R, g⟩ := p
      simp only [T, mem_TSet] at hp
      simp only [C]
      constructor
      · rintro (⟨hxR, e⟩ | h)
        · exfalso
          have := hp.2.2.2.2.2 x₀ hxR
          rw [e] at this
          exact adj_asymm hG hadj this
        · exact h
      · exact Or.inr
  have htot := Finset.card_filter_add_card_filter_not (s := T) cov
  rw [h1, h2, Finset.card_biUnion h3, Finset.sum_congr rfl h4] at htot
  rw [← htot]
  exact add_comm _ _

lemma sum_mod_two_of_odd {ι : Type*} (S : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ S, f i % 2 = 1) :
    (∑ i ∈ S, f i) % 2 = S.card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

/-- The parity theorem: perfect and near-perfect outward matchings are odd in number. -/
lemma odd_TSet (hG : G.IsTournament) : ∀ k : ℕ,
    (∀ A : Finset V, A.card = 2 * k → Odd (TSet G A k).card) ∧
    (∀ A : Finset V, A.card = 2 * k + 1 → Odd (TSet G A k).card) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun A _ => by rw [TSet_zero_card]; exact odd_one,
      fun A _ => by rw [TSet_zero_card]; exact odd_one⟩
  | succ k ih =>
    have perf : ∀ A : Finset V, A.card = 2 * (k + 1) → Odd (TSet G A (k + 1)).card := by
      intro A hA
      obtain ⟨x₀, hx₀⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
      have hE : (A.erase x₀).card = 2 * k + 1 := by rw [Finset.card_erase_of_mem hx₀]; omega
      have hz : (TSet G (A.erase x₀) (k + 1)).card = 0 := TSet_card_eq_zero (by omega)
      have hs := sum_mod_two_of_odd (A.erase x₀)
        (fun y => (TSet G ((A.erase x₀).erase y) k).card) (fun y hy => by
          have := ih.1 ((A.erase x₀).erase y) (by rw [Finset.card_erase_of_mem hy]; omega)
          exact Nat.odd_iff.1 this)
      rw [TSet_rec hG hx₀, hz, Nat.odd_iff]
      omega
    refine ⟨perf, ?_⟩
    intro A hA
    obtain ⟨x₀, hx₀⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    have hE : (A.erase x₀).card = 2 * (k + 1) := by rw [Finset.card_erase_of_mem hx₀]; omega
    have h1 := Nat.odd_iff.1 (perf (A.erase x₀) hE)
    have hs := sum_mod_two_of_odd (A.erase x₀)
      (fun y => (TSet G ((A.erase x₀).erase y) k).card) (fun y hy => by
        have := ih.2 ((A.erase x₀).erase y) (by rw [Finset.card_erase_of_mem hy]; omega)
        exact Nat.odd_iff.1 this)
    rw [TSet_rec hG hx₀, Nat.odd_iff]
    omega

/-- The number of outward matchings summed over all `R` is the cardinality of `TSet`. -/
lemma TSet_univ_card (G : Digraph V) (s : ℕ) :
    (TSet G Finset.univ s).card =
      ∑ R ∈ (Finset.univ : Finset V).powersetCard s,
        (MatchSet R (fun r y => G.Adj r y)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := (Finset.univ : Finset V).powersetCard s)]
  · refine Finset.sum_congr rfl (fun R hR => ?_)
    have hRs : R.card = s := (Finset.mem_powersetCard.1 hR).2
    refine Finset.card_nbij' (fun p => p.2) (fun g => (R, g)) ?_ ?_ ?_ ?_
    · rintro ⟨R', g⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, mem_TSet] at hp
      obtain ⟨⟨_, _, hg0, hg1, hg2, hg3⟩, rfl⟩ := hp
      simp only [Finset.mem_coe]
      exact mem_MatchSet.2 ⟨hg0, fun r hr => (hg1 r hr).2, hg2, hg3⟩
    · intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter, mem_TSet]
      obtain ⟨hg0, hg1, hg2, hg3⟩ := mem_MatchSet.1 (Finset.mem_coe.1 hg)
      exact ⟨⟨hRs, Finset.subset_univ _, hg0, fun r hr => ⟨Finset.mem_univ _, hg1 r hr⟩, hg2,
        hg3⟩, trivial⟩
    · rintro ⟨R', g⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      simp only [← hp.2]
    · intro g _
      rfl
  · intro p hp
    obtain ⟨hk, _⟩ := mem_TSet.1 hp
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hk⟩

lemma exists_R_odd (hG : G.IsTournament) {s : ℕ} (hV : Fintype.card V = 2 * s + 1) :
    ∃ R : Finset V, R.card = s ∧ Odd (MatchSet R (fun r y => G.Adj r y)).card := by
  have hodd := (odd_TSet hG s).2 Finset.univ (by rw [Finset.card_univ]; exact hV)
  rw [TSet_univ_card] at hodd
  by_contra hcon
  have hcon : ∀ R : Finset V, R.card = s → ¬ Odd (MatchSet R (fun r y => G.Adj r y)).card :=
    fun R hR ho => hcon ⟨R, hR, ho⟩
  have : Even (∑ R ∈ (Finset.univ : Finset V).powersetCard s,
      (MatchSet R (fun r y => G.Adj r y)).card) := by
    refine Finset.even_sum _ (fun R hR => ?_)
    have hRs : R.card = s := (Finset.mem_powersetCard.1 hR).2
    exact Nat.not_odd_iff_even.1 (hcon R hRs)
  exact (Nat.not_even_iff_odd.2 hodd) this

/-- The sign-prescribed relation: out of `r` if `σ r`, into `r` otherwise. -/
def Psig (G : Digraph V) (σ : V → Bool) (r y : V) : Prop :=
  if σ r = true then G.Adj r y else G.Adj y r

lemma MatchSet_congr {R : Finset V} {P P' : V → V → Prop} (h : ∀ r ∈ R, ∀ y, P r y ↔ P' r y) :
    MatchSet R P = MatchSet R P' := by
  ext g
  simp only [mem_MatchSet]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, c, fun r hr => (h r hr _).1 (d r hr)⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, c, fun r hr => (h r hr _).2 (d r hr)⟩

lemma odd_MatchSet_sign (hG : G.IsTournament) {R : Finset V}
    (hcard : Fintype.card V = 2 * R.card + 1)
    (hodd : Odd (MatchSet R (fun r y => G.Adj r y)).card) (σ : V → Bool) :
    Odd (MatchSet R (Psig G σ)).card := by
  classical
  have hbase : MatchSet R (Psig G (fun _ => true)) = MatchSet R (fun r y => G.Adj r y) :=
    MatchSet_congr (fun r _ y => by simp [Psig])
  have key : ∀ S : Finset V, S ⊆ R → ∀ σ : V → Bool, (∀ r ∈ R, r ∉ S → σ r = true) →
      (Odd (MatchSet R (Psig G σ)).card ↔ Odd (MatchSet R (Psig G (fun _ => true))).card) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ σ hσ
      have : MatchSet R (Psig G σ) = MatchSet R (Psig G (fun _ => true)) :=
        MatchSet_congr (fun r hr y => by simp [Psig, hσ r hr (Finset.notMem_empty r)])
      rw [this]
    | insert a S ha ih =>
      intro hSR σ hσ
      have haR : a ∈ R := hSR (Finset.mem_insert_self _ _)
      have hσ' : ∀ r ∈ R, r ∉ S → Function.update σ a true r = true := by
        intro r hr hrS
        by_cases hra : r = a
        · subst hra; simp
        · rw [Function.update_of_ne hra]
          exact hσ r hr (by simp [hra, hrS])
      have h1 := ih ((Finset.subset_insert _ _).trans hSR) _ hσ'
      by_cases hσa : σ a = true
      · have : Function.update σ a true = σ := by
          rw [Function.update_eq_self_iff]; exact hσa.symm
        rw [this] at h1
        exact h1
      · have hfl := odd_iff_of_flip (R := R) (r₀ := a) haR
          (P := Psig G (Function.update σ a true)) (P' := Psig G σ)
          (fun r _ hra y => by simp [Psig, Function.update_of_ne hra])
          (fun y hy => by
            have hya : y ≠ a := fun h => hy (h ▸ haR)
            have hσf : σ a = false := by simpa using hσa
            have := hG.2 y a hya
            simp [Psig, hσf, this])
          hcard
        rw [← hfl]
        exact h1
  have := key (R.filter (fun r => σ r = false)) (Finset.filter_subset _ _) σ (by
    intro r hr hrS
    simpa [hr] using hrS)
  rw [this, hbase]
  exact hodd

end Count

end Matchings

/-- **Universal odd-parity matching theorem.** A tournament on `2 * s + 1` vertices has a set `R`
of `s` vertices such that for every sign prescription `σ`, the vertices of `R` are matched
injectively into the outside of `R`, by an arc out of `r` when `σ r` and into `r` otherwise. -/
theorem exists_universal_matching_set {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}
    (hV : Fintype.card V = 2 * s + 1) (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) :
    ∃ R : Finset V, R.card = s ∧ ∀ σ : V → Bool, ∃ g : V → V,
      (∀ r ∈ R, g r ∉ R) ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, g r₁ = g r₂ → r₁ = r₂) ∧
      ∀ r ∈ R, (σ r = true → G.Adj r (g r)) ∧ (σ r = false → G.Adj (g r) r) := by
  obtain ⟨R, hRs, hodd⟩ := exists_R_odd hG hV
  refine ⟨R, hRs, fun σ => ?_⟩
  have hcard : Fintype.card V = 2 * R.card + 1 := by rw [hRs]; exact hV
  have hσ := odd_MatchSet_sign hG hcard hodd σ
  obtain ⟨g, hg⟩ : (MatchSet R (Psig G σ)).Nonempty :=
    Finset.card_pos.1 (Nat.pos_of_ne_zero (by rintro h; rw [h] at hσ; exact absurd hσ (by simp)))
  obtain ⟨_, hg1, hg2, hg3⟩ := mem_MatchSet.1 hg
  refine ⟨g, hg1, hg2, fun r hr => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hg3 r hr
    simpa [Psig, h] using this
  · have := hg3 r hr
    simpa [Psig, h] using this

/- # Part 2: pendant extension of an embedded core -/

section Pendant

/-- The subdigraph of `D` induced on the finset `S`. -/
def indDigraph {W : Type*} (D : Digraph W) (S : Finset W) : Digraph {w // w ∈ S} :=
  ⟨fun u v => D.Adj u.1 v.1⟩

lemma isTournament_ind {V : Type*} {G : Digraph V} (hG : G.IsTournament) (S : Finset V) :
    (indDigraph G S).IsTournament :=
  ⟨fun u => hG.1 u.1, fun u v huv => hG.2 u.1 v.1 (fun h => huv (Subtype.ext h))⟩

/-- **Pendant extension.** Let `C₀` be a core of `D` that embeds in every tournament on `n - 2`
vertices, and suppose every vertex outside the core is joined to exactly one core vertex, no two
outside vertices are joined to each other, and distinct outside vertices have distinct core
neighbours. Then `D` embeds in every tournament on `2 * n - 2` vertices. -/
theorem embeds_of_induced_core_pendant_extension
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (G : Digraph V) (hG : G.IsTournament)
    {n : ℕ} (hn : 3 ≤ n) (hV : Fintype.card V = 2 * n - 2) (C₀ : Finset W)
    (hasymm : ∀ a b, D.Adj a b → ¬ D.Adj b a)
    (hnone : ∀ x ∉ C₀, ∀ y ∉ C₀, ¬ D.Adj x y)
    (hpar : ∀ l, l ∉ C₀ → ∃ p ∈ C₀, D.Adj l p ∨ D.Adj p l)
    (hone : ∀ l ∉ C₀, ∀ p₁ ∈ C₀, ∀ p₂ ∈ C₀,
      (D.Adj l p₁ ∨ D.Adj p₁ l) → (D.Adj l p₂ ∨ D.Adj p₂ l) → p₁ = p₂)
    (hdist : ∀ l₁ ∉ C₀, ∀ l₂ ∉ C₀, ∀ p ∈ C₀,
      (D.Adj l₁ p ∨ D.Adj p l₁) → (D.Adj l₂ p ∨ D.Adj p l₂) → l₁ = l₂)
    (hcore : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Digraph U),
      Fintype.card U = n - 2 → H.IsTournament → Embeds (indDigraph D C₀) H) :
    Embeds D G := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hV' : Fintype.card {v : V // v ≠ v₀} = 2 * (n - 2) + 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hV]
    omega
  let G' : Digraph {v : V // v ≠ v₀} := ⟨fun a b => G.Adj a.1 b.1⟩
  have hG' : G'.IsTournament :=
    ⟨fun a => hG.1 a.1, fun a b hab => hG.2 a.1 b.1 (fun h => hab (Subtype.ext h))⟩
  obtain ⟨R, hRs, hR⟩ := exists_universal_matching_set hV' G' hG'
  obtain ⟨f₀, hf₀⟩ := hcore (indDigraph G' R) (by rw [Fintype.card_coe, hRs])
    (isTournament_ind hG' R)
  choose par hparC hparN using hpar
  let E : {v : V // v ≠ v₀} → Prop := fun r =>
    ∃ l, ∃ _ : l ∉ C₀, ∃ c : {w // w ∈ C₀}, (f₀ c).1 = r ∧ D.Adj l c.1
  let σ : {v : V // v ≠ v₀} → Bool := fun r => decide (¬ E r)
  obtain ⟨g, hg1, hg2, hg3⟩ := hR σ
  have hparEq : ∀ l (hl : l ∉ C₀) (c : W) (hc : c ∈ C₀), (D.Adj l c ∨ D.Adj c l) →
      par l hl = c := fun l hl c hc h => hone l hl _ (hparC l hl) c hc (hparN l hl) h
  let φ : W → V := fun w =>
    if hw : w ∈ C₀ then ((f₀ ⟨w, hw⟩).1).1 else (g (f₀ ⟨par w hw, hparC w hw⟩).1).1
  have φin : ∀ w (hw : w ∈ C₀), φ w = ((f₀ ⟨w, hw⟩).1).1 := fun w hw => dif_pos hw
  have φout : ∀ w (hw : w ∉ C₀), φ w = (g (f₀ ⟨par w hw, hparC w hw⟩).1).1 :=
    fun w hw => dif_neg hw
  -- the sign at the image of a core vertex that has an outside neighbour
  have σtrue : ∀ (a b : W) (ha : a ∈ C₀) (hb : b ∉ C₀), D.Adj a b → σ (f₀ ⟨a, ha⟩).1 = true := by
    intro a b ha hb hab
    simp only [σ, decide_eq_true_eq]
    rintro ⟨l', hl', c', hc', hD⟩
    have hc'eq : c' = ⟨a, ha⟩ := hf₀ (Subtype.ext hc')
    subst hc'eq
    have := hdist l' hl' b hb a ha (Or.inl hD) (Or.inr hab)
    subst this
    exact hasymm _ _ hab hD
  have σfalse : ∀ (a b : W) (ha : a ∈ C₀) (hb : b ∉ C₀), D.Adj b a →
      σ (f₀ ⟨a, ha⟩).1 = false := by
    intro a b ha hb hba
    simp only [σ, decide_eq_false_iff_not, not_not]
    exact ⟨b, hb, ⟨a, ha⟩, rfl, hba⟩
  have hadj : ∀ {a b : W}, D.Adj a b → G.Adj (φ a) (φ b) := by
    intro a b hab
    by_cases ha : a ∈ C₀ <;> by_cases hb : b ∈ C₀
    · rw [φin a ha, φin b hb]
      exact f₀.map_adj' (show (indDigraph D C₀).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    · rw [φin a ha, φout b hb]
      have hp : par b hb = a := hparEq b hb a ha (Or.inr hab)
      have hf : f₀ ⟨par b hb, hparC b hb⟩ = f₀ ⟨a, ha⟩ := by congr 1; exact Subtype.ext hp
      rw [hf]
      exact (hg3 _ (f₀ ⟨a, ha⟩).2).1 (σtrue a b ha hb hab)
    · rw [φout a ha, φin b hb]
      have hp : par a ha = b := hparEq a ha b hb (Or.inl hab)
      have hf : f₀ ⟨par a ha, hparC a ha⟩ = f₀ ⟨b, hb⟩ := by congr 1; exact Subtype.ext hp
      rw [hf]
      exact (hg3 _ (f₀ ⟨b, hb⟩).2).2 (σfalse b a hb ha hab)
    · exact absurd hab (hnone a ha b hb)
  refine ⟨⟨φ, fun h => hadj h⟩, ?_⟩
  show Function.Injective φ
  intro a b hab
  by_cases ha : a ∈ C₀ <;> by_cases hb : b ∈ C₀
  · rw [φin a ha, φin b hb] at hab
    have := hf₀ (Subtype.ext (Subtype.ext hab))
    exact congrArg Subtype.val this
  · exfalso
    rw [φin a ha, φout b hb] at hab
    exact hg1 _ (f₀ ⟨par b hb, hparC b hb⟩).2 (by rw [← Subtype.ext hab]; exact (f₀ ⟨a, ha⟩).2)
  · exfalso
    rw [φout a ha, φin b hb] at hab
    exact hg1 _ (f₀ ⟨par a ha, hparC a ha⟩).2 (by rw [Subtype.ext hab]; exact (f₀ ⟨b, hb⟩).2)
  · rw [φout a ha, φout b hb] at hab
    have h1 := hg2 _ (f₀ ⟨par a ha, hparC a ha⟩).2 _ (f₀ ⟨par b hb, hparC b hb⟩).2
      (Subtype.ext hab)
    have h2 := hf₀ (Subtype.ext h1)
    have h3 : par a ha = par b hb := congrArg Subtype.val h2
    exact hdist a ha b hb (par b hb) (hparC b hb) (h3 ▸ hparN a ha) (hparN b hb)

alias embeds_of_pendant_extension := embeds_of_induced_core_pendant_extension

/-- **Leaves with distinct parents.** An oriented tree `D` on `n ≥ 3` vertices in which a set `L₀`
of leaves have pairwise distinct neighbours, and whose remaining part (induced on the complement
of `L₀`) embeds in every tournament on `n - 2` vertices, embeds in every tournament on
`2 * n - 2` vertices. -/
theorem embeds_of_distinct_leaf_parents_core_bound
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (hD : IsOrientedTree D)
    (G : Digraph V) (hG : G.IsTournament)
    {n : ℕ} (hn : 3 ≤ n) (hW : Fintype.card W = n) (hV : Fintype.card V = 2 * n - 2)
    (L₀ : Finset W)
    (hleaf : ∀ l ∈ L₀, (Finset.univ.filter (fun z => D.Adj l z ∨ D.Adj z l)).card = 1)
    (hdist : ∀ l₁ ∈ L₀, ∀ l₂ ∈ L₀, ∀ p,
      (D.Adj l₁ p ∨ D.Adj p l₁) → (D.Adj l₂ p ∨ D.Adj p l₂) → l₁ = l₂)
    (hcore : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Digraph U),
      Fintype.card U = n - 2 → H.IsTournament →
        Embeds (indDigraph D (Finset.univ \ L₀)) H) :
    Embeds D G := by
  obtain ⟨T, hT, hO⟩ := hD
  have hasymm : ∀ a b, D.Adj a b → ¬ D.Adj b a := fun a b h => (hO.2 a b (hO.1 a b h)).1 h
  have hTD : ∀ x y, T.Adj x y → D.Adj x y ∨ D.Adj y x := by
    intro x y hxy
    by_cases h : D.Adj x y
    · exact Or.inl h
    · exact Or.inr (not_not.1 (fun h' => h ((hO.2 x y hxy).2 h')))
  have hkey : ∀ l ∈ L₀, ∀ z₁ z₂, (D.Adj l z₁ ∨ D.Adj z₁ l) → (D.Adj l z₂ ∨ D.Adj z₂ l) →
      z₁ = z₂ := by
    intro l hl z₁ z₂ h1 h2
    exact Finset.card_le_one.1 (le_of_eq (hleaf l hl)) z₁ (by simp [h1]) z₂ (by simp [h2])
  -- two adjacent leaves would form a whole component, impossible for `n ≥ 3`
  have hLL : ∀ l₁ ∈ L₀, ∀ l₂ ∈ L₀, ¬ D.Adj l₁ l₂ := by
    intro l₁ h₁ l₂ h₂ h12
    have hcl : ∀ x ∈ ({l₁, l₂} : Set W), ∀ y, T.Adj x y → y ∈ ({l₁, l₂} : Set W) := by
      intro x hx y hxy
      rcases hx with rfl | hx
      · have := hkey x h₁ y l₂ (hTD _ _ hxy) (Or.inl h12)
        simp [this]
      · have hx : x = l₂ := hx
        subst hx
        have := hkey x h₂ y l₁ (hTD _ _ hxy) (Or.inr h12)
        simp [this]
    have wc : ∀ {u w : W} (p : T.Walk u w), u ∈ ({l₁, l₂} : Set W) → w ∈ ({l₁, l₂} : Set W) := by
      intro u w p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun hu => ih (hcl _ hu _ h)
    have hsub : (Finset.univ : Finset W) ⊆ {l₁, l₂} := by
      intro w _
      obtain ⟨p⟩ := hT.connected.preconnected l₁ w
      have := wc p (by simp)
      simpa using this
    have := Finset.card_le_card hsub
    have h2 : ({l₁, l₂} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  have hmemL : ∀ x, x ∉ (Finset.univ \ L₀ : Finset W) → x ∈ L₀ := fun x hx => by simpa using hx
  refine embeds_of_induced_core_pendant_extension D G hG hn hV (Finset.univ \ L₀) hasymm
    (fun x hx y hy => hLL x (hmemL x hx) y (hmemL y hy)) ?_ ?_ ?_ hcore
  · intro l hl
    have hlL := hmemL l hl
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hleaf l hlL)
    have hzmem : z ∈ Finset.univ.filter (fun z => D.Adj l z ∨ D.Adj z l) := by rw [hz]; simp
    have hnb : D.Adj l z ∨ D.Adj z l := (Finset.mem_filter.1 hzmem).2
    refine ⟨z, ?_, hnb⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hzL
    rcases hnb with h | h
    · exact hLL l hlL z hzL h
    · exact hLL z hzL l hlL h
  · intro l hl p₁ _ p₂ _ h1 h2
    exact hkey l (hmemL l hl) p₁ p₂ h1 h2
  · intro l₁ h₁ l₂ h₂ p _ h1 h2
    exact hdist l₁ (hmemL l₁ h₁) l₂ (hmemL l₂ h₂) p h1 h2

end Pendant

end SumnerMatchingParity
