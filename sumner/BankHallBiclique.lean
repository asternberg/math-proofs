import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! An obstruction to matching signed pendant leaves forces a homogeneous pair of host sets. -/

namespace SumnerBankHall

open Finset Digraph

def directed (G : Digraph V) (outward : Bool) (x y : V) : Prop :=
  if outward then G.Adj x y else G.Adj y x

instance {G : Digraph V} [DecidableRel G.Adj] (o : Bool) :
    DecidableRel (directed G o) := fun x y => by
  unfold directed
  split <;> infer_instance

theorem matching_or_supported_biclique {V L : Type*} [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (F : Finset V) (p : L → V) (sg : L → Bool) (r J : ℕ)
    (hp : ∀ l, p l ∉ F)
    (hhit : ∀ l, r ≤ (F.filter (directed G (sg l) (p l))).card)
    (hJ : ∀ (s : Bool) (v : V), (univ.filter (fun l => sg l = s ∧ p l = v)).card ≤ J) :
    (∃ f : L → V, Function.Injective f ∧ ∀ l, f l ∈ F ∧ directed G (sg l) (p l) (f l)) ∨
    ∃ (A B : Finset V) (o : Bool), A ⊆ univ.image p ∧ Disjoint A B ∧
      r < 2*(J*A.card) ∧ F.card + 1 ≤ B.card + Fintype.card L ∧
      ∀ x ∈ A, ∀ y ∈ B, directed G o x y := by
  classical
  let choices (l : L) := F.filter (directed G (sg l) (p l))
  by_cases hall : ∀ S : Finset L, S.card ≤ (S.biUnion choices).card
  · obtain ⟨f, hf, hit⟩ := (all_card_le_biUnion_card_iff_exists_injective choices).mp hall
    exact Or.inl ⟨f, hf, fun l => mem_filter.mp (hit l)⟩
  right
  push Not at hall
  obtain ⟨S, hbad⟩ := hall
  obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < S.card)
  have hrs := (hhit l).trans_lt ((card_le_card (subset_biUnion_of_mem choices hl)).trans_lt hbad)
  let signed (s : Bool) := S.filter (fun x => sg x = s)
  have cnt : ∀ s, (signed s).card ≤ J*((signed s).image p).card := by
    intro s
    apply card_le_mul_card_image
    intro v _
    apply le_trans _ (hJ s v)
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
  have spl : (signed true).card + (signed false).card = S.card := by
    have eq : S.filter (fun x => ¬ sg x = true) = signed false := by
      ext x
      simp [signed]
    simpa only [signed, ← eq] using card_filter_add_card_filter_not (s := S) (fun x => sg x = true)
  obtain ⟨s, hs⟩ : ∃ s, r < 2*(J*((signed s).image p).card) := by
    by_contra! h
    have := h true
    have := h false
    have := cnt true
    have := cnt false
    omega
  let B := F \ S.biUnion choices
  have hu : S.biUnion choices ⊆ F := by
    intro v hv
    obtain ⟨l, _, hz⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hz).1
  have hb : F.card + 1 ≤ B.card + Fintype.card L := by
    have eq : B.card = F.card - (S.biUnion choices).card := card_sdiff_of_subset hu
    have := card_le_card hu
    have := card_le_univ S
    omega
  refine ⟨(signed s).image p, B, !s, image_subset_image (subset_univ _), ?_, hs, hb, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx
    exact hp l (mem_sdiff.mp hy).1
  · intro x hx y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    obtain ⟨hin, hsign⟩ := mem_filter.mp hl
    have hyF := (mem_sdiff.mp hy).1
    have ne : p l ≠ y := fun eq => hp l (eq ▸ hyF)
    have nothit : ¬ directed G s (p l) y := by
      intro hit
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨l, hin, mem_filter.mpr ⟨hyF, hsign ▸ hit⟩⟩)
    cases s
    · exact (hG.2 _ _ ne).mpr nothit
    · exact (hG.2 _ _ ne.symm).mpr nothit

theorem matching_or_biclique {V L : Type*} [DecidableEq V] [Fintype L] [DecidableEq L]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (F : Finset V) (p : L → V) (sg : L → Bool) (r J : ℕ)
    (hp : ∀ l, p l ∉ F)
    (hhit : ∀ l, r ≤ (F.filter (directed G (sg l) (p l))).card)
    (hJ : ∀ (s : Bool) (v : V), (univ.filter (fun l => sg l = s ∧ p l = v)).card ≤ J) :
    (∃ f : L → V, Function.Injective f ∧ ∀ l, f l ∈ F ∧ directed G (sg l) (p l) (f l)) ∨
    ∃ (A B : Finset V) (o : Bool), Disjoint A B ∧
      r < 2*(J*A.card) ∧ F.card + 1 ≤ B.card + Fintype.card L ∧
      ∀ x ∈ A, ∀ y ∈ B, directed G o x y := by
  obtain h | ⟨A,B,o,_,hd,hr,hb,har⟩ := matching_or_supported_biclique G hG F p sg r J hp hhit hJ
  · exact Or.inl h
  · exact Or.inr ⟨A,B,o,hd,hr,hb,har⟩

end SumnerBankHall
