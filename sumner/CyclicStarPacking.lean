import HallDeficitBandComplete

/-! # Packing forests of stars into a tournament

A group of r positive leaves uses 2r private host vertices. Averaging supplies
a center with r suitable neighbors. A center with no leaves uses one vertex.
-/

namespace SumnerCyclic

open Digraph Finset

private theorem local_star {L U V : Type} [Fintype L] [Nonempty L]
    (G : Digraph V) (hG : G.IsTournament) (e : L × Bool ↪ U) (j : U ↪ V)
    (outward : Bool) :
    ∃ x : U, ∃ f : L ↪ U, (∀ l, x ≠ f l) ∧
      ∀ l, if outward then G.Adj (j x) (j (f l)) else G.Adj (j (f l)) (j x) := by
  classical
  let E := e.trans j
  let H : Digraph (L × Bool) := ⟨fun u v =>
    if outward then G.Adj (E u) (E v) else G.Adj (E v) (E u)⟩
  have hH : H.IsTournament := by
    cases outward <;> exact ⟨fun u => hG.1 _, fun u v h => by
      first | exact hG.2 _ _ (E.injective.ne h).symm | exact hG.2 _ _ (E.injective.ne h)⟩
  have hn := Fintype.card_pos (α := L)
  obtain ⟨x, hx⟩ := SumnerHallMaster.exists_outDeg_ge_n_sub_one
    (n := Fintype.card L + 1) (by omega) H (by simp; omega) hH
  let N := univ.filter (H.Adj x)
  obtain ⟨f⟩ : Nonempty (L ↪ ↥N) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; simpa [N] using hx)
  let f' : L ↪ L × Bool := f.trans (Function.Embedding.subtype _)
  have ha (l : L) : H.Adj x (f' l) := (mem_filter.mp (f l).property).2
  refine ⟨e x, f'.trans e, fun l h => hH.1 x (by simpa [e.injective h] using ha l), ?_⟩
  exact ha

/-- Simultaneously embed stars of the given sign with leaves attached by p. -/
theorem pack_stars {C L V : Type} [Fintype C] [Fintype L] [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsTournament) (p : L → C) (outward : Bool)
    (hc : Fintype.card C ≤ Fintype.card V)
    (ht : Fintype.card C + 2 * Fintype.card L ≤ Fintype.card V + 1) :
    ∃ f : C ⊕ L → V, Function.Injective f ∧ ∀ l,
      if outward then G.Adj (f (.inl (p l))) (f (.inr l))
      else G.Adj (f (.inr l)) (f (.inl (p l))) := by
  classical
  let Unused := {c : C // ¬ ∃ l, p l = c}
  let Slot := Unused ⊕ (L × Bool)
  let own : Slot → C := Sum.elim Subtype.val (fun z => p z.1)
  obtain ⟨e⟩ : Nonempty (Slot ↪ V) := by
    apply Function.Embedding.nonempty_of_card_le
    have hb : Fintype.card Unused ≤ Fintype.card C := Fintype.card_subtype_le _
    rcases isEmpty_or_nonempty L with h | hl
    · simp [Slot]; omega
    · obtain ⟨l⟩ := hl
      have hs : Fintype.card Unused < Fintype.card C :=
        Fintype.card_subtype_lt (x := p l) (by exact fun h => h ⟨l, rfl⟩)
      simp [Slot]; omega
  let Fib (c : C) := {l : L // p l = c}
  let Pool (c : C) := {s : Slot // own s = c}
  let j (c : C) : Pool c ↪ V := (Function.Embedding.subtype _).trans e
  have block (c : C) : ∃ x : Pool c, ∃ f : Fib c ↪ Pool c,
      (∀ l, x ≠ f l) ∧ ∀ l, if outward then G.Adj (j c x) (j c (f l))
        else G.Adj (j c (f l)) (j c x) := by
    rcases isEmpty_or_nonempty (Fib c) with he | hn
    · have h : ¬ ∃ l, p l = c := fun ⟨l, hl⟩ => he.false ⟨l, hl⟩
      exact ⟨⟨.inl ⟨c, h⟩, rfl⟩, Function.Embedding.ofIsEmpty, isEmptyElim, isEmptyElim⟩
    · let emb : Fib c × Bool ↪ Pool c :=
        ⟨fun z => ⟨.inr (z.1.val, z.2), z.1.property⟩, by
          rintro ⟨⟨l, hl⟩, a⟩ ⟨⟨m, hm⟩, b⟩ h
          have hpair : (l, a) = (m, b) := Sum.inr.inj (congrArg Subtype.val h)
          cases hpair; rfl⟩
      exact local_star G hG emb (j c) outward
  choose x f hne harc using block
  let map : C ⊕ L → Slot := Sum.elim (fun c => (x c).val) (fun l => (f (p l) ⟨l, rfl⟩).val)
  refine ⟨e ∘ map, e.injective.comp ?_, ?harc⟩
  case harc =>
    intro l
    exact harc (p l) ⟨l, rfl⟩
  intro a b hab
  have owners := congrArg own hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have h : a = b := (x a).property.symm.trans (owners.trans (x b).property)
      exact congrArg Sum.inl h
    | inr l =>
      have h : a = p l := (x a).property.symm.trans (owners.trans (f (p l) ⟨l, rfl⟩).property)
      subst a
      exact False.elim (hne _ _ (Subtype.ext hab))
  | inr l =>
    cases b with
    | inl b =>
      have h : b = p l := (x b).property.symm.trans (owners.symm.trans (f (p l) ⟨l, rfl⟩).property)
      subst b
      exact False.elim (hne _ _ (Subtype.ext hab.symm))
    | inr m =>
      have h : p l = p m := (f (p l) ⟨l, rfl⟩).property.symm.trans (owners.trans (f (p m) ⟨m, rfl⟩).property)
      have transport (a b : L) (c d : C) (ha : p a = c) (hb : p b = d) (hh : c = d)
          (eq : (f c ⟨a, ha⟩).val = (f d ⟨b, hb⟩).val) : a = b := by
        cases hh
        exact congrArg Subtype.val ((f c).injective (Subtype.ext eq))
      exact congrArg Sum.inr (transport l m _ _ rfl rfl h hab)

end SumnerCyclic
