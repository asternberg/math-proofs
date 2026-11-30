import OMAStatements.S_mo_511095
import Mathlib

/-!
The language has just successor on the integers. Take the substructure of integer sequences
that are eventually nonnegative. It projects onto every finite set of coordinates.
The constant one sequence has a predecessor in this substructure, whereas the constant zero
sequence does not. In every finite direct power, translation by one is an automorphism
taking the constant zero tuple to the constant one tuple. The formula-invariance step
uses Mathlib's `StrongHomClass.realize_formula`, also used in the proof of MO 211562.
-/
namespace SubdirectCounterexample

open FirstOrder FirstOrder.Language OMA.S_mo_511095

private inductive Unary : ℕ → Type
  | succ : Unary 1

private abbrev L : FirstOrder.Language := ⟨Unary, fun _ => Empty⟩

private instance : L.Structure ℤ where
  funMap := fun {n} f => match n, f with
    | _, Unary.succ => fun x => x 0 + 1
  RelMap := fun r => nomatch r

private def Y : L.Substructure (ℕ → ℤ) where
  carrier := {v | ∃ N : ℕ, ∀ i ≥ N, 0 ≤ v i}
  fun_mem := by
    intro n f
    cases f
    intro x hx
    obtain ⟨N, hN⟩ := hx 0
    exact ⟨N, fun i hi => by
      change 0 ≤ (x 0) i + 1
      have := hN i hi
      omega⟩

private theorem ontoFinite (F : Finset ℕ) (g : ℕ → ℤ) :
    ∃ y ∈ Y, ∀ i ∈ F, y i = g i := by
  classical
  refine ⟨fun i => if i ∈ F then g i else 0, ?_, fun i hi => if_pos hi⟩
  refine ⟨F.sup id + 1, fun i hi => ?_⟩
  have hn : i ∉ F := fun h => by
    have hle : i ≤ F.sup id := Finset.le_sup (f := id) h
    omega
  simp [hn]

private def seqZero : Y := ⟨fun _ => 0, 0, fun _ _ => le_rfl⟩
private def seqOne : Y := ⟨fun _ => 1, 0, fun _ _ => (show (0 : ℤ) ≤ 1 by decide)⟩

private def predFormula : L.Formula Unit :=
  ((Functions.apply₁ (L := L) Unary.succ (.var (.inr 0))).bdEqual (.var (.inl ()))).ex

private theorem pred_iff (y : Y) :
    predFormula.Realize (fun _ => y) ↔ ∃ z : Y, (∀ i, (z : ℕ → ℤ) i + 1 = (y : ℕ → ℤ) i) := by
  change (predFormula.Realize (fun _ => y)) ↔ _
  simp only [predFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun i => congrArg (fun v : Y => (v : ℕ → ℤ) i) hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext (funext hz)⟩

private def translate (n : ℕ) : (Fin n → ℤ) ≃[L] (Fin n → ℤ) where
  toFun v := fun i => v i + 1
  invFun v := fun i => v i - 1
  left_inv := by intro v; ext i; simp
  right_inv := by intro v; ext i; simp
  map_fun' := by intro m f; cases f; intro x; rfl
  map_rel' := by intro m r; cases r

theorem disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro h
  obtain ⟨ψ, n, hψ⟩ := h L ℤ ℕ Y ontoFinite predFormula
  obtain ⟨i₀, hi₀⟩ := hψ seqZero
  obtain ⟨i₁, hi₁⟩ := hψ seqOne
  have h₁ : predFormula.Realize (fun _ => seqOne) :=
    (pred_iff _).2 ⟨seqZero, fun _ => rfl⟩
  have h₀ : ¬ predFormula.Realize (fun _ => seqZero) := by
    intro hz
    obtain ⟨z, he⟩ := (pred_iff _).1 hz
    obtain ⟨N, hN⟩ := z.property
    have hnonneg := hN N le_rfl
    have hx := he N
    change (z : ℕ → ℤ) N + 1 = 0 at hx
    omega
  have hinv := StrongHomClass.realize_formula (translate n) ψ
    (v := fun _ => (fun _ : Fin n => (0 : ℤ)))
  exact h₀ (hi₀.2 (hinv.mp (hi₁.1 h₁)))

end SubdirectCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := SubdirectCounterexample.disproof
