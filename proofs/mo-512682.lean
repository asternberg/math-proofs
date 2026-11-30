import OMAStatements.S_mo_512682

/-!
Write v = (0, −1, 0, 0, −1). Every transform of v agrees with v modulo two.
Consequently half the difference defines an integer cocycle. Its value on the
first reflection has last coordinate one, whereas every integral coboundary
has even last coordinate on that reflection.
-/
namespace UnitLatticeCounterexample
open OMA.S_mo_512682

private def v : Fin 5 → ℤ := ![0, -1, 0, 0, -1]

private def crossed (g : DihedralGroup 3) (i : Fin 5) : ℤ :=
  ((ρ g).mulVec v i - v i) / 2

private lemma cocycle (g h : DihedralGroup 3) :
    crossed (g*h) = crossed g + (ρ g).mulVec (crossed h) := by
  cases g with
  | r i | sr i =>
    cases h with
    | r j | sr j =>
      fin_cases i <;> fin_cases j <;> funext k <;> fin_cases k <;> decide

end UnitLatticeCounterexample

open OMA.S_mo_512682 UnitLatticeCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512682.main) := by
  intro h
  obtain ⟨m, hm⟩ := h crossed cocycle
  have eqn := congrFun (hm (.sr 0)) (4 : Fin 5)
  have hv : crossed (.sr 0) 4 = 1 := by decide
  rw [hv] at eqn
  have row : ρ (.sr (0 : ZMod 3)) = S := by simp [ρ]
  simp [row, Matrix.mulVec, dotProduct, Fin.sum_univ_five, S] at eqn
  omega
