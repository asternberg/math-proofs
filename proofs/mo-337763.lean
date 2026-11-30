import OMAStatements.S_mo_337763
import Mathlib

/-!
In the dihedral group of order six a reflection reverses the rotation.
Conjugating the inner automorphism of a rotation by that of a reflection
therefore changes its value at the same reflection.
-/
private abbrev D := DihedralGroup 3

theorem OMA.solution : type_of% @OMA.S_mo_337763.main := by
  refine ⟨D, inferInstance, ?_⟩
  let s : D := .sr 0
  let r : D := .r 1
  intro eqn
  have applied := congrArg (fun f : D →* MulAut (MulAut D) => ((f s) (MulAut.conj r)) s) eqn
  have diff : (MulAut.conj (MulAut.conj s) (MulAut.conj r)) s ≠ MulAut.conj r s := by
    decide +revert
  exact diff applied
