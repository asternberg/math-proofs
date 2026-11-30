import OMAStatements.S_mo_370588

/-!
Use the signed-root computation for the six lifts. Two copies of the tensor
at (0,0,2) have opposite coefficients. The remaining four terms are exactly
the four saturated chains.
-/
namespace BruhatWitness
open OMA.S_mo_370588

private lemma braid_value (s : Bool) (t : Term) :
    braided s (value t) = value (if s then braid₂ t else braid₁ t) := by
  rcases t with ⟨c, a, b, d⟩
  cases s <;> simp [value, braided, braid₁, braid₂, smul_smul, Int.cast_mul]

private lemma word_value (w : List Bool) (t : Term) :
    braidWord w (value t) = value (word w t) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change braided s (braidWord w (value t)) = _
    rw [ih, braid_value]
    rfl

end BruhatWitness

open OMA.S_mo_370588 BruhatWitness in
theorem OMA.solution : type_of% @OMA.S_mo_370588.main := by
  constructor
  · exact ⟨witness, by decide, by decide⟩
  constructor
  · have start : tensorBasis witness = value (1,witness) := by simp [value]
    have trace : lifts.map (fun w => word w (1,witness)) =
        [(1,(0,2,1)),(1,(1,0,1)),(-1,(0,0,2)),(1,(0,0,2)),
         (1,(1,2,0)),(1,(0,1,0))] := by decide
    calc
      _ = (lifts.map (fun w => value (word w (1,witness)))).sum := by
        simp only [start, word_value]
      _ = ((lifts.map (fun w => word w (1,witness))).map value).sum := by
        simp [List.map_map, Function.comp_def]
      _ = _ := by
        rw [trace]
        simp [chains, value]
        module
  · exact of_decide_eq_true rfl
