import HallLinearIngredients

/-!
# Connecting fixed path endpoints while avoiding vertices

Orientations and forbidden vertices are arbitrary. Greedy choices reduce the embedding to
three arcs, where the maximum outdegree guarantees an arc between the remaining choices.
-/

namespace SumnerHallConnector

open Finset Digraph

/-- The forward or backward arc at a position along an oriented path. -/
def SignedArc {V : Type*} (G : Digraph V) (s : Bool) (x y : V) : Prop :=
  if s then G.Adj x y else G.Adj y x

instance {V : Type*} (G : Digraph V) [DecidableRel G.Adj] (s : Bool) (x y : V) :
    Decidable (SignedArc G s x y) := by
  unfold SignedArc
  split <;> infer_instance

/-- Neighbors in the prescribed direction. -/
def signedNeighbors {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (s : Bool) (x : V) : Finset V := Finset.univ.filter (SignedArc G s x)

private lemma mem_signedNeighbors {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {s : Bool} {x y : V} : y ∈ signedNeighbors G s x ↔ SignedArc G s x y := by
  simp [signedNeighbors]

private lemma signedArc_flip {V : Type*} (G : Digraph V) (s : Bool) (x y : V) :
    SignedArc G (!s) x y ↔ SignedArc G s y x := by
  cases s <;> simp [SignedArc]

private lemma not_mem_own_signedNeighbors {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) (s : Bool) (x : V) :
    x ∉ signedNeighbors G s x := by
  rw [mem_signedNeighbors]
  cases s <;> simpa [SignedArc] using hG.1 x

/-- An oriented path with specified endpoints and a list of internal vertices. -/
inductive Follows {V : Type*} (G : Digraph V) : V → List Bool → List V → V → Prop
  | single {x y s} : SignedArc G s x y → Follows G x [s] [] y
  | cons {x u y s ss us} : SignedArc G s x u → Follows G u ss us y →
      Follows G x (s :: ss) (u :: us) y

private theorem exists_three_arc_path_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    {δ M : ℕ} (hdegree : ∀ s v, δ ≤ (signedNeighbors G s v).card)
    (hcap : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ M)
    (F : Finset V) (x y : V) (hxy : x ≠ y) (s₁ s₂ s₃ : Bool)
    (hδ : F.card + 3 ≤ δ) (hgap : 2 * M + 2 < 3 * (δ - (F.card + 1))) :
    ∃ us : List V, (x :: y :: us).Nodup ∧ (∀ u ∈ us, u ∉ F) ∧ Follows G x [s₁,s₂,s₃] us y := by
  let A := signedNeighbors G s₁ x \ insert y F
  let B := signedNeighbors G (!s₃) y \ insert x F
  let t := δ - (F.card + 1)
  have hint : 2 ≤ t := by dsimp [t]; omega
  have hA : t ≤ A.card := by
    have hcard := Finset.le_card_sdiff (insert y F) (signedNeighbors G s₁ x)
    have hins := Finset.card_insert_le y F
    have := hdegree s₁ x
    change _ ≤ A.card at hcard
    dsimp [t]
    omega
  have hB : t ≤ B.card := by
    have hcard := Finset.le_card_sdiff (insert x F) (signedNeighbors G (!s₃) y)
    have hins := Finset.card_insert_le x F
    have := hdegree (!s₃) y
    change _ ≤ B.card at hcard
    dsimp [t]
    omega
  have harc : ∃ u ∈ A, ∃ v ∈ B, SignedArc G s₂ u v := by
    have hgap' : 2 * M + 2 < 3 * t := hgap
    have step (A' B' : Finset V) (ha : t ≤ A'.card) (hb : t ≤ B'.card) :
        ∃ u ∈ A', ∃ v ∈ B', G.Adj u v :=
      @exists_arc_between_of_score_cap V ‹Fintype V› ‹DecidableEq V› G ‹DecidableRel G.Adj›
        hG A' B' t M hint ha hb hgap' hcap
    cases s₂ with
    | false =>
      obtain ⟨v, hv, u, hu, huv⟩ := step B A hB hA
      exact ⟨u, hu, v, hv, huv⟩
    | true =>
      obtain ⟨u, hu, v, hv, huv⟩ := step A B hA hB
      exact ⟨u, hu, v, hv, huv⟩
  obtain ⟨u, hu, v, hv, huv⟩ := harc
  obtain ⟨huN, huF⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvN, hvF⟩ := Finset.mem_sdiff.mp hv
  have hxu : x ≠ u := fun e => not_mem_own_signedNeighbors G hG s₁ x (e.symm ▸ huN)
  have hyv : y ≠ v := fun e => not_mem_own_signedNeighbors G hG (!s₃) y (e.symm ▸ hvN)
  have hyu : y ≠ u := fun e => huF (e ▸ Finset.mem_insert_self y F)
  have hxv : x ≠ v := fun e => hvF (e ▸ Finset.mem_insert_self x F)
  have hne : u ≠ v := by
    rintro rfl
    cases s₂ <;> exact hG.1 u huv
  refine ⟨[u,v], ?_, ?_, ?_⟩
  · simp [hxy, hxu, hxv, hyu, hyv, hne]
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact fun h => huF (Finset.mem_insert_of_mem h)
    · exact fun h => hvF (Finset.mem_insert_of_mem h)
  · exact .cons ((mem_signedNeighbors G).mp huN)
      (.cons huv (.single ((signedArc_flip G s₃ y v).mp ((mem_signedNeighbors G).mp hvN))))

/-- Any oriented path of length at least three can join these endpoints under the score bounds. -/
theorem exists_path_avoiding {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    {δ M : ℕ} (hdegree : ∀ s v, δ ≤ (signedNeighbors G s v).card)
    (hcap : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ M)
    (ss : List Bool) (hss : 3 ≤ ss.length) (F : Finset V) (x y : V) (hxy : x ≠ y)
    (hδ : F.card + ss.length ≤ δ)
    (hgap : 2 * M + 2 < 3 * (δ - (F.card + ss.length - 2))) :
    ∃ us : List V, (x :: y :: us).Nodup ∧ (∀ u ∈ us, u ∉ F) ∧ Follows G x ss us y := by
  induction ss generalizing F x with
  | nil => simp at hss
  | cons s ss ih =>
    by_cases htail : 3 ≤ ss.length
    · let A := signedNeighbors G s x \ insert y F
      have hpos : 0 < A.card := by
        have hcard := Finset.le_card_sdiff (insert y F) (signedNeighbors G s x)
        have hins := Finset.card_insert_le y F
        have := hdegree s x
        change _ ≤ A.card at hcard
        simp only [List.length_cons] at hδ
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      obtain ⟨hzN, hzF⟩ := Finset.mem_sdiff.mp hz
      have hzy : z ≠ y := fun e => hzF (e.symm ▸ Finset.mem_insert_self y F)
      have hxz : x ≠ z := fun e => not_mem_own_signedNeighbors G hG s x (e.symm ▸ hzN)
      have hins := Finset.card_insert_le x F
      have hδ' : (insert x F).card + ss.length ≤ δ := by
        simp only [List.length_cons] at hδ
        omega
      have hgap' : 2 * M + 2 < 3 * (δ - ((insert x F).card + ss.length - 2)) := by
        simp only [List.length_cons] at hgap
        omega
      obtain ⟨us, hnd, havoid, hfollow⟩ := ih htail (insert x F) z hzy hδ' hgap'
      refine ⟨z :: us, ?_, ?_, .cons ((mem_signedNeighbors G).mp hzN) hfollow⟩
      · apply List.nodup_cons.mpr
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hxy, hxz, fun hm => havoid x hm (Finset.mem_insert_self x F)⟩
        · exact (List.Perm.swap _ _ _).nodup hnd
      · intro u hu hmem
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hzF (Finset.mem_insert_of_mem hmem)
        · exact havoid u hu (Finset.mem_insert_of_mem hmem)
    · have htwo : ss.length = 2 := by simp only [List.length_cons] at hss; omega
      obtain ⟨s₂, s₃, rfl⟩ : ∃ t u, ss = [t,u] := by
        rcases ss with _ | ⟨t, ss⟩
        · simp at htwo
        rcases ss with _ | ⟨u, ss⟩
        · simp at htwo
        have hs0 : ss.length = 0 := by simp only [List.length_cons] at htwo; omega
        have := List.length_eq_zero_iff.mp hs0
        subst ss
        exact ⟨t, u, rfl⟩
      apply exists_three_arc_path_avoiding G hG hdegree hcap F x y hxy s s₂ s₃
      · simpa using hδ
      · simp only [List.length_cons, List.length_nil] at hgap
        omega

end SumnerHallConnector
