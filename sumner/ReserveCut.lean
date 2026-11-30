import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

/-!
# A necessary directed cut bound for a Sumner counterexample

If a set S sends few arcs to its complement, include in the reserve every
outside vertex with too few outneighbors in S. The resulting reserve absorbs
j outward leaves even when several have the same parent.
-/
namespace SumnerReserveCut
open Finset Digraph SumnerUniversalTournamentConjecture

/-- Include all deficient outside vertices before padding the reserve. -/
theorem reserve_of_few_deficient {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) {j : ℕ}
    (hcap : S.card ≤ 2*j) (hV : 2*j ≤ Fintype.card V)
    (hbad : ((univ \ S).filter (fun v => (S.filter (G.Adj v)).card < j)).card ≤ 2*j-S.card) :
    ∃ Z : Finset V, Z.card = 2*j ∧ ∀ v ∉ Z, j ≤ (Z.filter (G.Adj v)).card := by
  classical
  let B := (univ \ S).filter (fun v => (S.filter (G.Adj v)).card < j)
  change B.card ≤ _ at hbad
  have total : (S ∪ B).card ≤ 2*j := by
    have := card_union_le S B
    omega
  obtain ⟨Z, hZ, _, hz⟩ := exists_subsuperset_card_eq (subset_univ (S ∪ B)) total (by simpa using hV)
  refine ⟨Z,hz,?_⟩
  intro v hv
  have hs : v ∉ S := fun h => hv (hZ (mem_union_left _ h))
  have hb : v ∉ B := fun h => hv (hZ (mem_union_right _ h))
  have good : j ≤ (S.filter (G.Adj v)).card := by
    by_contra! h
    exact hb (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hs⟩,h⟩)
  exact good.trans (card_le_card (filter_subset_filter _ (subset_union_left.trans hZ)))

/-- A sparse directed cut yields a reserve of exactly twice the leaf demand. -/
theorem reserve_of_sparse_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (S : Finset V) {j : ℕ} (hj : j ≤ S.card) (hcap : S.card ≤ 2*j)
    (hV : 2*j ≤ Fintype.card V)
    (hedges : (∑ v ∈ univ \ S, (S.filter (fun z => G.Adj z v)).card) <
      (2*j - S.card + 1) * (S.card - j + 1)) :
    ∃ Z : Finset V, Z.card = 2*j ∧ ∀ v ∉ Z, j ≤ (Z.filter (G.Adj v)).card := by
  classical
  let B := (univ \ S).filter (fun v => (S.filter (G.Adj v)).card < j)
  have small (v : V) (hv : v ∈ B) :
      S.card - j + 1 ≤ (S.filter (fun z => G.Adj z v)).card := by
    obtain ⟨hout,hbad⟩ := mem_filter.mp hv
    have outside := (mem_sdiff.mp hout).2
    have eq : S.filter (fun z => ¬ G.Adj v z) = S.filter (fun z => G.Adj z v) := by
      ext z
      simp only [mem_filter]
      constructor
      · rintro ⟨hz, hadj⟩
        exact ⟨hz, (hG.2 z v (fun h => outside (h ▸ hz))).mpr hadj⟩
      · rintro ⟨hz, hadj⟩
        exact ⟨hz, (hG.2 z v (fun h => outside (h ▸ hz))).mp hadj⟩
    have total := S.card_filter_add_card_filter_not (G.Adj v)
    rw [eq] at total
    omega
  have edges :
      B.card * (S.card - j + 1) ≤ ∑ v ∈ univ \ S, (S.filter (fun z => G.Adj z v)).card := by
    calc
      _ = ∑ _v ∈ B, (S.card - j + 1) := by simp
      _ ≤ ∑ v ∈ B, (S.filter (fun z => G.Adj z v)).card := sum_le_sum small
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have bound : B.card ≤ 2*j-S.card := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_right (S.card-j+1)
      (show 2*j-S.card+1 ≤ B.card by omega)).trans edges)) hedges
  exact reserve_of_few_deficient G S hcap hV bound

/-- Every failure of the smaller-order induction step has this expansion bound
for every set S and every available collection of j terminal out-leaves. -/
theorem cut_lower_bound {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2*m-2 → G.IsTournament → Embeds D G)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (fail : ¬ Embeds D G)
    (L : Finset W) (hL : 0 < L.card) (hn : L.card+2 ≤ n)
    (hIn : ∀ l ∈ L, #{z | D.Adj z l} = 1) (hOut : ∀ l ∈ L, ∀ z, ¬ D.Adj l z)
    (S : Finset V) (hS : L.card ≤ S.card) (hS' : S.card ≤ 2*L.card) :
    (2*L.card - S.card + 1) * (S.card - L.card + 1) ≤
      ∑ v ∈ univ \ S, (S.filter (fun z => G.Adj z v)).card := by
  by_contra! h
  obtain ⟨Z,hZ,ha⟩ := reserve_of_sparse_cut G hG S hS hS' (by omega) h
  exact fail (OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.embeds_of_absorbing_leaves
    ih D hW hD G hV hG L.card hL hn L rfl hIn hOut Z hZ ha)

/-- In a failed embedding, many vertices outside each small set must have fewer than
j outneighbors in it. For a set of size j, each of them receives an arc from the set. -/
theorem robust_cut_neighbors {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2*m-2 → G.IsTournament → Embeds D G)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hV : Fintype.card V = 2*n-2) (hG : G.IsTournament) (fail : ¬ Embeds D G)
    (L : Finset W) (hL : 0 < L.card) (hn : L.card+2 ≤ n)
    (hIn : ∀ l ∈ L, #{z | D.Adj z l} = 1) (hOut : ∀ l ∈ L, ∀ z, ¬ D.Adj l z)
    (S : Finset V) (hS' : S.card ≤ 2*L.card) :
    2*L.card-S.card < ((univ \ S).filter (fun v => (S.filter (G.Adj v)).card < L.card)).card := by
  by_contra! h
  obtain ⟨Z,hZ,ha⟩ := reserve_of_few_deficient G S hS' (by omega) h
  exact fail (OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.embeds_of_absorbing_leaves
    ih D hW hD G hV hG L.card hL hn L rfl hIn hOut Z hZ ha)

end SumnerReserveCut
