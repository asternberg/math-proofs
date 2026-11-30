import SumnerThroughEleven
import CyclicLeafDensity
import AlmostDominantCut
import HallLinearBand
import HallWeightedCutoff
import UnconditionalBankBiclique
import ReserveCut
import SignedRowColoring
import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1

/-!
# A sufficient remaining case for Sumner's conjecture

This assembles the original induction reductions of iskamag and Stefano299,
the checked cases through order eleven, the weighted and linear Hall bands,
the cyclic and matching-cut constructions, and the leaf-bank obstructions.
The final theorem is an implication to the exact Formal Conjectures statement.
-/

namespace SumnerFrontier

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture
open SumnerBankHall (directed)

abbrev outDegree {U : Type} [Fintype U] (D : Digraph U) [DecidableRel D.Adj] (w : U) : ℕ :=
  #{z | D.Adj w z}

abbrev inDegree {U : Type} [Fintype U] (D : Digraph U) [DecidableRel D.Adj] (w : U) : ℕ :=
  #{z | D.Adj z w}

abbrev leaves {U : Type} [Fintype U] (D : Digraph U) [DecidableRel D.Adj] : Finset U :=
  univ.filter (fun w => #{z | D.Adj w z ∨ D.Adj z w} = 1)

/-- The host remains strongly connected after deleting at most one vertex, stated through
its equivalent incoming-cut condition. -/
def TwoStrong {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) : Prop :=
  ∀ S : Finset V, S.card ≤ 1 → ∀ A : Finset V, Disjoint S A → A.Nonempty →
    S ∪ A ≠ univ → ∃ a ∈ A, ∃ b, b ∉ S ∧ b ∉ A ∧ G.Adj b a

/-- A connected four-vertex heart with an outward forest and an inward forest attached. -/
def HasFourHeart {W : Type} [Fintype W] (D : Digraph W) [DecidableRel D.Adj] : Prop :=
  ∃ u : Fin 4 → W, Function.Injective u ∧
    (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧
      (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
    ∃ A : Finset W, (∀ i, u i ∉ A) ∧
      (∀ x ∈ A, inDegree D x = 1) ∧
      (∀ y, (∀ i, y ≠ u i) → y ∉ A → outDegree D y = 1) ∧
      ∀ x ∈ A, ∀ y, (∀ i, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x

/-- A split around one tree vertex. Components with the same nonzero label are
embedded together in the relevant host neighborhood. -/
def HasVertexSplit {W V : Type} [Fintype W] [Fintype V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∃ t : W, ∃ v : V, ∃ label : W → ℤ,
    (∀ w, label w = 0 ↔ w = t) ∧
    (∀ x y, D.Adj x y → (x = t → 0 < label y) ∧ (y = t → label x < 0) ∧
      (x ≠ t → y ≠ t → label x = label y)) ∧
    ∀ i : ℤ,
      (0 < i → #{w | 0 < label w ∧ label w < i} + 2 * #{w | label w = i} ≤ outDegree G v + 2 ∧
        #{w | 0 < label w ∧ label w ≤ i} ≤ outDegree G v) ∧
      (i < 0 → #{w | i < label w ∧ label w < 0} + 2 * #{w | label w = i} ≤ inDegree G v + 2 ∧
        #{w | i ≤ label w ∧ label w < 0} ≤ inDegree G v)

/-- Every arc between different blocks follows the three-cycle. -/
def HasCyclicPartition {V : Type} (G : Digraph V) : Prop :=
  ∃ g : V → Fin 3, Function.Surjective g ∧ ∀ u v, g v = g u + 1 → G.Adj u v

/-- The backward arcs of a host cut form a matching. -/
def HasMatchingCut {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∃ A : Finset V, 6 ≤ #A ∧ 6 ≤ #(Aᶜ) ∧
    (∀ a : A, #{b : ↥Aᶜ | G.Adj b.1 a.1} ≤ 1) ∧
    ∀ b : ↥Aᶜ, #{a : A | G.Adj b.1 a.1} ≤ 1

/-- Leaves adjacent to a given parent in the chosen direction. -/
abbrev signedLeafLoad {W : Type} [Fintype W] (D : Digraph W)
    [DecidableRel D.Adj] (s : Bool) (w : W) : ℕ :=
  #((leaves D).filter (directed D s w))

/-- A signed-neighborhood coloring that leaves enough free neighbors for the
maximum unpinned signed leaf load times the number of colors. -/
def HasSignedRowColoring {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (r J c : ℕ) (color : V → Bool → Fin c) (anchor : W) (heavySign : Bool),
    anchor ∉ leaves D ∧ (∀ v s, n - (leaves D).card - 1 + r ≤ (SumnerSignedRow.row G v s).card) ∧
    (∀ s w, w ≠ anchor ∨ s ≠ heavySign → signedLeafLoad D s w ≤ J) ∧
    (∀ x y s t, x ≠ y → color x s = color y t →
      n ≤ (SumnerSignedRow.row G x s ∪ SumnerSignedRow.row G y t).card) ∧
    J * c ≤ r

/-- A complete directed pair with one side of size at least half the host. The other
side is weighted by any uniform upper bound on signed leaf load. -/
def HalfHostPairs {W V : Type} [Fintype W]
    (n : ℕ) (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) : Prop :=
  320 ≤ n → ∀ J : ℕ, (∀ s w, signedLeafLoad D s w ≤ J) →
    ∃ (A B : Finset V) (s : Bool), Disjoint A B ∧ n / 32 < J * A.card ∧
      n - 1 ≤ B.card ∧ ∀ x ∈ A, ∀ y ∈ B, directed G s x y

/-- Cut expansion forced by the impossibility of reserving an absorber for terminal
leaves. Both inequalities apply in either direction. -/
def ReserveExpansion {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (s : Bool) (L : Finset W),
    0 < L.card → L.card + 2 ≤ n →
    (∀ l ∈ L, #{z | directed D s z l} = 1) →
    (∀ l ∈ L, ∀ z, ¬ directed D s l z) →
    ∀ S : Finset V, S.card ≤ 2 * L.card →
      (2 * L.card - S.card <
        ((univ \ S).filter (fun v => (S.filter (directed G s v)).card < L.card)).card) ∧
      (L.card ≤ S.card → (2 * L.card - S.card + 1) * (S.card - L.card + 1) ≤
        ∑ v ∈ univ \ S, (S.filter (fun u => directed G s u v)).card)

/-- Structural and numerical constraints still available in the induction step. -/
structure Conditions {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj] : Prop where
  notOutArborescence : ¬ ∃ r : W, ∀ w : W, w ≠ r → inDegree D w = 1
  notInArborescence : ¬ ∃ r : W, ∀ w : W, w ≠ r → outDegree D w = 1
  manyLeaves : 5 ≤ (leaves D).card
  coreSize : 5 ≤ n - (leaves D).card
  denseLeaves : n + 4 ≤ 3 * (leaves D).card
  twoStrong : TwoStrong G
  noFourHeart : ¬ HasFourHeart D
  outsideNarrowBand : ∃ v, outDegree G v + 4 < n ∨ n + 1 < outDegree G v
  outsideQuadraticBand : ∀ a : ℕ, 1 ≤ a → a ≤ (leaves D).card →
    a * (a - 1) < (leaves D).card → ∃ v, outDegree G v < n - 1 - a ∨ inDegree G v < n - 1 - a
  outsideLinearBand : ∀ a : ℕ, 1 ≤ a → 96 * a ≤ (leaves D).card →
    ∃ v, outDegree G v < n - 1 - a ∨ inDegree G v < n - 1 - a
  semidegree : ∀ v, 4 ≤ outDegree G v ∧ 4 ≤ inDegree G v
  exceptionalScores : (leaves D).card ≤ #{v | outDegree G v ≠ n - 2 ∧ outDegree G v ≠ n - 1}
  mixedDegree : ∀ w, 2 * (outDegree D w + inDegree D w) +
    min (outDegree D w) (inDegree D w) < n - 1
  mixedBranchExcess : ∀ w, 1 ≤ outDegree D w → 1 ≤ inDegree D w →
    outDegree D w + inDegree D w <
      (#(SumnerLowDegree.outBranch D w) - 2 * outDegree D w) +
      (#(SumnerLowDegree.inBranch D w) - 2 * inDegree D w)
  noVertexSplit : ¬ HasVertexSplit D G
  noCyclicPartition : ¬ HasCyclicPartition G
  noMatchingCut : ¬ HasMatchingCut G
  noSignedRowColoring : ¬ HasSignedRowColoring n D G
  reserveExpansion : ReserveExpansion n D G
  halfHostPairs : HalfHostPairs n D G

/-- The sufficient remaining case retains the strong induction hypothesis at order n. -/
def RemainingCase : Prop :=
  ∀ n : ℕ, 12 ≤ n → SumnerLowDegree.lowdeg_IH n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Conditions n D G → Embeds D G

private def signedGraph {U : Type} (D : Digraph U) (s : Bool) : Digraph U := ⟨directed D s⟩

private instance {U : Type} (D : Digraph U) [DecidableRel D.Adj] (s : Bool) :
    DecidableRel (signedGraph D s).Adj :=
  fun u v => inferInstanceAs (Decidable (directed D s u v))

private theorem reserve_expansion {n : ℕ} (ih : SumnerLowDegree.lowdeg_IH n)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D) (hV : Fintype.card V = 2 * n - 2)
    (hG : G.IsTournament) (fail : ¬ Embeds D G) : ReserveExpansion n D G := by
  intro s L hL hn hIn hOut S hS
  obtain ⟨T, hT, hO⟩ := hD
  have hD' : IsOrientedTree (signedGraph D s) := by
    refine ⟨T, hT, ?_⟩
    cases s
    · exact ⟨fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
    · exact hO
  have hG' : (signedGraph G s).IsTournament := by
    cases s
    · exact ⟨hG.1, fun u v h => hG.2 v u h.symm⟩
    · exact hG
  have fail' : ¬ Embeds (signedGraph D s) (signedGraph G s) := by
    intro he
    apply fail
    cases s
    · exact OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.embeds_rev he
    · exact he
  exact ⟨SumnerReserveCut.robust_cut_neighbors ih (signedGraph D s) (signedGraph G s)
    hW hD' hV hG' fail' L hL hn hIn hOut S hS,
    fun hsmall => SumnerReserveCut.cut_lower_bound ih (signedGraph D s) (signedGraph G s)
      hW hD' hV hG' fail' L hL hn hIn hOut S hsmall hS⟩

private lemma tree_degree {W : Type} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    {D : Digraph W} [DecidableRel D.Adj] (hO : D.IsOrientation T) (w : W) :
    T.degree w = #{z | D.Adj w z ∨ D.Adj z w} := by
  classical
  rw [← T.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp only [T.mem_neighborFinset, mem_filter, mem_univ, true_and]
  exact ⟨SumnerHallMaster.adj_or_rev_orient hO,
    fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩

private lemma signed_load_eq {W : Type} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    {D : Digraph W} [DecidableRel D.Adj] (hO : D.IsOrientation T) (s : Bool) (w : W) :
    #{l : {v : W // T.degree v = 1} | directed D s w l.1} = signedLeafLoad D s w := by
  classical
  let L := (univ.filter (fun l : {v : W // T.degree v = 1} => directed D s w l.1))
  have eq : L.image Subtype.val = (leaves D).filter (directed D s w) := by
    ext l
    constructor
    · intro hl
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (tree_degree hO z.1).symm.trans z.2⟩,
        (mem_filter.mp hz).2⟩
    · intro hl
      obtain ⟨hl, hs⟩ := mem_filter.mp hl
      refine mem_image.mpr ⟨⟨l, (tree_degree hO l).trans (mem_filter.mp hl).2⟩, ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hs⟩
  change L.card = ((leaves D).filter (directed D s w)).card
  rw [← card_image_of_injective L Subtype.val_injective, eq]

private theorem half_host_pairs {n : ℕ}
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D) (hV : Fintype.card V = 2 * n - 2)
    (hG : G.IsTournament) (fail : ¬ Embeds D G) (hc : 2 ≤ n - (leaves D).card) :
    HalfHostPairs n D G := by
  classical
  intro hn J hJ
  obtain ⟨T, hT, hO⟩ := hD
  have hk : #{w | T.degree w = 1} = (leaves D).card := by simp only [tree_degree hO, leaves]
  have load (s : Bool) (w : W) :
      #{l : {v : W // T.degree v = 1} | directed D s w l.1} ≤ J :=
    (signed_load_eq hO s w).le.trans (hJ s w)
  exact (SumnerUnconditionalBank.embeds_or_biclique T hT D hO G hG hW hV hk hc hn load).resolve_left fail

private theorem embeds_of_row_certificate {n : ℕ}
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D) (hV : Fintype.card V = 2 * n - 2)
    (hG : G.IsTournament) (hc : 2 ≤ n - (leaves D).card)
    (certificate : HasSignedRowColoring n D G) : Embeds D G := by
  classical
  obtain ⟨r, J, c, color, anchor, heavySign, ha, hsemi, hJ, hcolor, hbudget⟩ := certificate
  obtain ⟨T, hT, hO⟩ := hD
  have hLeaves : Fintype.card {w : W // T.degree w = 1} = (leaves D).card := by
    rw [Fintype.card_subtype]
    simp only [tree_degree hO, leaves]
  have hCore : Fintype.card {w : W // T.degree w ≠ 1} = n - (leaves D).card := by
    rw [Fintype.card_subtype_compl, hW, hLeaves]
  have nonleaf : T.degree anchor ≠ 1 := by
    intro h
    exact ha (mem_filter.mpr ⟨mem_univ _, (tree_degree hO anchor).symm.trans h⟩)
  exact SumnerSignedRow.embeds_of_signed_row_coloring_pinned T hT D hO G hG hW hV hCore hc
    hsemi ⟨anchor, nonleaf⟩ heavySign
    (fun s w h => (signed_load_eq hO s w).le.trans (hJ s w h)) color hcolor hbudget

open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1 (twoStrong_reduction)
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1 (embeds_heart_three)
open SumnerLowDegree
  (embeds_of_min_semidegree_le_three embeds_of_mixed_root_excess
    embeds_of_mixed_degree_bound embeds_of_degree_ge_half)

set_option maxHeartbeats 1400000 in
/-- The remaining case suffices for the unrestricted Sumner conjecture. -/
theorem reduces_to_frontier : RemainingCase → type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture := by
  intro remaining n
  induction n using Nat.strong_induction_on with
  | h n induct =>
    intro hn W _ _ D _ hW hD V _ _ G _ hV hG
    classical
    by_cases hsmall : n ≤ 11
    · exact SumnerOrderEleven.sumner_through_eleven n hn hsmall D hW hD G hV hG
    have hn12 : 12 ≤ n := by omega
    have smaller : SumnerLowDegree.lowdeg_IH n :=
      fun m hm hmn => induct m hmn hm
    refine SumnerInduction.reduce_to_unbalanced hn smaller hW hD hV hG ?_
    intro noOut noIn hk hc hout
    by_contra fail
    apply fail
    apply remaining n hn12 smaller D hW hD G hV hG
    have hc2 : 2 ≤ n - (leaves D).card := (by decide : 2 ≤ 5).trans hc
    have dense : n + 4 ≤ 3 * (leaves D).card := by
      by_contra! h
      exact fail (ProofWork.DrossHavet.embeds_dross_havet_3k_le_n_add_3 hn D hW hD G hV hG
        (show 3 * (leaves D).card ≤ n + 3 by omega))
    have hStrong : TwoStrong G := by
      by_contra h
      unfold TwoStrong at h
      push Not at h
      exact fail (twoStrong_reduction (by omega) smaller D hW hD G hV hG h)
    have semi : ∀ v, 4 ≤ outDegree G v ∧ 4 ≤ inDegree G v := by
      intro v
      by_contra! h
      apply fail
      apply embeds_of_min_semidegree_le_three (by omega) smaller hW hD noOut noIn hV hG
      by_cases ho : 4 ≤ outDegree G v
      · have hi := h ho
        exact ⟨v, Or.inl (show inDegree G v ≤ 3 by omega)⟩
      · exact ⟨v, Or.inr (show outDegree G v ≤ 3 by omega)⟩
    have outside (a : ℕ)
        (embedBand : (∀ v, n - 1 - a ≤ outDegree G v ∧ n - 1 - a ≤ inDegree G v) →
          Embeds D G) :
        ∃ v, outDegree G v < n - 1 - a ∨ inDegree G v < n - 1 - a := by
      by_contra h
      push Not at h
      exact fail (embedBand h)
    refine
      { notOutArborescence := noOut
        notInArborescence := noIn
        manyLeaves := hk
        coreSize := hc
        denseLeaves := dense
        twoStrong := hStrong
        noFourHeart := ?_
        outsideNarrowBand := hout
        outsideQuadraticBand := ?_
        outsideLinearBand := ?_
        semidegree := semi
        exceptionalScores := ?_
        mixedDegree := ?_
        mixedBranchExcess := ?_
        noVertexSplit := ?_
        noCyclicPartition := ?_
        noMatchingCut := ?_
        noSignedRowColoring := fun h => fail (embeds_of_row_certificate hW hD hV hG hc2 h)
        reserveExpansion := reserve_expansion smaller hW hD hV hG fail
        halfHostPairs := half_host_pairs hW hD hV hG fail hc2 }
    · rintro ⟨u, hu, hparent, A, hdisj, hA, hB, hcross⟩
      have hIn (v : V) : ∃ w, G.Adj w v := by
        obtain ⟨w, hw⟩ := card_pos.mp (show 0 < inDegree G v from (by decide : 0 < 4).trans_le (semi v).2)
        exact ⟨w, (mem_filter.mp hw).2⟩
      have hOut (v : V) : ∃ w, G.Adj v w := by
        obtain ⟨w, hw⟩ := card_pos.mp (show 0 < outDegree G v from (by decide : 0 < 4).trans_le (semi v).1)
        exact ⟨w, (mem_filter.mp hw).2⟩
      exact fail (ProofWork.HeartFourStep.embeds_heart_four D hW hD G hV hG hIn hOut
        (embeds_heart_three (by omega) D hW hD G hV hG ((by decide : 4 ≤ 5).trans hc))
        u hu hparent A hdisj hA hB hcross)
    · intro a ha hak hweight
      apply outside a
      intro hBand
      exact SumnerHallMaster.embeds_of_hall_weighted_cutoff hn ha D hW hD G hV hG
        hBand hak hc2 hweight
    · intro a ha hweight
      apply outside a
      intro hBand
      exact SumnerHallConnector.embeds_of_linear_leaf_band hn ha D hW hD G hV hG hBand hweight
    · by_contra! h
      exact fail (SumnerFewExc.few_branch n D hW hD hc2 G hV hG h)
    · intro w
      by_contra! h
      apply fail
      by_cases hOut : outDegree D w = 0
      · apply embeds_of_degree_ge_half (by omega) smaller hW hD hV hG w
        simpa [hOut] using h
      · by_cases hIn : inDegree D w = 0
        · apply embeds_of_degree_ge_half (by omega) smaller hW hD hV hG w
          simpa [hIn] using h
        · exact embeds_of_mixed_degree_bound (by omega) smaller hW hD hV hG w
            (Nat.pos_of_ne_zero hOut) (Nat.pos_of_ne_zero hIn) h
    · intro w ha hb
      by_contra! h
      exact fail (embeds_of_mixed_root_excess (by omega) smaller hW hD hV hG w ha hb h)
    · rintro ⟨t, v, label, hzero, hadj, hcap⟩
      exact fail (OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1.embeds_of_split
        smaller hW hD hG t v label hzero hadj hcap)
    · rintro ⟨g, hs, hg⟩
      apply fail (SumnerCyclicDensity.embeds_of_cyclic_parts hn smaller hW hD dense hV hG g hg ?_)
      intro i
      obtain ⟨v, hv⟩ := hs i
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    · rintro ⟨A, hA, hB, hBackA, hBackB⟩
      exact fail (SumnerAlmostDominant.embeds_of_matching_cut smaller hW hD hV hG A hA hB hBackA hBackB)

/-- The remaining case is equivalent to the unrestricted conjecture. -/
theorem frontier_iff_sumner : RemainingCase ↔
    type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture := by
  refine ⟨reduces_to_frontier, ?_⟩
  intro allOrders n hn _ W _ _ D _ hW hD V _ _ G _ hV hG _
  exact allOrders n (by omega) D hW hD G hV hG

end SumnerFrontier
