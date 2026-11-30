import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

/-!
# Mixed leaf absorption in a cyclic tournament

The smallest part is reserved in its entirety. Reservations on its predecessor
and successor are proportional to the two signs of the removed leaves.
-/

namespace SumnerCyclicLeaves

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

private def cell {V : Type} [Fintype V] (g : V → Fin 3) (i : Fin 3) : Finset V :=
  univ.filter fun v => g v = i

@[simp] private lemma mem_cell {V : Type} [Fintype V] {g : V → Fin 3} {i : Fin 3} {v : V} :
    v ∈ cell g i ↔ g v = i := by simp [cell]

private lemma disjoint_cells {V : Type} [Fintype V] (g : V → Fin 3) {i j : Fin 3}
    (h : i ≠ j) : Disjoint (cell g i) (cell g j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_cell.mp hi).symm.trans (mem_cell.mp hj))

private lemma color_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma nonadjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.Connected) (hn : 3 ≤ Fintype.card W)
    {a b : W} (ha : T.degree a = 1) (hb : T.degree b = 1) : ¬ T.Adj a b := by
  intro hab
  have ha' := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ha
  have hb' := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hb
  have hwalk {x y : W} (p : T.Walk x y) : x = a ∨ x = b → y = a ∨ y = b := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (ha'.unique h hab))
      · exact ih (Or.inl (hb'.unique h hab.symm))
  have hcover : ({a, b} : Finset W) = univ := eq_univ_of_forall fun w => by
    obtain ⟨p⟩ := hT.preconnected a w
    simpa using hwalk p (Or.inl rfl)
  have hcard := congrArg Finset.card hcover
  rw [card_pair (T.ne_of_adj hab), card_univ] at hcard
  omega

private lemma pack_into_cells {L V : Type} [Fintype L] [Fintype V]
    (q : L → Fin 3) (g : V → Fin 3) (R : Fin 3 → Finset V) (v0 : V)
    (hR : ∀ i, R i ⊆ cell g i)
    (hcap : ∀ i, #(cell q i) ≤ #(R i)) :
    ∃ F : L → V, Function.Injective F ∧ ∀ l, F l ∈ R (q l) := by
  classical
  have hpart : ∀ i, ∃ f : L → V, Set.InjOn f {l | q l = i} ∧
      ∀ l, q l = i → f l ∈ R i := by
    intro i
    obtain ⟨e⟩ : Nonempty (↥(cell q i) ↪ ↥(R i)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcap i)
    let f (l : L) : V := if h : q l = i then (e ⟨l, mem_cell.mpr h⟩).1 else v0
    refine ⟨f, ?_, fun l h => ?_⟩
    · intro a ha b hb hab
      change q a = i at ha
      change q b = i at hb
      have heq : e ⟨a, mem_cell.mpr ha⟩ = e ⟨b, mem_cell.mpr hb⟩ :=
        Subtype.ext (by simpa [f, ha, hb] using hab)
      exact congrArg Subtype.val (e.injective heq)
    · rw [show f l = (e ⟨l, mem_cell.mpr h⟩).1 by simp [f, h]]
      exact (e ⟨l, mem_cell.mpr h⟩).2
  choose f hf hmem using hpart
  let F (l : L) := f (q l) l
  have hF : ∀ l, F l ∈ R (q l) := fun l => hmem (q l) l rfl
  refine ⟨F, ?_, hF⟩
  intro a b eq
  have hcolor : ∀ l, g (F l) = q l := fun l => mem_cell.mp (hR (q l) (hF l))
  have hab : q a = q b := (hcolor a).symm.trans ((congrArg g eq).trans (hcolor b))
  apply hf (q b) hab rfl
  change f (q a) a = f (q b) b at eq
  simpa only [hab] using eq

private theorem embeds_of_middle_part {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = n)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (g : V → Fin 3) (hg : ∀ x y, g y = g x + 1 → G.Adj x y)
    (hsmall : ∀ j, #(cell g 1) ≤ #(cell g j))
    (hpos : 0 < #(cell g 1)) (hn : 2 ≤ n - #(cell g 1))
    (hLeaves : #(cell g 1) ≤ #{w | T.degree w = 1}) :
    Embeds D G := by
  classical
  let A := cell g 0
  let B := cell g 1
  let C := cell g 2
  obtain ⟨L, hLsub, hLc⟩ := exists_subset_card_eq hLeaves
  let K := Lᶜ
  have hK : #K = n - #B := by rw [show K = Lᶜ from rfl, card_compl, hW, hLc]
  have hp_ex : ∀ l : L, ∃ p : K, T.Adj l.1 p.1 ∧ ∀ w, T.Adj l.1 w → w = p.1 := by
    intro l
    have hl : T.degree l.1 = 1 := (mem_filter.mp (hLsub l.2)).2
    obtain ⟨p, hAdj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    have hp : p ∈ K := mem_compl.mpr fun hm => by
      have hpd := (mem_filter.mp (hLsub hm)).2
      exact nonadjacent_leaves hT.connected (by omega) hl hpd hAdj
    exact ⟨⟨p, hp⟩, hAdj, huniq⟩
  choose p hp using hp_ex
  let out (l : L) := D.Adj (p l).1 l.1
  let Lout : Finset L := univ.filter out
  let Lin : Finset L := Loutᶜ
  have htotal : #Lout + #Lin = #B := by
    rw [show Lin = Loutᶜ from rfl, card_add_card_compl, Fintype.card_coe, hLc]
  have hout_le : #Lout ≤ #B := by
    rw [← htotal]
    exact Nat.le_add_right _ _
  have hin_le : #Lin ≤ #B := by
    rw [← htotal]
    exact Nat.le_add_left _ _
  obtain ⟨RA, hRAsub, hRAc⟩ := exists_subset_card_eq
    (show #Lout ≤ #A from hout_le.trans (hsmall 0))
  obtain ⟨RC, hRCsub, hRCc⟩ := exists_subset_card_eq
    (show #Lin ≤ #C from hin_le.trans (hsmall 2))
  have hBA : Disjoint B RA := (disjoint_cells g (by decide : (1 : Fin 3) ≠ 0)).mono_right hRAsub
  have hBC : Disjoint B RC := (disjoint_cells g (by decide : (1 : Fin 3) ≠ 2)).mono_right hRCsub
  have hAC : Disjoint RA RC := (disjoint_cells g (by decide : (0 : Fin 3) ≠ 2)).mono hRAsub hRCsub
  let Z := B ∪ RA ∪ RC
  let U := Zᶜ
  have hZ : #Z = 2 * #B := by
    change #(B ∪ RA ∪ RC) = 2 * #B
    rw [card_union_of_disjoint (by simpa only [disjoint_union_left] using And.intro hBC hAC),
      card_union_of_disjoint hBA, hRAc, hRCc]
    omega
  have hU : #U = 2 * (n - #B) - 2 := by
    rw [show U = Zᶜ from rfl, card_compl, hV, hZ]
    omega
  have hK2 : 2 ≤ #K := by rw [hK]; exact hn
  have hKlt : #K < n := by
    rw [hK]
    exact Nat.sub_lt (by omega) hpos
  have hUcard : #U = 2 * #K - 2 := by rw [hK]; exact hU
  have hUpos : 1 ≤ #U := by rw [hUcard]; omega
  obtain ⟨f, hfinj⟩ := embeds_induced_forest_of_ih ih ⟨T, hT, hO⟩
    (A := K) (le_trans (by decide : 1 ≤ 2) hK2) hKlt hG (U := U) hUpos hUcard.ge
  have hparent_color (l : L) : g (f (p l)).1 = 0 ∨ g (f (p l)).1 = 2 := by
    rcases color_cases (g (f (p l)).1) with h | h | h
    · exact Or.inl h
    · exact (mem_compl.mp (f (p l)).2 (mem_union_left RC (mem_union_left RA (mem_cell.mpr h)))).elim
    · exact Or.inr h
  let q (l : L) : Fin 3 :=
    if out l then (if g (f (p l)).1 = 0 then 1 else 0)
    else (if g (f (p l)).1 = 2 then 1 else 2)
  let R (i : Fin 3) := if i = 0 then RA else if i = 1 then B else RC
  have hR0 : R 0 = RA := by simp [R]
  have hR1 : R 1 = B := by simp [R]
  have hR2 : R 2 = RC := by simp [R]
  have hR : ∀ i, R i ⊆ cell g i := by
    intro i
    rcases color_cases i with rfl | rfl | rfl
    · rw [hR0]; exact hRAsub
    · rw [hR1]
    · rw [hR2]; exact hRCsub
  have hRZ : ∀ i, R i ⊆ Z := by
    intro i v hv
    rcases color_cases i with rfl | rfl | rfl
    · exact mem_union_left RC (mem_union_right B (hR0 ▸ hv))
    · exact mem_union_left RC (mem_union_left RA (hR1 ▸ hv))
    · exact mem_union_right (B ∪ RA) (hR2 ▸ hv)
  have hcap : ∀ i, #(cell q i) ≤ #(R i) := by
    intro i
    rcases color_cases i with rfl | rfl | rfl
    · rw [hR0, hRAc]
      apply card_le_card
      intro l hl
      by_cases ho : out l
      · exact mem_filter.mpr ⟨mem_univ l, ho⟩
      · rcases hparent_color l with h | h <;>
          exact (by simpa [q, ho, h] using mem_cell.mp hl : False).elim
    · rw [hR1, ← hLc, ← Fintype.card_coe L, ← card_univ]
      exact card_le_card (subset_univ _)
    · rw [hR2, hRCc]
      apply card_le_card
      intro l hl
      apply mem_compl.mpr
      intro hLout
      have ho : out l := (mem_filter.mp hLout).2
      rcases hparent_color l with h | h <;>
        exact (by simpa [q, ho, h] using mem_cell.mp hl : False).elim
  let v0 : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨F, hF_inj, hF_mem⟩ := pack_into_cells q g R v0 hR hcap
  have hFq (l : L) : g (F l) = q l := mem_cell.mp (hR (q l) (hF_mem l))
  have hFz (l : L) : F l ∈ Z := hRZ (q l) (hF_mem l)
  have add0 : (0 : Fin 3) + 1 = 1 := by decide
  have add1 : (1 : Fin 3) + 1 = 2 := by decide
  have add2 : (2 : Fin 3) + 1 = 0 := by decide
  have hExtend (l : L) :
      (D.Adj (p l).1 l.1 → G.Adj (f (p l)).1 (F l)) ∧
      (D.Adj l.1 (p l).1 → G.Adj (F l) (f (p l)).1) := by
    constructor
    · intro ho
      have ho' : out l := ho
      apply hg
      rw [hFq]
      rcases hparent_color l with h | h <;> simp [q, ho', h, add0, add2]
    · intro hi
      have ho : ¬ out l := (hO.2 l.1 (p l).1 (hp l).1).mp hi
      apply hg
      rw [hFq]
      rcases hparent_color l with h | h <;> simp [q, ho, h, add1, add2]
  let E (w : W) : V :=
    if h : w ∈ L then F ⟨w, h⟩ else (f ⟨w, mem_compl.mpr h⟩).1
  refine ⟨⟨E, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ L
    · let l : L := ⟨a, ha⟩
      have hp_eq : b = (p l).1 := (hp l).2 b (hO.1 a b hab)
      subst b
      have hb : (p l).1 ∉ L := mem_compl.mp (p l).2
      simpa [E, ha, hb, l] using (hExtend l).2 hab
    · by_cases hb : b ∈ L
      · let l : L := ⟨b, hb⟩
        have hp_eq : a = (p l).1 := (hp l).2 a (hO.1 a b hab).symm
        subst a
        have ha' : (p l).1 ∉ L := mem_compl.mp (p l).2
        simpa [E, ha', hb, l] using (hExtend l).1 hab
      · have h := f.map_adj' (u := ⟨a, mem_compl.mpr ha⟩) (v := ⟨b, mem_compl.mpr hb⟩) hab
        simpa [E, ha, hb] using h
  · intro a b hab
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · have heq : F ⟨a, ha⟩ = F ⟨b, hb⟩ := by simpa [E, ha, hb] using hab
      exact congrArg Subtype.val (hF_inj heq)
    · have heq : F ⟨a, ha⟩ = (f ⟨b, mem_compl.mpr hb⟩).1 := by simpa [E, ha, hb] using hab
      exact (mem_compl.mp (f ⟨b, mem_compl.mpr hb⟩).2 (heq ▸ hFz ⟨a, ha⟩)).elim
    · have heq : (f ⟨a, mem_compl.mpr ha⟩).1 = F ⟨b, hb⟩ := by simpa [E, ha, hb] using hab
      exact (mem_compl.mp (f ⟨a, mem_compl.mpr ha⟩).2 (heq.symm ▸ hFz ⟨b, hb⟩)).elim
    · have heq : f ⟨a, mem_compl.mpr ha⟩ = f ⟨b, mem_compl.mpr hb⟩ :=
        Subtype.ext (by simpa [E, ha, hb] using hab)
      exact congrArg Subtype.val (hfinj heq)

/-- A smallest nonempty block of a cyclic tournament absorbs the same number of leaves of
either sign, given the smaller-order Sumner hypothesis. -/
theorem embeds_of_smallest_block_leaves {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (g : V → Fin 3) (hg : ∀ x y, g y = g x + 1 → G.Adj x y)
    (i : Fin 3)
    (hsmall : ∀ j, #{v | g v = i} ≤ #{v | g v = j})
    (hpos : 0 < #{v | g v = i}) (hn : 2 ≤ n - #{v | g v = i})
    (hLeaves : #{v | g v = i} ≤ #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg (w : W) : #{z | D.Adj w z ∨ D.Adj z w} = T.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => h.elim (hO.1 w z) (fun h' => (hO.1 z w h').symm), ?_⟩
    intro h
    by_cases hw : D.Adj w z
    · exact Or.inl hw
    · exact Or.inr (Classical.byContradiction fun hz => hw ((hO.2 w z h).mpr hz))
  simp_rw [hdeg] at hLeaves
  let t := i - 1
  let g' (v : V) := g v - t
  have hc (j : Fin 3) : cell g' j = cell g (j + t) := by
    ext v
    simp [g', sub_eq_iff_eq_add]
  have hbase : 1 + t = i := by dsimp [t]; abel
  have hB : cell g' 1 = cell g i := by rw [hc, hbase]
  have hg' : ∀ x y, g' y = g' x + 1 → G.Adj x y := by
    intro x y h
    apply hg
    calc
      g y = (g y - t) + t := (sub_add_cancel _ _).symm
      _ = (g x - t + 1) + t := congrArg (fun j => j + t) h
      _ = g x + 1 := by abel
  refine embeds_of_middle_part ih hT hO hW hV hG g' hg' ?_ ?_ ?_ ?_
  · intro j
    rw [hB, hc]
    exact hsmall _
  · rwa [hB]
  · rwa [hB]
  · rwa [hB]

end SumnerCyclicLeaves
