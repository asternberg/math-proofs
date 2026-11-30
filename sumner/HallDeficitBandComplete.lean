import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Master Core-Edge + Hall-Deficit Theorem for Sumner's Conjecture

Proves that an oriented tree `D` on `n` vertices with `k` leaves and `m = n - k ≥ 2` core vertices
embeds in every tournament `G` on `2n - 2` vertices of minimum semidegree `δ⁰(G) ≥ n - 1 - a`
(`1 ≤ a ≤ k`) whenever `D` admits a root/sign anchor `(r0, sign0)` ruling out tree-level Hall
obstruction pairs `(Aplus, Aminus)` via the Master Core-Edge + Tournament Score Inequality:
  `|Aplus| * (|Aplus| - 1) + 2 * e_core(C \ Aplus, Aplus) ≤ 2 * |Aplus| * (a - d - 1)`
and dually for `Aminus`.
-/

namespace SumnerHallMaster

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

private lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

private lemma degree_sum_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) (v : V) (hv : v ∈ P) :
    (P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card = P.card - 1 := by
  have hdisj : Disjoint (P.filter (G.Adj v)) (P.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hw =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hunion : P.filter (G.Adj v) ∪ P.filter (fun u => G.Adj u v) = P.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨huP, h⟩ | ⟨huP, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, huP⟩
      · exact ⟨ne_of_adj_tourn hG h, huP⟩
    · rintro ⟨hne, huP⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨huP, h⟩
      · exact Or.inr ⟨huP, h⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at hc
  exact hc

lemma sum_outDeg_eq_sum_inDeg {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ v ∈ P, (P.filter (G.Adj v)).card = ∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma two_mul_sum_inDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card) = P.card * (P.card - 1) := by
  have hsum : ∑ v ∈ P, ((P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card) =
      ∑ _v ∈ P, (P.card - 1) :=
    Finset.sum_congr rfl fun v hv => degree_sum_finset hG P v hv
  rw [Finset.sum_add_distrib, sum_outDeg_eq_sum_inDeg G P, Finset.sum_const, smul_eq_mul] at hsum
  omega

lemma two_mul_sum_outDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (G.Adj v)).card) = P.card * (P.card - 1) := by
  rw [sum_outDeg_eq_sum_inDeg G P]
  exact two_mul_sum_inDeg_finset hG P

lemma exists_outDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra! hlt
  have hle : ∀ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n - 4 :=
    fun v _ => by have := hlt v; omega
  have hsum_le : ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤
      (Finset.univ : Finset V).card * (2 * n - 4) := by
    calc ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card
        ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 * n - 4) := Finset.sum_le_sum hle
      _ = (Finset.univ : Finset V).card * (2 * n - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum] at hsum_le
  have h2 := two_mul_sum_outDeg_finset hG (Finset.univ : Finset V)
  rw [Finset.card_univ, hV] at hsum_le h2
  have hlt_mul : (2 * n - 2) * (2 * n - 4) < (2 * n - 2) * (2 * n - 2 - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

lemma exists_inDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
  let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
  exact exists_outDeg_ge_n_sub_one hn Grev hV hGrev

lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

private theorem degree_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

private theorem unique_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private theorem path_stays_in_core {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) →
      ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h; apply hno; subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1; omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

private theorem core_isTree {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W)) :
    (T.induce ({w : W | T.degree w ≠ 1} : Set W)).IsTree := by
  have hpre : (T.induce ({w : W | T.degree w ≠ 1} : Set W)).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

private theorem path_of_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

private theorem no_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

private theorem leaf_parent_exists {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) :=
    fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

set_option maxHeartbeats 1600000 in
/-- **Master Core-Edge + Hall-Deficit Theorem**:
Given an oriented tree `D` on `n` vertices with leaf set `L` (`|L| = k`), core `C = W \ L`
(`|C| = n - k ≥ 2`), and a tournament `G` on `2n - 2` vertices with minimum semidegree
`δ⁰(G) ≥ n - 1 - a` (`1 ≤ a ≤ k`), suppose there is a core vertex `r0 ∈ C` and `signOut : Bool`
such that NO nonempty Hall-obstruction leaf set `S ⊆ L` can arise at the tree level:
specifically, for every `d` with `d < a` and `1 ≤ k - d`, there do NOT exist disjoint subsets
`Aplus, Aminus ⊆ C` with:
  1. `(signOut = true → r0 ∉ Aplus)` and `(signOut = false → r0 ∉ Aminus)`
  2. `k - d ≤ ∑ p ∈ Aplus, k+(p) + ∑ q ∈ Aminus, k-(q)`
  3. `∀ p ∈ Aplus, deg^-_{C}(p) ≤ a - d - 1` and
     `Aplus.card * (Aplus.card - 1) + 2 * #{(q, p) ∈ (C \ Aplus) × Aplus | D.Adj q p} ≤ 2 * Aplus.card * (a - d - 1)`
  4. `∀ q ∈ Aminus, deg^+_{C}(q) ≤ a - d - 1` and
     `Aminus.card * (Aminus.card - 1) + 2 * #{(q, p) ∈ Aminus × (C \ Aminus) | D.Adj q p} ≤ 2 * Aminus.card * (a - d - 1)`.
Then `Embeds D G` holds! -/
theorem embeds_of_master_hall_criterion {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hak : a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (r0 : W)
    (hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1)
    (signOut : Bool)
    (hNoObs :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ d : ℕ, d < a → 1 ≤ Lset.card - d →
        ∀ Aplus Aminus : Finset W,
          Aplus ⊆ Cset → Aminus ⊆ Cset → Disjoint Aplus Aminus →
          (signOut = true → r0 ∉ Aplus) →
          (signOut = false → r0 ∉ Aminus) →
          (∀ p ∈ Aplus, (Cset.filter (fun q => D.Adj q p)).card ≤ a - d - 1) →
          (∀ q ∈ Aminus, (Cset.filter (fun p => D.Adj q p)).card ≤ a - d - 1) →
          Aplus.card * (Aplus.card - 1) +
            2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
            2 * Aplus.card * (a - d - 1) →
          Aminus.card * (Aminus.card - 1) +
            2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
            2 * Aminus.card * (a - d - 1) →
          (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
            (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := by
    intro w; simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := by
    intro w; simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  have hk_ge_a : a ≤ k := hak
  have hr0_deg : T.degree r0 ≠ 1 := by rw [hdeg_eq]; exact hr0_core
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), hTc,
     fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  -- Choose anchor vertex v0 in V with degree >= n - 1 in direction signOut
  have hex_v0 : ∃ v0 : V,
      (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj v0)).card) ∧
      (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v0)).card) := by
    by_cases hso : signOut = true
    · obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun _ => hv0, fun hf => by rw [hso] at hf; cases hf⟩
    · obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun ht => absurd ht hso, fun _ => hv0⟩
  obtain ⟨v0, hv0_out, hv0_in⟩ := hex_v0
  let r0_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨r0, hr0_deg⟩
  obtain ⟨f, hf_inj, hf_r0⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc hcard_core hDc
    r0_sub G hG.1 (n - 1 - a) (by omega) hSemi v0
  let fc : ({w : W | T.degree w ≠ 1} : Set W) → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  -- Leaf type and candidate choices in F
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  -- Helper: split neighbors of any fc p into F and used.erase (fc p)
  have hsplit_out : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on Lsub!
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    -- 1. Every leaf l ∈ S has choices(l).card ≥ k - a, so d < a!
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - a ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_a : d < a := by
      have := hchoices_lb l0
      omega
    -- 2. Define Aplus and Aminus in Cset
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Csub := ({w : W | T.degree w ≠ 1} : Set W)
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have hAm_sub : Aminus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    -- 3. Disjoint Aplus Aminus: if p ∈ both, choices(l+) ∪ choices(l-) = F, size n+k-2 ≥ k ≥ S.card!
    have hDisj_sub : Disjoint Aplus_sub Aminus_sub := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨lp, hlpS, hlp_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨lm, hlmS, hlm_eq⟩ := Finset.mem_image.mp hp2
      have hlp_in : lp ∈ S := (Finset.mem_filter.mp hlpS).1
      have hlp_out : isOut lp := (Finset.mem_filter.mp hlpS).2
      have hlm_in : lm ∈ S := (Finset.mem_filter.mp hlmS).1
      have hlm_nout : ¬ isOut lm := (Finset.mem_filter.mp hlmS).2
      have hF_sub : F ⊆ U_S := by
        rw [hUS_eq]
        intro z hzF
        have hzne : z ≠ fc p := fun heq =>
          (Finset.mem_sdiff.mp hzF).2 (heq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ p))
        rcases adj_or_rev_tourn hG hzne.symm with h1 | h2
        · apply Finset.subset_biUnion_of_mem choices hlp_in
          simp only [choices, hlp_out, ↓reduceIte, hlp_eq, Finset.mem_filter]
          exact ⟨hzF, h1⟩
        · apply Finset.subset_biUnion_of_mem choices hlm_in
          simp only [choices, hlm_nout, ↓reduceIte, hlm_eq, Finset.mem_filter]
          exact ⟨hzF, h2⟩
      have hF_le := Finset.card_le_card hF_sub
      omega
    have hDisj : Disjoint Aplus Aminus := Finset.disjoint_map embC |>.mpr hDisj_sub
    -- 4. Pinned r0 exclusion
    have hr0_not_Ap : signOut = true → r0 ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_out hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    have hr0_not_Am : signOut = false → r0 ∉ Aminus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hp
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_in hso
      have h1 := hsplit_in r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u v0)).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par, hfc_r0]
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      omega
    -- 5. Key bound: for every p ∈ Aplus_sub, |N^-_G(fc p) ∩ used| ≤ a - d - 1,
    --    and for every q ∈ Aminus_sub, |N^+_G(fc q) ∩ used| ≤ a - d - 1!
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ a - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ a - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    -- 6. Helper injection map from Cset to V
    let fcW : W → V := fun q => if hq : T.degree q ≠ 1 then fc ⟨q, hq⟩ else v0
    have hfcW_eq : ∀ (q : W) (hq : T.degree q ≠ 1), fcW q = fc ⟨q, hq⟩ :=
      fun q hq => dif_pos hq
    have hfcW_inj : ∀ q1 ∈ Cset, ∀ q2 ∈ Cset, fcW q1 = fcW q2 → q1 = q2 := by
      intro q1 hq1 q2 hq2 heq
      have h1 : T.degree q1 ≠ 1 := (hC_iff q1).mp hq1
      have h2 : T.degree q2 ≠ 1 := (hC_iff q2).mp hq2
      rw [hfcW_eq q1 h1, hfcW_eq q2 h2] at heq
      exact congrArg Subtype.val (hfc_inj heq)
    -- Individual core degree bounds
    have hCoreIn_le : ∀ w ∈ Aplus, (Cset.filter (fun q => D.Adj q w)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
      have hle := hin_used_le p hp
      have hinj_map : (Cset.filter (fun q => D.Adj q p.val)).card ≤
          (used.filter (fun u => G.Adj u (fc p))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
          have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1
          let q_sub : Csub := ⟨q, hqC⟩
          rw [hfcW_eq q hqC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub),
            f.map_adj' (u := q_sub) (v := p) hq.2⟩
        · intro q1 hq1 q2 hq2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          exact hfcW_inj q1 hq1.1 q2 hq2.1 heq
      exact hinj_map.trans hle
    have hCoreOut_le : ∀ w ∈ Aminus, (Cset.filter (fun p => D.Adj w p)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
      have hle := hout_used_le q hq
      have hinj_map : (Cset.filter (fun p => D.Adj q.val p)).card ≤
          (used.filter (G.Adj (fc q))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
          have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1
          let p_sub : Csub := ⟨p, hpC⟩
          rw [hfcW_eq p hpC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub),
            f.map_adj' (u := q) (v := p_sub) hp.2⟩
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          exact hfcW_inj p1 hp1.1 p2 hp2.1 heq
      exact hinj_map.trans hle
    -- 7. Master Tournament + Core-Edge Sum Inequality for Aplus
    have hMaster_Ap :
        Aplus.card * (Aplus.card - 1) +
          2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
          2 * Aplus.card * (a - d - 1) := by
      let Pplus : Finset V := Aplus_sub.image fc
      have hPp_card : Pplus.card = Aplus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hpt : ∀ p ∈ Aplus_sub,
          (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            (used.filter (fun u => G.Adj u (fc p))).card := by
        intro p hp
        have hPp_sub_used : Pplus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aplus_sub)
        have hdisj : Disjoint (Pplus.filter (fun u => G.Adj u (fc p)))
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pplus.filter (fun u => G.Adj u (fc p)) ∪
            (used \ Pplus).filter (fun u => G.Adj u (fc p)) =
            used.filter (fun u => G.Adj u (fc p)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPp_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pplus <;> tauto
        have hcard_eq : (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card =
            (used.filter (fun u => G.Adj u (fc p))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1.1
            let q_sub : Csub := ⟨q, hqC⟩
            rw [hfcW_eq q hqC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub), ?_⟩,
              f.map_adj' (u := q_sub) (v := p) hq.2⟩
            intro hmemP
            obtain ⟨q', hq'Ap, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hqq' : q_sub = q' := hfc_inj hfc_eq.symm
            apply hq.1.2
            exact Finset.mem_map.mpr ⟨q', hq'Ap, (congrArg Subtype.val hqq').symm⟩
          · intro q1 hq1 q2 hq2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq1 hq2
            exact hfcW_inj q1 hq1.1.1 q2 hq2.1.1 heq
        omega
      have hsum1 : ∑ p ∈ Aplus_sub,
          ((Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card) ≤
          ∑ p ∈ Aplus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun p hp => (hpt p hp).trans (hin_used_le p hp)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ p ∈ Aplus_sub, (Pplus.filter (fun u => G.Adj u (fc p))).card =
          ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card :=
        (Finset.sum_image (f := fun v => (Pplus.filter (fun u => G.Adj u v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ p ∈ Aplus_sub, ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card =
          ∑ w ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q w)).card :=
        (Finset.sum_map Aplus_sub embC
          (fun w => ((Cset \ Aplus).filter (fun q => D.Adj q w)).card)).symm
      have h2P := two_mul_sum_inDeg_finset hG Pplus
      have hAp_cnt : Aplus_sub.card = Aplus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAp_cnt] at hsum1
      rw [hPp_card] at h2P
      have hmul_assoc1 : 2 * (Aplus.card * (a - d - 1)) = 2 * Aplus.card * (a - d - 1) := by ring
      omega
    -- 8. Master Tournament + Core-Edge Sum Inequality for Aminus
    have hMaster_Am :
        Aminus.card * (Aminus.card - 1) +
          2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
          2 * Aminus.card * (a - d - 1) := by
      let Pminus : Finset V := Aminus_sub.image fc
      have hPm_card : Pminus.card = Aminus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hqt : ∀ q ∈ Aminus_sub,
          (Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            (used.filter (G.Adj (fc q))).card := by
        intro q hq
        have hPm_sub_used : Pminus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aminus_sub)
        have hdisj : Disjoint (Pminus.filter (G.Adj (fc q)))
            ((used \ Pminus).filter (G.Adj (fc q))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pminus.filter (G.Adj (fc q)) ∪
            (used \ Pminus).filter (G.Adj (fc q)) =
            used.filter (G.Adj (fc q)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPm_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pminus <;> tauto
        have hcard_eq : (Pminus.filter (G.Adj (fc q))).card +
            ((used \ Pminus).filter (G.Adj (fc q))).card =
            (used.filter (G.Adj (fc q))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            ((used \ Pminus).filter (G.Adj (fc q))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1.1
            let p_sub : Csub := ⟨p, hpC⟩
            rw [hfcW_eq p hpC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub), ?_⟩,
              f.map_adj' (u := q) (v := p_sub) hp.2⟩
            intro hmemP
            obtain ⟨p', hp'Am, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hpp' : p_sub = p' := hfc_inj hfc_eq.symm
            apply hp.1.2
            exact Finset.mem_map.mpr ⟨p', hp'Am, (congrArg Subtype.val hpp').symm⟩
          · intro p1 hp1 p2 hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
            exact hfcW_inj p1 hp1.1.1 p2 hp2.1.1 heq
        omega
      have hsum1 : ∑ q ∈ Aminus_sub,
          ((Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card) ≤
          ∑ q ∈ Aminus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun q hq => (hqt q hq).trans (hout_used_le q hq)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ q ∈ Aminus_sub, (Pminus.filter (G.Adj (fc q))).card =
          ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card :=
        (Finset.sum_image (f := fun v => (Pminus.filter (G.Adj v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ q ∈ Aminus_sub, ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card =
          ∑ w ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj w p)).card :=
        (Finset.sum_map Aminus_sub embC
          (fun w => ((Cset \ Aminus).filter (fun p => D.Adj w p)).card)).symm
      have h2P := two_mul_sum_outDeg_finset hG Pminus
      have hAm_cnt : Aminus_sub.card = Aminus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAm_cnt] at hsum1
      rw [hPm_card] at h2P
      have hmul_assoc2 : 2 * (Aminus.card * (a - d - 1)) = 2 * Aminus.card * (a - d - 1) := by ring
      omega
    -- 9. Bound Splus.card and Sminus.card by leaf counts of Aplus and Aminus!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    -- 10. Contradict hNoObs!
    have hlt_obs := hNoObs d hd_lt_a h1_le_kd Aplus Aminus hAp_sub hAm_sub hDisj
      hr0_not_Ap hr0_not_Am hCoreIn_le hCoreOut_le hMaster_Ap hMaster_Am
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < k - d at hlt_obs
    omega
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  -- Glue core embedding fc and leaf matching gL!
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

/-- **Unconditional `[n - 3, n]` Band Theorem (`α = 2`, all `n ≥ 6`)**:
Every oriented tree `D` on `n` vertices with `k ≥ 4` leaves and `n - k ≥ 2` internal vertices
embeds in EVERY tournament `G` on `2n - 2` vertices whose minimum semidegree is at least `n - 3`
(equivalently, every vertex out-degree lies in `[n - 3, n]`). -/
theorem embeds_band_alpha_two {n : ℕ} (hn : 6 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 3 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 3 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk4 : 4 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hC_pos : 0 < Cset.card := by change 2 ≤ n - Lset.card at hcore2; omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  -- Every leaf in Lset has a unique neighbor in Cset!
  have hleaf_part : Lset.card =
      ∑ p ∈ Cset, ((Lset.filter (fun l => D.Adj p l)).card +
                   (Lset.filter (fun l => D.Adj l p)).card) := by
    have hbiU : Lset = Cset.biUnion (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hlL
        have hldeg : T.degree l = 1 := (hL_iff l).mp hlL
        obtain ⟨p, hp⟩ := leaf_parent_exists T hT hc_ne ⟨l, hldeg⟩
        refine ⟨p.val, (hC_iff p.val).mpr p.property, hlL, ?_⟩
        rcases adj_or_rev_orient hO hp with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro ⟨_, _, hlL, _⟩; exact hlL
    have hpw : (Cset : Set W).PairwiseDisjoint
        (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
      intro p1 _ p2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      simp only [Finset.mem_filter] at hl1 hl2
      have hldeg : T.degree l = 1 := (hL_iff l).mp hl1.1
      have hT1 : T.Adj l p1 := hl1.2.elim (fun h => (hO.1 p1 l h).symm) (hO.1 l p1)
      have hT2 : T.Adj l p2 := hl2.2.elim (fun h => (hO.1 p2 l h).symm) (hO.1 l p2)
      exact hne (unique_neighbor T hldeg hT1 hT2)
    have hcard_biU := congrArg Finset.card hbiU
    rw [Finset.card_biUnion hpw] at hcard_biU
    rw [hcard_biU]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hdisj_dir : Disjoint (Lset.filter (fun l => D.Adj p l))
        (Lset.filter (fun l => D.Adj l p)) :=
      Finset.disjoint_left.mpr fun l h1 h2 => by
        have hpl := (Finset.mem_filter.mp h1).2
        have hlp := (Finset.mem_filter.mp h2).2
        exact ((hO.2 p l (hO.1 p l hpl)).mp hpl) hlp
    have hun_dir : Lset.filter (fun l => D.Adj p l ∨ D.Adj l p) =
        Lset.filter (fun l => D.Adj p l) ∪ Lset.filter (fun l => D.Adj l p) := by
      ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hun_dir, Finset.card_union_of_disjoint hdisj_dir]
  have hsum_split : Lset.card =
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj l p)).card) := by
    rw [hleaf_part, Finset.sum_add_distrib]
  have hSemi2 : ∀ v : V, n - 1 - 2 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                          n - 1 - 2 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  have hk4' : 4 ≤ Lset.card := hk4
  -- Case 1: Some core vertex has >= 2 out-leaves
  by_cases h2out : ∃ r0 ∈ Cset, 2 ≤ (Lset.filter (fun l => D.Adj r0 l)).card
  · obtain ⟨r0, hr0C, hr0_2⟩ := h2out
    have hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1 :=
      (Finset.mem_filter.mp hr0C).2
    refine embeds_of_master_hall_criterion (a := 2) (by omega) (by decide) D hW ⟨T, hT, hO⟩
      G hV hG hSemi2 (by omega) hcore2 r0 hr0_core true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm _ hr0_not _ _ _ _ _
    have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
    have hs1 : ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card ≤
        ∑ p ∈ Cset.erase r0, (Lset.filter (fun l => D.Adj p l)).card :=
      Finset.sum_le_sum_of_subset hAp_er
    have hs1_eq := Finset.add_sum_erase Cset (fun p => (Lset.filter (fun l => D.Adj p l)).card) hr0C
    have hs2 : ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card ≤
        ∑ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card :=
      Finset.sum_le_sum_of_subset hAm
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d
    omega
  -- Case 2: Some core vertex has >= 2 in-leaves
  by_cases h2in : ∃ r0 ∈ Cset, 2 ≤ (Lset.filter (fun l => D.Adj l r0)).card
  · obtain ⟨r0, hr0C, hr0_2⟩ := h2in
    have hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1 :=
      (Finset.mem_filter.mp hr0C).2
    refine embeds_of_master_hall_criterion (a := 2) (by omega) (by decide) D hW ⟨T, hT, hO⟩
      G hV hG hSemi2 (by omega) hcore2 r0 hr0_core false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm _ _ hr0_not _ _ _ _
    have hAm_er : Aminus ⊆ Cset.erase r0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAm hx⟩
    have hs1 : ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card ≤
        ∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card :=
      Finset.sum_le_sum_of_subset hAp
    have hs2 : ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card ≤
        ∑ q ∈ Cset.erase r0, (Lset.filter (fun l => D.Adj l q)).card :=
      Finset.sum_le_sum_of_subset hAm_er
    have hs2_eq := Finset.add_sum_erase Cset (fun q => (Lset.filter (fun l => D.Adj l q)).card) hr0C
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d
    omega
  -- Case 3: Every core vertex has <= 1 out-leaf and <= 1 in-leaf!
  push Not at h2out h2in
  have h1out : ∀ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card ≤ 1 :=
    fun p hp => by have := h2out p hp; omega
  have h1in : ∀ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card ≤ 1 :=
    fun q hq => by have := h2in q hq; omega
  -- Pick any leaf parent (either an out-leaf parent or an in-leaf parent)
  by_cases hex_out : ∃ r0 ∈ Cset, 1 ≤ (Lset.filter (fun l => D.Adj r0 l)).card
  · obtain ⟨r0, hr0C, hr0_1⟩ := hex_out
    have hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1 :=
      (Finset.mem_filter.mp hr0C).2
    refine embeds_of_master_hall_criterion (a := 2) (by omega) (by decide) D hW ⟨T, hT, hO⟩
      G hV hG hSemi2 (by omega) hcore2 r0 hr0_core true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm _ hr0_not _ _ _ hMAp hMAm
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d
    by_cases hd0 : d = 0
    · subst hd0
      have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
      have hs1 : ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card ≤
          ∑ p ∈ Cset.erase r0, (Lset.filter (fun l => D.Adj p l)).card :=
        Finset.sum_le_sum_of_subset hAp_er
      have hs1_eq := Finset.add_sum_erase Cset (fun p => (Lset.filter (fun l => D.Adj p l)).card) hr0C
      have hs2 : ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card ≤
          ∑ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card :=
        Finset.sum_le_sum_of_subset hAm
      omega
    · have hd1 : d = 1 := by omega
      subst hd1
      have hAp_card : Aplus.card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ Aplus.card := by omega
        have hmul : 2 ≤ Aplus.card * (Aplus.card - 1) :=
          Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
        omega
      have hAm_card : Aminus.card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ Aminus.card := by omega
        have hmul : 2 ≤ Aminus.card * (Aminus.card - 1) :=
          Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
        omega
      have hs1 : ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card
            ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => h1out p (hAp hp)
          _ = Aplus.card := by simp
      have hs2 : ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card
            ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => h1in q (hAm hq)
          _ = Aminus.card := by simp
      omega
  · push Not at hex_out
    have h0out : ∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card = 0 :=
      Finset.sum_eq_zero fun p hp => by have := hex_out p hp; omega
    have hex_in : ∃ r0 ∈ Cset, 1 ≤ (Lset.filter (fun l => D.Adj l r0)).card := by
      by_contra! hno
      have h0in : ∑ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card = 0 :=
        Finset.sum_eq_zero fun q hq => by have := hno q hq; omega
      omega
    obtain ⟨r0, hr0C, hr0_1⟩ := hex_in
    have hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1 :=
      (Finset.mem_filter.mp hr0C).2
    refine embeds_of_master_hall_criterion (a := 2) (by omega) (by decide) D hW ⟨T, hT, hO⟩
      G hV hG hSemi2 (by omega) hcore2 r0 hr0_core false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm _ _ hr0_not _ _ hMAp hMAm
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d
    by_cases hd0 : d = 0
    · subst hd0
      have hAm_er : Aminus ⊆ Cset.erase r0 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAm hx⟩
      have hs1 : ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card ≤
          ∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card :=
        Finset.sum_le_sum_of_subset hAp
      have hs2 : ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card ≤
          ∑ q ∈ Cset.erase r0, (Lset.filter (fun l => D.Adj l q)).card :=
        Finset.sum_le_sum_of_subset hAm_er
      have hs2_eq := Finset.add_sum_erase Cset (fun q => (Lset.filter (fun l => D.Adj l q)).card) hr0C
      omega
    · have hd1 : d = 1 := by omega
      subst hd1
      have hAp_card : Aplus.card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ Aplus.card := by omega
        have hmul : 2 ≤ Aplus.card * (Aplus.card - 1) :=
          Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
        omega
      have hAm_card : Aminus.card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ Aminus.card := by omega
        have hmul : 2 ≤ Aminus.card * (Aminus.card - 1) :=
          Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
        omega
      have hs1 : ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card
            ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => h1out p (hAp hp)
          _ = Aplus.card := by simp
      have hs2 : ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card
            ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => h1in q (hAm hq)
          _ = Aminus.card := by simp
      omega

-- ============================================================================
-- SECTION 2: Unconditional Theorems on the `[n - 4, n + 1]` Band (`α = 3`)
-- ============================================================================

/-- The directional leaf counts at the core vertices partition the leaves. -/
lemma leaf_partition_sum {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    let Lset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    let Cset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
    Lset.card = ∑ p ∈ Cset, ((Lset.filter (fun l => D.Adj p l)).card +
                             (Lset.filter (fun l => D.Adj l p)).card) := by
  classical
  dsimp only
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hC_pos : 0 < Cset.card := by change 2 ≤ n - Lset.card at hcore2; omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  have hbiU : Lset = Cset.biUnion (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hlL
      have hldeg : T.degree l = 1 := (hL_iff l).mp hlL
      obtain ⟨p, hp⟩ := leaf_parent_exists T hT hc_ne ⟨l, hldeg⟩
      refine ⟨p.val, (hC_iff p.val).mpr p.property, hlL, ?_⟩
      rcases adj_or_rev_orient hO hp with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro ⟨_, _, hlL, _⟩; exact hlL
  have hpw : (Cset : Set W).PairwiseDisjoint
      (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter] at hl1 hl2
    have hldeg : T.degree l = 1 := (hL_iff l).mp hl1.1
    have hT1 : T.Adj l p1 := hl1.2.elim (fun h => (hO.1 p1 l h).symm) (hO.1 l p1)
    have hT2 : T.Adj l p2 := hl2.2.elim (fun h => (hO.1 p2 l h).symm) (hO.1 l p2)
    exact hne (unique_neighbor T hldeg hT1 hT2)
  have hcard_biU := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hpw] at hcard_biU
  rw [hcard_biU]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdisj_dir : Disjoint (Lset.filter (fun l => D.Adj p l))
      (Lset.filter (fun l => D.Adj l p)) :=
    Finset.disjoint_left.mpr fun l h1 h2 => by
      have hpl := (Finset.mem_filter.mp h1).2
      have hlp := (Finset.mem_filter.mp h2).2
      exact ((hO.2 p l (hO.1 p l hpl)).mp hpl) hlp
  have hun_dir : Lset.filter (fun l => D.Adj p l ∨ D.Adj l p) =
      Lset.filter (fun l => D.Adj p l) ∪ Lset.filter (fun l => D.Adj l p) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hun_dir, Finset.card_union_of_disjoint hdisj_dir]

private lemma disjoint_omission_out {α : Type*} [DecidableEq α]
    (C Aplus Aminus : Finset α) (kp km : α → ℕ)
    (hAp : Aplus ⊆ C) (hAm : Aminus ⊆ C) (hDisj : Disjoint Aplus Aminus)
    {r0 : α} (hr0C : r0 ∈ C) (hr0_not : r0 ∉ Aplus) :
    (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) + kp r0 +
      (∑ p ∈ C.erase r0, min (kp p) (km p)) ≤ ∑ p ∈ C, (kp p + km p) := by
  have hAp_sum : ∑ p ∈ Aplus, kp p = ∑ p ∈ C, (if p ∈ Aplus then kp p else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAp]
  have hAm_sum : ∑ q ∈ Aminus, km q = ∑ p ∈ C, (if p ∈ Aminus then km p else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAm]
  rw [hAp_sum, hAm_sum, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ hr0C]
  rw [← Finset.add_sum_erase C (fun p => kp p + km p) hr0C]
  have hr0_term : (if r0 ∈ Aplus then kp r0 else 0) + (if r0 ∈ Aminus then km r0 else 0) + kp r0 ≤
      kp r0 + km r0 := by
    simp only [hr0_not, ↓reduceIte, zero_add]
    split_ifs <;> omega
  have her_le : ∑ p ∈ C.erase r0,
      ((if p ∈ Aplus then kp p else 0) + (if p ∈ Aminus then km p else 0) + min (kp p) (km p)) ≤
      ∑ p ∈ C.erase r0, (kp p + km p) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hnotboth : ¬ (p ∈ Aplus ∧ p ∈ Aminus) :=
      fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj h1 h2
    by_cases h1 : p ∈ Aplus <;> by_cases h2 : p ∈ Aminus
    · exact absurd ⟨h1, h2⟩ hnotboth
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
  rw [Finset.sum_add_distrib] at her_le
  omega

private lemma disjoint_omission_in {α : Type*} [DecidableEq α]
    (C Aplus Aminus : Finset α) (kp km : α → ℕ)
    (hAp : Aplus ⊆ C) (hAm : Aminus ⊆ C) (hDisj : Disjoint Aplus Aminus)
    {r0 : α} (hr0C : r0 ∈ C) (hr0_not : r0 ∉ Aminus) :
    (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) + km r0 +
      (∑ p ∈ C.erase r0, min (kp p) (km p)) ≤ ∑ p ∈ C, (kp p + km p) := by
  have h := disjoint_omission_out C Aminus Aplus km kp hAm hAp hDisj.symm hr0C hr0_not
  have hmin_comm : ∑ p ∈ C.erase r0, min (km p) (kp p) = ∑ p ∈ C.erase r0, min (kp p) (km p) :=
    Finset.sum_congr rfl fun p _ => Nat.min_comm _ _
  have hadd_comm : ∑ p ∈ C, (km p + kp p) = ∑ p ∈ C, (kp p + km p) :=
    Finset.sum_congr rfl fun p _ => Nat.add_comm _ _
  rw [hmin_comm, hadd_comm] at h
  omega

private lemma card_le_one_of_master_zero {m e : ℕ} (h : m * (m - 1) + 2 * e ≤ 2 * m * (3 - 2 - 1)) : m ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ m := by omega
  have hmul : 2 ≤ m * (m - 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
  omega

/-- **Heavy-Anchor `[n - 4, n + 1]` Theorem (`α = 3`, `λ ≥ 3`)**:
If some core vertex of `D` has at least `3` out-leaves or at least `3` in-leaves, and `n - k ≥ 2`,
then `D` embeds in every tournament `G` on `2n - 2` vertices with minimum semidegree `≥ n - 4`. -/
theorem embeds_alpha_three_of_max_mult_ge_three {n : ℕ} (hn : 5 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hHeavy :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ r0 ∈ Cset, 3 ≤ (Lset.filter (fun l => D.Adj r0 l)).card ∨
                   3 ≤ (Lset.filter (fun l => D.Adj l r0)).card) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  change ∃ r0 ∈ Cset, 3 ≤ kp r0 ∨ 3 ≤ km r0 at hHeavy
  have hSemi3 : ∀ v : V, n - 1 - 3 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                          n - 1 - 3 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  obtain ⟨r0, hr0C, h3out | h3in⟩ := hHeavy
  · have hk3 : 3 ≤ Lset.card := by
      have hle : kp r0 ≤ Lset.card := Finset.card_le_card (Finset.filter_subset _ Lset)
      omega
    have hr0_core := (Finset.mem_filter.mp hr0C).2
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 hk3 hcore2 r0 hr0_core true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ _ _
    have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    omega
  · have hk3 : 3 ≤ Lset.card := by
      have hle : km r0 ≤ Lset.card := Finset.card_le_card (Finset.filter_subset _ Lset)
      omega
    have hr0_core := (Finset.mem_filter.mp hr0C).2
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 hk3 hcore2 r0 hr0_core false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ _ _
    have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    omega

/-- **Mixed-Parent `[n - 4, n + 1]` Theorem (`α = 3`, all `k ≥ 5`)**:
Every oriented tree `D` on `n` vertices with `k ≥ 5` leaves (`n - k ≥ 2`) that has AT LEAST ONE
mixed leaf-parent (`∃ p ∈ Cset, k+(p) ≥ 1 ∧ k-(p) ≥ 1`) embeds in EVERY tournament `G` on `2n - 2`
vertices with minimum semidegree `≥ n - 4`! -/
theorem embeds_alpha_three_of_mixed_parent {n : ℕ} (hn : 7 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk5 : 5 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hMix :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ p0 ∈ Cset, 1 ≤ (Lset.filter (fun l => D.Adj p0 l)).card ∧
                   1 ≤ (Lset.filter (fun l => D.Adj l p0)).card) :
    Embeds D G := by
  classical
  by_cases hHeavy :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ r0 ∈ Cset, 3 ≤ (Lset.filter (fun l => D.Adj r0 l)).card ∨
                   3 ≤ (Lset.filter (fun l => D.Adj l r0)).card
  · exact embeds_alpha_three_of_max_mult_ge_three (by omega) D hW hD G hV hG hSemi hcore2 hHeavy
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  change ∃ p0 ∈ Cset, 1 ≤ kp p0 ∧ 1 ≤ km p0 at hMix
  change ¬ ∃ r0 ∈ Cset, 3 ≤ kp r0 ∨ 3 ≤ km r0 at hHeavy
  push Not at hHeavy
  have hle2_p : ∀ p ∈ Cset, kp p ≤ 2 := fun p hp => by have := (hHeavy p hp).1; omega
  have hle2_m : ∀ q ∈ Cset, km q ≤ 2 := fun q hq => by have := (hHeavy q hq).2; omega
  have hSemi3 : ∀ v : V, n - 1 - 3 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                          n - 1 - 3 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  have hk5' : 5 ≤ Lset.card := hk5
  obtain ⟨p0, hp0C, hp0_out, hp0_in⟩ := hMix
  have hp0_min : 1 ≤ min (kp p0) (km p0) := Nat.le_min.mpr ⟨hp0_out, hp0_in⟩
  -- Case 2: Some r0 ∈ Cset.erase p0 has kp r0 = 2 or km r0 = 2
  by_cases hOther2 : ∃ r0 ∈ Cset.erase p0, 2 ≤ kp r0 ∨ 2 ≤ km r0
  · obtain ⟨r0, hr0_er, h2p | h2m⟩ := hOther2
    · have hr0C : r0 ∈ Cset := Finset.mem_of_mem_erase hr0_er
      have hp0_er : p0 ∈ Cset.erase r0 :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr0_er).symm, hp0C⟩
      refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
        G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ _ _
      have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hp0_le : min (kp p0) (km p0) ≤ ∑ p ∈ Cset.erase r0, min (kp p) (km p) :=
        Finset.single_le_sum (f := fun p => min (kp p) (km p)) (fun _ _ => Nat.zero_le _) hp0_er
      change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      omega
    · have hr0C : r0 ∈ Cset := Finset.mem_of_mem_erase hr0_er
      have hp0_er : p0 ∈ Cset.erase r0 :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr0_er).symm, hp0C⟩
      refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
        G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ _ _
      have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hp0_le : min (kp p0) (km p0) ≤ ∑ p ∈ Cset.erase r0, min (kp p) (km p) :=
        Finset.single_le_sum (f := fun p => min (kp p) (km p)) (fun _ _ => Nat.zero_le _) hp0_er
      change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      omega
  -- Case 3: Every p ∈ Cset.erase p0 has kp p <= 1 and km p <= 1!
  push Not at hOther2
  have h1_other_p : ∀ p ∈ Cset.erase p0, kp p ≤ 1 := fun p hp => by have := (hOther2 p hp).1; omega
  have h1_other_m : ∀ q ∈ Cset.erase p0, km q ≤ 1 := fun q hq => by have := (hOther2 q hq).2; omega
  -- Subcase 3a: kp p0 = 2 and km p0 = 2
  by_cases h22 : 2 ≤ kp p0 ∧ 2 ≤ km p0
  · have hmin2 : 2 ≤ min (kp p0) (km p0) := Nat.le_min.mpr h22
    have hex_other : ∃ r0 ∈ Cset.erase p0, 1 ≤ kp r0 ∨ 1 ≤ km r0 := by
      by_contra! h0all
      have h0sum : ∑ p ∈ Cset.erase p0, (kp p + km p) = 0 :=
        Finset.sum_eq_zero fun p hp => by have := h0all p hp; omega
      have hsplit := Finset.add_sum_erase Cset (fun p => kp p + km p) hp0C
      have hp0_p := hle2_p p0 hp0C
      have hp0_m := hle2_m p0 hp0C
      omega
    obtain ⟨r0, hr0_er, h1p | h1m⟩ := hex_other
    · have hr0C : r0 ∈ Cset := Finset.mem_of_mem_erase hr0_er
      have hp0_er : p0 ∈ Cset.erase r0 :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr0_er).symm, hp0C⟩
      refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
        G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ _ _
      have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hp0_le : min (kp p0) (km p0) ≤ ∑ p ∈ Cset.erase r0, min (kp p) (km p) :=
        Finset.single_le_sum (f := fun p => min (kp p) (km p)) (fun _ _ => Nat.zero_le _) hp0_er
      change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      omega
    · have hr0C : r0 ∈ Cset := Finset.mem_of_mem_erase hr0_er
      have hp0_er : p0 ∈ Cset.erase r0 :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr0_er).symm, hp0C⟩
      refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
        G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ _ _
      have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hp0_le : min (kp p0) (km p0) ≤ ∑ p ∈ Cset.erase r0, min (kp p) (km p) :=
        Finset.single_le_sum (f := fun p => min (kp p) (km p)) (fun _ _ => Nat.zero_le _) hp0_er
      change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      omega
  -- Subcase 3b: kp p0 = 2 and km p0 = 1
  by_cases h2p0 : 2 ≤ kp p0
  · have h1m0 : km p0 ≤ 1 := by by_contra h; exact h22 ⟨h2p0, by omega⟩
    have hall_m1 : ∀ q ∈ Cset, km q ≤ 1 := fun q hq => by
      by_cases hqp0 : q = p0
      · subst hqp0; exact h1m0
      · exact h1_other_m q (Finset.mem_erase.mpr ⟨hqp0, hq⟩)
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 p0 (Finset.mem_filter.mp hp0C).2 true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj hp0_not _ _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd2 : d < 2
    · have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hp0C (hp0_not rfl)
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp =>
              h1_other_p p (Finset.mem_erase.mpr ⟨fun heq => hp0_not rfl (heq ▸ hp), hAp hp⟩)
          _ = Aplus.card := by simp
      have hs2 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => hall_m1 q (hAm hq)
          _ = Aminus.card := by simp
      omega
  -- Subcase 3c: kp p0 = 1 and km p0 = 2
  by_cases h2m0 : 2 ≤ km p0
  · have h1p0 : kp p0 ≤ 1 := by omega
    have hall_p1 : ∀ p ∈ Cset, kp p ≤ 1 := fun p hp => by
      by_cases hpp0 : p = p0
      · subst hpp0; exact h1p0
      · exact h1_other_p p (Finset.mem_erase.mpr ⟨hpp0, hp⟩)
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 p0 (Finset.mem_filter.mp hp0C).2 false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj _ hp0_not _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd2 : d < 2
    · have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hp0C (hp0_not rfl)
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => hall_p1 p (hAp hp)
          _ = Aplus.card := by simp
      have hs2 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq =>
              h1_other_m q (Finset.mem_erase.mpr ⟨fun heq => hp0_not rfl (heq ▸ hq), hAm hq⟩)
          _ = Aminus.card := by simp
      omega
  -- Subcase 3d: kp p0 = 1 and km p0 = 1 (so ALL kp <= 1 and ALL km <= 1!)
  have hall_p1 : ∀ p ∈ Cset, kp p ≤ 1 := fun p hp => by
    by_cases hpp0 : p = p0
    · subst hpp0; omega
    · exact h1_other_p p (Finset.mem_erase.mpr ⟨hpp0, hp⟩)
  have hall_m1 : ∀ q ∈ Cset, km q ≤ 1 := fun q hq => by
    by_cases hqp0 : q = p0
    · subst hqp0; omega
    · exact h1_other_m q (Finset.mem_erase.mpr ⟨hqp0, hq⟩)
  have hex_other : ∃ r0 ∈ Cset.erase p0, 1 ≤ kp r0 ∨ 1 ≤ km r0 := by
    by_contra! h0all
    have h0sum : ∑ p ∈ Cset.erase p0, (kp p + km p) = 0 :=
      Finset.sum_eq_zero fun p hp => by have := h0all p hp; omega
    have hsplit := Finset.add_sum_erase Cset (fun p => kp p + km p) hp0C
    have hp0_p := hall_p1 p0 hp0C
    have hp0_m := hall_m1 p0 hp0C
    omega
  obtain ⟨r0, hr0_er, h1p | h1m⟩ := hex_other
  · have hr0C : r0 ∈ Cset := Finset.mem_of_mem_erase hr0_er
    have hp0_er : p0 ∈ Cset.erase r0 :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr0_er).symm, hp0C⟩
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd2 : d < 2
    · have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hp0_le : min (kp p0) (km p0) ≤ ∑ p ∈ Cset.erase r0, min (kp p) (km p) :=
        Finset.single_le_sum (f := fun p => min (kp p) (km p)) (fun _ _ => Nat.zero_le _) hp0_er
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => hall_p1 p (hAp hp)
          _ = Aplus.card := by simp
      have hs2 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => hall_m1 q (hAm hq)
          _ = Aminus.card := by simp
      omega
  · have hr0C : r0 ∈ Cset := Finset.mem_of_mem_erase hr0_er
    have hp0_er : p0 ∈ Cset.erase r0 :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr0_er).symm, hp0C⟩
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd2 : d < 2
    · have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hp0_le : min (kp p0) (km p0) ≤ ∑ p ∈ Cset.erase r0, min (kp p) (km p) :=
        Finset.single_le_sum (f := fun p => min (kp p) (km p)) (fun _ _ => Nat.zero_le _) hp0_er
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => hall_p1 p (hAp hp)
          _ = Aplus.card := by simp
      have hs2 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => hall_m1 q (hAm hq)
          _ = Aminus.card := by simp
      omega

/-- **Repeated-Parent `[n - 4, n + 1]` Theorem (`α = 3`, all `k ≥ 6`, `λ ≥ 2`)**:
Every oriented tree `D` on `n` vertices with `k ≥ 6` leaves (`n - k ≥ 2`) that has AT LEAST ONE
repeated signed leaf-parent (`∃ p ∈ Cset, 2 ≤ k+(p) ∨ 2 ≤ k-(p)`) embeds in EVERY tournament `G`
on `2n - 2` vertices with minimum semidegree `≥ n - 4`! -/
theorem embeds_alpha_three_of_repeated_parent_ge_six {n : ℕ} (hn : 8 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk6 : 6 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hRep :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ r0 ∈ Cset, 2 ≤ (Lset.filter (fun l => D.Adj r0 l)).card ∨
                   2 ≤ (Lset.filter (fun l => D.Adj l r0)).card) :
    Embeds D G := by
  classical
  by_cases hHeavy :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ r0 ∈ Cset, 3 ≤ (Lset.filter (fun l => D.Adj r0 l)).card ∨
                   3 ≤ (Lset.filter (fun l => D.Adj l r0)).card
  · exact embeds_alpha_three_of_max_mult_ge_three (by omega) D hW hD G hV hG hSemi hcore2 hHeavy
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  change ∃ r0 ∈ Cset, 2 ≤ kp r0 ∨ 2 ≤ km r0 at hRep
  change ¬ ∃ r0 ∈ Cset, 3 ≤ kp r0 ∨ 3 ≤ km r0 at hHeavy
  push Not at hHeavy
  have hle2_p : ∀ p ∈ Cset, kp p ≤ 2 := fun p hp => by have := (hHeavy p hp).1; omega
  have hle2_m : ∀ q ∈ Cset, km q ≤ 2 := fun q hq => by have := (hHeavy q hq).2; omega
  have hSemi3 : ∀ v : V, n - 1 - 3 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                          n - 1 - 3 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  have hk6' : 6 ≤ Lset.card := hk6
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  have pin_out : ∀ r0 ∈ Cset, 2 ≤ kp r0 →
      (7 ≤ Lset.card ∨ (∑ p ∈ Cset, kp p) ≤ 3 ∨ (∀ q ∈ Cset, km q ≤ 1)) → Embeds D G := by
    intro r0 hr0C hr0_2 hextra
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd2 : d < 2
    · have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1_2 : ∑ p ∈ Aplus, kp p ≤ 2 * Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 2 := Finset.sum_le_sum fun p hp => hle2_p p (hAp hp)
          _ = Aplus.card * 2 := by simp
          _ = 2 * Aplus.card := Nat.mul_comm _ _
      have hs2_2 : ∑ q ∈ Aminus, km q ≤ 2 * Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 2 := Finset.sum_le_sum fun q hq => hle2_m q (hAm hq)
          _ = Aminus.card * 2 := by simp
          _ = 2 * Aminus.card := Nat.mul_comm _ _
      rcases hextra with hk7 | hkp3 | hkm1
      · omega
      · have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
        have hs1_rem : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset.erase r0, kp p :=
          Finset.sum_le_sum_of_subset hAp_er
        have her_eq := Finset.add_sum_erase Cset kp hr0C
        omega
      · have hs2_1 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
          calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => hkm1 q (hAm hq)
            _ = Aminus.card := by simp
        omega
  have pin_in : ∀ r0 ∈ Cset, 2 ≤ km r0 →
      (7 ≤ Lset.card ∨ (∑ q ∈ Cset, km q) ≤ 3 ∨ (∀ p ∈ Cset, kp p ≤ 1)) → Embeds D G := by
    intro r0 hr0C hr0_2 hextra
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd2 : d < 2
    · have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1_2 : ∑ p ∈ Aplus, kp p ≤ 2 * Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 2 := Finset.sum_le_sum fun p hp => hle2_p p (hAp hp)
          _ = Aplus.card * 2 := by simp
          _ = 2 * Aplus.card := Nat.mul_comm _ _
      have hs2_2 : ∑ q ∈ Aminus, km q ≤ 2 * Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 2 := Finset.sum_le_sum fun q hq => hle2_m q (hAm hq)
          _ = Aminus.card * 2 := by simp
          _ = 2 * Aminus.card := Nat.mul_comm _ _
      rcases hextra with hk7 | hkm3 | hkp1
      · omega
      · have hAm_er : Aminus ⊆ Cset.erase r0 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAm hx⟩
        have hs2_rem : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset.erase r0, km q :=
          Finset.sum_le_sum_of_subset hAm_er
        have her_eq := Finset.add_sum_erase Cset km hr0C
        omega
      · have hs1_1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
          calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => hkp1 p (hAp hp)
            _ = Aplus.card := by simp
        omega
  -- Dispatch by minority repinning!
  by_cases hk7 : 7 ≤ Lset.card
  · obtain ⟨r0, hr0C, h2p | h2m⟩ := hRep
    · exact pin_out r0 hr0C h2p (Or.inl hk7)
    · exact pin_in r0 hr0C h2m (Or.inl hk7)
  · have hkeq6 : Lset.card = 6 := by omega
    by_cases hex_p2 : ∃ r0 ∈ Cset, 2 ≤ kp r0
    · obtain ⟨r_out, hroC, hro2⟩ := hex_p2
      by_cases hkp3 : (∑ p ∈ Cset, kp p) ≤ 3
      · exact pin_out r_out hroC hro2 (Or.inr (Or.inl hkp3))
      · have hkm_le2 : (∑ q ∈ Cset, km q) ≤ 3 := by omega
        by_cases hex_m2 : ∃ r1 ∈ Cset, 2 ≤ km r1
        · obtain ⟨r_in, hriC, hri2⟩ := hex_m2
          exact pin_in r_in hriC hri2 (Or.inr (Or.inl hkm_le2))
        · push Not at hex_m2
          exact pin_out r_out hroC hro2 (Or.inr (Or.inr fun q hq => by have := hex_m2 q hq; omega))
    · push Not at hex_p2
      obtain ⟨r0, hr0C, h2p | h2m⟩ := hRep
      · exact absurd h2p (not_le_of_gt (hex_p2 r0 hr0C))
      · exact pin_in r0 hr0C h2m (Or.inr (Or.inr fun p hp => by have := hex_p2 p hp; omega))

private lemma card_le_three_of_master_one {m e : ℕ}
    (h : m * (m - 1) + 2 * e ≤ 2 * m * (3 - 1 - 1)) : m ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ m := by omega
  have hmul : 3 * m ≤ m * (m - 1) := by
    calc 3 * m = m * 3 := Nat.mul_comm 3 m
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  omega

/-- **Singleton-Parents `[n - 4, n + 1]` Theorem (`α = 3`, `kp(p) ≤ 1 ∧ km(p) ≤ 1`)**:
Suppose every core vertex of `D` has at most `1` out-leaf and at most `1` in-leaf (`kp ≤ 1, km ≤ 1`),
`k ≥ 5`, `n - k ≥ 2`, and EITHER:
  1. `7 ≤ k` (unconditional for ALL `(k+, k-)`!), OR
  2. `k+ ≤ 1 ∨ k- ≤ 1` (for all `k ≥ 5`), OR
  3. `6 ≤ k ∧ (k+ ≤ 2 ∨ k- ≤ 2)`.
Then `D` embeds in every tournament `G` on `2n - 2` vertices with minimum semidegree `≥ n - 4`! -/
theorem embeds_alpha_three_of_singleton_parents {n : ℕ} (hn : 7 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk5 : 5 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hSing :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card ≤ 1 ∧
                  (Lset.filter (fun l => D.Adj l p)).card ≤ 1)
    (hCond :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      7 ≤ Lset.card ∨
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) ≤ 1 ∨
      (∑ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card) ≤ 1 ∨
      (6 ≤ Lset.card ∧ ((∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) ≤ 2 ∨
                        (∑ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card) ≤ 2))) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  change ∀ p ∈ Cset, kp p ≤ 1 ∧ km p ≤ 1 at hSing
  change 7 ≤ Lset.card ∨ (∑ p ∈ Cset, kp p) ≤ 1 ∨ (∑ q ∈ Cset, km q) ≤ 1 ∨
    (6 ≤ Lset.card ∧ ((∑ p ∈ Cset, kp p) ≤ 2 ∨ (∑ q ∈ Cset, km q) ≤ 2)) at hCond
  have hk5' : 5 ≤ Lset.card := hk5
  have hSemi3 : ∀ v : V, n - 1 - 3 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                          n - 1 - 3 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  have hex_pos : ∀ f : W → ℕ, 1 ≤ ∑ p ∈ Cset, f p → ∃ r0 ∈ Cset, 1 ≤ f r0 := by
    intro f hf
    by_contra! h0
    have hsum0 : ∑ p ∈ Cset, f p = 0 := Finset.sum_eq_zero fun p hp => by have := h0 p hp; omega
    omega
  have pin_out_sing : ∀ r0 ∈ Cset, 1 ≤ kp r0 →
      min 3 ((∑ p ∈ Cset, kp p) - 1) + min 3 (∑ q ∈ Cset, km q) < Lset.card - 1 →
      Embeds D G := by
    intro r0 hr0C hr0_1 hlt1
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd0 : d = 0
    · subst hd0
      have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      omega
    by_cases hd1 : d = 1
    · subst hd1
      have hAp3 : Aplus.card ≤ 3 := card_le_three_of_master_one hMAp
      have hAm3 : Aminus.card ≤ 3 := card_le_three_of_master_one hMAm
      have hs1_c : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => (hSing p (hAp hp)).1
          _ = Aplus.card := by simp
      have hs2_c : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => (hSing q (hAm hq)).2
          _ = Aminus.card := by simp
      have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
      have hs1_rem : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset.erase r0, kp p :=
        Finset.sum_le_sum_of_subset hAp_er
      have her_eq := Finset.add_sum_erase Cset kp hr0C
      have hs2_all : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset, km q :=
        Finset.sum_le_sum_of_subset hAm
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1_c : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => (hSing p (hAp hp)).1
          _ = Aplus.card := by simp
      have hs2_c : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => (hSing q (hAm hq)).2
          _ = Aminus.card := by simp
      omega
  have pin_in_sing : ∀ r0 ∈ Cset, 1 ≤ km r0 →
      min 3 (∑ p ∈ Cset, kp p) + min 3 ((∑ q ∈ Cset, km q) - 1) < Lset.card - 1 →
      Embeds D G := by
    intro r0 hr0C hr0_1 hlt1
    refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
      G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ hMAp hMAm
    change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd0 : d = 0
    · subst hd0
      have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      omega
    by_cases hd1 : d = 1
    · subst hd1
      have hAp3 : Aplus.card ≤ 3 := card_le_three_of_master_one hMAp
      have hAm3 : Aminus.card ≤ 3 := card_le_three_of_master_one hMAm
      have hs1_c : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => (hSing p (hAp hp)).1
          _ = Aplus.card := by simp
      have hs2_c : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => (hSing q (hAm hq)).2
          _ = Aminus.card := by simp
      have hAm_er : Aminus ⊆ Cset.erase r0 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAm hx⟩
      have hs2_rem : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset.erase r0, km q :=
        Finset.sum_le_sum_of_subset hAm_er
      have her_eq := Finset.add_sum_erase Cset km hr0C
      have hs1_all : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset, kp p :=
        Finset.sum_le_sum_of_subset hAp
      omega
    · have hdeq2 : d = 2 := by omega
      subst hdeq2
      have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
      have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
      have hs1_c : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
        calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => (hSing p (hAp hp)).1
          _ = Aplus.card := by simp
      have hs2_c : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => (hSing q (hAm hq)).2
          _ = Aminus.card := by simp
      omega
  -- Dispatch by minority leaf-orientation side!
  by_cases hkp0 : (∑ p ∈ Cset, kp p) = 0
  · obtain ⟨r0, hr0C, hr0_1⟩ := hex_pos km (by omega)
    exact pin_in_sing r0 hr0C hr0_1 (by omega)
  by_cases hkm0 : (∑ q ∈ Cset, km q) = 0
  · obtain ⟨r0, hr0C, hr0_1⟩ := hex_pos kp (by omega)
    exact pin_out_sing r0 hr0C hr0_1 (by omega)
  obtain ⟨r_out, hroC, hro1⟩ := hex_pos kp (by omega)
  obtain ⟨r_in, hriC, hri1⟩ := hex_pos km (by omega)
  by_cases hle : (∑ p ∈ Cset, kp p) ≤ (∑ q ∈ Cset, km q)
  · exact pin_out_sing r_out hroC hro1 (by omega)
  · exact pin_in_sing r_in hriC hri1 (by omega)

/-- **Unconditional `k ≥ 7` `[n - 4, n + 1]` Band Theorem (`α = 3`)**:
Every oriented tree `D` on `n ≥ 9` vertices with `k ≥ 7` leaves (`n - k ≥ 2`) embeds in EVERY
tournament `G` on `2n - 2` vertices with minimum semidegree `≥ n - 4`! -/
theorem embeds_band_alpha_three_of_leaves_ge_seven {n : ℕ} (hn : 9 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk7 : 7 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  classical
  by_cases hMixed :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ p0 ∈ Cset, 1 ≤ (Lset.filter (fun l => D.Adj p0 l)).card ∧
                   1 ≤ (Lset.filter (fun l => D.Adj l p0)).card
  · exact embeds_alpha_three_of_mixed_parent (by omega) D hW hD G hV hG hSemi (by omega) hcore2 hMixed
  by_cases hRep :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∃ r0 ∈ Cset, 2 ≤ (Lset.filter (fun l => D.Adj r0 l)).card ∨
                   2 ≤ (Lset.filter (fun l => D.Adj l r0)).card
  · exact embeds_alpha_three_of_repeated_parent_ge_six (by omega) D hW hD G hV hG hSemi (by omega) hcore2 hRep
  refine embeds_alpha_three_of_singleton_parents (by omega) D hW hD G hV hG hSemi (by omega) hcore2 ?_ (Or.inl hk7)
  dsimp only at hRep ⊢
  push Not at hRep
  intro p hp
  obtain ⟨h1, h2⟩ := hRep p hp
  exact ⟨by omega, by omega⟩

/-- **Unconditional `n ≥ 15` Open-Core `[n - 4, n + 1]` Band Theorem**:
For all `n ≥ 15`, every oriented tree `D` on `n` vertices satisfying `n + 4 ≤ 3 * k` and `n - k ≥ 2`
embeds in EVERY tournament `G` on `2n - 2` vertices whose out-degrees all lie in `[n - 4, n + 1]`! -/
theorem embeds_open_core_alpha_three_ge_fifteen {n : ℕ} (hn : 15 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (h3k : n + 4 ≤ 3 * (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hBand : ∀ x : V, n ≤ (Finset.univ.filter (G.Adj x)).card + 4 ∧
                      (Finset.univ.filter (G.Adj x)).card ≤ n + 1) :
    Embeds D G := by
  classical
  have hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                        n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v
    have hb := hBand v
    have hsum := degree_sum_finset hG Finset.univ v (Finset.mem_univ v)
    simp only [Finset.card_univ, hV] at hsum
    change (Finset.univ.filter (G.Adj v)).card +
        (Finset.univ.filter (fun u => G.Adj u v)).card = 2 * n - 2 - 1 at hsum
    omega
  exact embeds_band_alpha_three_of_leaves_ge_seven (by omega) D hW hD G hV hG hSemi (by omega) hcore2

-- ============================================================================
-- SECTION 3: Complete IH-Free `[n - 4, n + 1]` Band Theorem (`α = 3`, all `n ≥ 7`)
-- ============================================================================

private lemma card_le_one_of_all_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.card ≤ 1 := by
  by_contra hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have her : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp her
  exact Finset.ne_of_mem_erase hb (h b (Finset.mem_of_mem_erase hb) a ha)

private lemma eq_of_subset_of_card_ge {α : Type*} [DecidableEq α] {s t : Finset α}
    (hsub : s ⊆ t) (hcard : t.card ≤ s.card) : s = t := by
  ext x
  refine ⟨fun hx => hsub hx, fun hx => ?_⟩
  by_contra hxns
  have hpos : 0 < (t \ s).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxns⟩⟩
  rw [Finset.card_sdiff_of_subset hsub] at hpos
  omega

private lemma exists_ne_of_two_le_card {α : Type*} [DecidableEq α] {s : Finset α}
    (h : 2 ≤ s.card) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have her : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp her
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

private lemma leaf_ext_candidates_ge_two {m' d : ℕ} (hm' : 1 ≤ m') (hmd : m' + 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                     d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card)
    (img : Finset V) (himg : img.card = m') (vp : V) (hvp : vp ∈ img) (isOut : Bool) :
    ∃ cand : Finset V, 2 ≤ cand.card ∧
      ∀ z ∈ cand, z ∉ img ∧
        (isOut = true → G.Adj vp z) ∧ (isOut = false → G.Adj z vp) := by
  by_cases ho : isOut = true
  · refine ⟨(Finset.univ.filter (fun u : V => G.Adj vp u)) \ img, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun u : V => G.Adj vp u)) \ (img.erase vp) ⊆
          (Finset.univ.filter (fun u : V => G.Adj vp u)) \ img := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hu ⊢
        refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
        intro heq; exact hirr u (heq ▸ hu.1)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.le_card_sdiff (img.erase vp)
        (Finset.univ.filter (fun u : V => G.Adj vp u))
      have hc3 : (img.erase vp).card = m' - 1 := by
        rw [Finset.card_erase_of_mem hvp, himg]
      have hd_le := (hdeg vp).1
      omega
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨hz.2, fun _ => hz.1, fun hf => by rw [ho] at hf; cases hf⟩
  · refine ⟨(Finset.univ.filter (fun u : V => G.Adj u vp)) \ img, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun u : V => G.Adj u vp)) \ (img.erase vp) ⊆
          (Finset.univ.filter (fun u : V => G.Adj u vp)) \ img := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hu ⊢
        refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
        intro heq; exact hirr u (heq ▸ hu.1)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.le_card_sdiff (img.erase vp)
        (Finset.univ.filter (fun u : V => G.Adj u vp))
      have hc3 : (img.erase vp).card = m' - 1 := by
        rw [Finset.card_erase_of_mem hvp, himg]
      have hd_le := (hdeg vp).2
      omega
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨hz.2, fun ht => absurd ht ho, fun _ => hz.1⟩

private lemma leaf_ext_digraph_cand_ge_two {W : Type} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {l p : W} (hTlp : T.Adj l p)
    {m' d : ℕ} (hm' : 1 ≤ m') (hmd : m' + 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                     d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card)
    (img : Finset V) (himg : img.card = m') (vp : V) (hvp : vp ∈ img) :
    ∃ cand : Finset V, 2 ≤ cand.card ∧
      ∀ z ∈ cand, z ∉ img ∧
        (D.Adj p l → G.Adj vp z) ∧ (D.Adj l p → G.Adj z vp) := by
  rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
  · obtain ⟨cand, hc2, hcmem⟩ :=
      leaf_ext_candidates_ge_two hm' hmd G hirr hdeg img himg vp hvp true
    refine ⟨cand, hc2, fun z hz => ?_⟩
    obtain ⟨hni, hout, _⟩ := hcmem z hz
    exact ⟨hni, fun _ => hout rfl, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
  · obtain ⟨cand, hc2, hcmem⟩ :=
      leaf_ext_candidates_ge_two hm' hmd G hirr hdeg img himg vp hvp false
    refine ⟨cand, hc2, fun z hz => ?_⟩
    obtain ⟨hni, _, hin⟩ := hcmem z hz
    exact ⟨hni, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hin rfl⟩

private lemma pick_from_cand_avoid_one {V : Type} [DecidableEq V]
    {cand bad : Finset V} (hc : 2 ≤ cand.card) (hb : bad.card ≤ 1) :
    ∃ z ∈ cand, z ∉ bad := by
  have hpos : 0 < (cand \ bad).card := by
    have := Finset.le_card_sdiff bad cand
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact ⟨z, (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩

private lemma exists_core_embedding_pinned_avoid_pair :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r p1 q1 : W), p1 ≠ q1 → p1 ≠ r → q1 ≠ r →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (BadPair : V → V → Prop),
            (∀ u v1 v2 : V, BadPair u v1 → BadPair u v2 → v1 = v2) →
            (∀ u1 u2 v : V, BadPair u1 v → BadPair u2 v → u1 = u2) →
            ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧
              ¬ BadPair (f p1) (f q1) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r p1 q1 hp1q1 hp1r hq1r V _ _ G _ hirr d hmd hdeg
      BadPair hBad1 hBad2 v0
    classical
    by_cases hm' : m' = 0
    · subst hm'
      have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨p1, r, hp1r⟩
      omega
    · obtain ⟨T, hT, hO⟩ := hD
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      have hex_step : ∃ (f' : D' →g G) (z : V),
          Function.Injective f' ∧ f' ⟨r, hrS⟩ = v0 ∧
          z ∉ Finset.univ.image f' ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) ∧
          ¬ BadPair (if hp1 : p1 = l then z else f' ⟨p1, hp1⟩)
                    (if hq1 : q1 = l then z else f' ⟨q1, hq1⟩) := by
        by_cases hp1l : p1 = l
        · have hq1l : q1 ≠ l := fun h => hp1q1 (hp1l.trans h.symm)
          obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
            ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
          let img : Finset V := Finset.univ.image f'
          have himg : img.card = m' := by
            rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
          have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
          obtain ⟨cand, hc2, hcmem⟩ :=
            leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
          let bad : Finset V := Finset.univ.filter (fun u : V => BadPair u (f' ⟨q1, hq1l⟩))
          have hbad : bad.card ≤ 1 := card_le_one_of_all_eq bad fun a ha b hb =>
            hBad2 a b _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          obtain ⟨z, hzc, hznb⟩ := pick_from_cand_avoid_one hc2 hbad
          obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
          refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
          simp only [hp1l, hq1l, ↓reduceDIte]
          exact fun hb => hznb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb⟩)
        · by_cases hq1l : q1 = l
          · obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
              ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
            let img : Finset V := Finset.univ.image f'
            have himg : img.card = m' := by
              rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
            have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
            obtain ⟨cand, hc2, hcmem⟩ :=
              leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
            let bad : Finset V := Finset.univ.filter (fun u : V => BadPair (f' ⟨p1, hp1l⟩) u)
            have hbad : bad.card ≤ 1 := card_le_one_of_all_eq bad fun a ha b hb =>
              hBad1 _ a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            obtain ⟨z, hzc, hznb⟩ := pick_from_cand_avoid_one hc2 hbad
            obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
            refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
            simp only [hp1l, hq1l, ↓reduceDIte]
            exact fun hb => hznb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb⟩)
          · obtain ⟨f', hf'_inj, hf'_r, hf'_nbad⟩ := ih (by omega) D' hcardS
              ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ ⟨p1, hp1l⟩ ⟨q1, hq1l⟩
              (fun h => hp1q1 (congrArg Subtype.val h))
              (fun h => hp1r (congrArg Subtype.val h))
              (fun h => hq1r (congrArg Subtype.val h))
              G hirr d (by omega) hdeg BadPair hBad1 hBad2 v0
            let img : Finset V := Finset.univ.image f'
            have himg : img.card = m' := by
              rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
            have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
            obtain ⟨cand, hc2, hcmem⟩ :=
              leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
            obtain ⟨z, hzc⟩ := Finset.card_pos.mp (by omega : 0 < cand.card)
            obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
            refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
            simp only [hp1l, hq1l, ↓reduceDIte]
            exact hf'_nbad
      obtain ⟨f', z, hf'_inj, hf'_r, hz_not, hz_out, hz_in, hnb⟩ := hex_step
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_, hnb⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

private lemma exists_core_embedding_pinned_avoid_triple :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r u1 u2 u3 : W),
          u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 → u1 ≠ r → u2 ≠ r → u3 ≠ r →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (BadTriple : V → V → V → Prop),
            (∀ x y z1 z2 : V, BadTriple x y z1 → BadTriple x y z2 → z1 = z2) →
            (∀ x y1 y2 z : V, BadTriple x y1 z → BadTriple x y2 z → y1 = y2) →
            (∀ x1 x2 y z : V, BadTriple x1 y z → BadTriple x2 y z → x1 = x2) →
            ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧
              ¬ BadTriple (f u1) (f u2) (f u3) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r u1 u2 u3 hu12 hu13 hu23 hu1r hu2r hu3r V _ _ G _ hirr d hmd hdeg
      BadTriple hBad3 hBad2 hBad1 v0
    classical
    by_cases hm' : m' = 0
    · subst hm'
      have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u1, r, hu1r⟩
      omega
    · obtain ⟨T, hT, hO⟩ := hD
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      have hex_step : ∃ (f' : D' →g G) (z : V),
          Function.Injective f' ∧ f' ⟨r, hrS⟩ = v0 ∧
          z ∉ Finset.univ.image f' ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) ∧
          ¬ BadTriple (if hu1 : u1 = l then z else f' ⟨u1, hu1⟩)
                      (if hu2 : u2 = l then z else f' ⟨u2, hu2⟩)
                      (if hu3 : u3 = l then z else f' ⟨u3, hu3⟩) := by
        by_cases hu1l : u1 = l
        · have hu2l : u2 ≠ l := fun h => hu12 (hu1l.trans h.symm)
          have hu3l : u3 ≠ l := fun h => hu13 (hu1l.trans h.symm)
          obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
            ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
          let img : Finset V := Finset.univ.image f'
          have himg : img.card = m' := by
            rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
          have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
          obtain ⟨cand, hc2, hcmem⟩ :=
            leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
          let bad : Finset V := Finset.univ.filter (fun u : V =>
            BadTriple u (f' ⟨u2, hu2l⟩) (f' ⟨u3, hu3l⟩))
          have hbad : bad.card ≤ 1 := card_le_one_of_all_eq bad fun a ha b hb =>
            hBad1 a b _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          obtain ⟨z, hzc, hznb⟩ := pick_from_cand_avoid_one hc2 hbad
          obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
          refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
          simp only [hu1l, hu2l, hu3l, ↓reduceDIte]
          exact fun hb => hznb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb⟩)
        · by_cases hu2l : u2 = l
          · have hu3l : u3 ≠ l := fun h => hu23 (hu2l.trans h.symm)
            obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
              ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
            let img : Finset V := Finset.univ.image f'
            have himg : img.card = m' := by
              rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
            have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
            obtain ⟨cand, hc2, hcmem⟩ :=
              leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
            let bad : Finset V := Finset.univ.filter (fun u : V =>
              BadTriple (f' ⟨u1, hu1l⟩) u (f' ⟨u3, hu3l⟩))
            have hbad : bad.card ≤ 1 := card_le_one_of_all_eq bad fun a ha b hb =>
              hBad2 _ a b _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            obtain ⟨z, hzc, hznb⟩ := pick_from_cand_avoid_one hc2 hbad
            obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
            refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
            simp only [hu1l, hu2l, hu3l, ↓reduceDIte]
            exact fun hb => hznb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb⟩)
          · by_cases hu3l : u3 = l
            · obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
                ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
              let img : Finset V := Finset.univ.image f'
              have himg : img.card = m' := by
                rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
              have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
              obtain ⟨cand, hc2, hcmem⟩ :=
                leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
              let bad : Finset V := Finset.univ.filter (fun u : V =>
                BadTriple (f' ⟨u1, hu1l⟩) (f' ⟨u2, hu2l⟩) u)
              have hbad : bad.card ≤ 1 := card_le_one_of_all_eq bad fun a ha b hb =>
                hBad3 _ _ a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
              obtain ⟨z, hzc, hznb⟩ := pick_from_cand_avoid_one hc2 hbad
              obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
              refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
              simp only [hu1l, hu2l, hu3l, ↓reduceDIte]
              exact fun hb => hznb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb⟩)
            · obtain ⟨f', hf'_inj, hf'_r, hf'_nbad⟩ := ih (by omega) D' hcardS
                ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ ⟨u1, hu1l⟩ ⟨u2, hu2l⟩ ⟨u3, hu3l⟩
                (fun h => hu12 (congrArg Subtype.val h))
                (fun h => hu13 (congrArg Subtype.val h))
                (fun h => hu23 (congrArg Subtype.val h))
                (fun h => hu1r (congrArg Subtype.val h))
                (fun h => hu2r (congrArg Subtype.val h))
                (fun h => hu3r (congrArg Subtype.val h))
                G hirr d (by omega) hdeg BadTriple hBad3 hBad2 hBad1 v0
              let img : Finset V := Finset.univ.image f'
              have himg : img.card = m' := by
                rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
              have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
              obtain ⟨cand, hc2, hcmem⟩ :=
                leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
              obtain ⟨z, hzc⟩ := Finset.card_pos.mp (by omega : 0 < cand.card)
              obtain ⟨hzni, hzout, hzin⟩ := hcmem z hzc
              refine ⟨f', z, hf'_inj, hf'_r, hzni, hzout, hzin, ?_⟩
              simp only [hu1l, hu2l, hu3l, ↓reduceDIte]
              exact hf'_nbad
      obtain ⟨f', z, hf'_inj, hf'_r, hz_not, hz_out, hz_in, hnb⟩ := hex_step
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_, hnb⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

set_option maxHeartbeats 1600000 in
private lemma embeds_alpha_three_k5_four_one {n : ℕ} (hn : 7 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk5 : (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card = 5)
    (r0 p1 q1 : W)
    (hr0C : r0 ∈ Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1))
    (hp1C : p1 ∈ Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1))
    (hq1C : q1 ∈ Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1))
    (hp1q1 : p1 ≠ q1) (hp1r0 : p1 ≠ r0) (hq1r0 : q1 ≠ r0)
    (hkp_p1 : ((Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).filter
      (fun l => D.Adj p1 l)).card ≤ 2)
    (hkm_q1 : ((Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).filter
      (fun l => D.Adj l q1)).card ≤ 1)
    (hOut_supp : ∀ p ∈ Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1),
      p ≠ r0 → p ≠ p1 →
      ((Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).filter
        (fun l => D.Adj p l)).card = 0)
    (hIn_supp : ∀ q ∈ Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1),
      q ≠ q1 →
      ((Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).filter
        (fun l => D.Adj l q)).card = 0) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : m + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hk5' : Lset.card = 5 := hk5
  have hr0C' : r0 ∈ Cset := hr0C
  have hp1C' : p1 ∈ Cset := hp1C
  have hq1C' : q1 ∈ Cset := hq1C
  have hm_ge3 : 3 ≤ m := by
    have hpq_sub : ({p1, q1} : Finset W) ⊆ Cset.erase r0 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hp1r0, hp1C'⟩
      · exact Finset.mem_erase.mpr ⟨hq1r0, hq1C'⟩
    have hc2 := Finset.card_le_card hpq_sub
    rw [Finset.card_pair hp1q1, Finset.card_erase_of_mem hr0C'] at hc2
    change 3 ≤ Cset.card
    omega
  have hr0_deg : T.degree r0 ≠ 1 := (hC_iff r0).mp hr0C
  have hp1_deg : T.degree p1 ≠ 1 := (hC_iff p1).mp hp1C
  have hq1_deg : T.degree q1 ≠ 1 := (hC_iff q1).mp hq1C
  let Csub := ({w : W | T.degree w ≠ 1} : Set W)
  have hc_ne : Nonempty Csub := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph Csub := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce Csub, hTc, fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card Csub = m := Fintype.card_of_subtype Cset (fun w => hC_iff w)
  obtain ⟨v0, hv0_out⟩ := exists_outDeg_ge_n_sub_one (by omega) G hV hG
  let r0_sub : Csub := ⟨r0, hr0_deg⟩
  let p1_sub : Csub := ⟨p1, hp1_deg⟩
  let q1_sub : Csub := ⟨q1, hq1_deg⟩
  let BadPair : V → V → Prop := fun x y =>
    G.Adj x y ∧ ∀ w : V, w ≠ x → w ≠ y → (G.Adj x w ↔ G.Adj w y)
  have hBad1 : ∀ x y1 y2 : V, BadPair x y1 → BadPair x y2 → y1 = y2 := by
    intro x y1 y2 hy1 hy2
    by_contra hy12
    have h1 : G.Adj y2 y1 :=
      (hy1.2 y2 (ne_of_adj_tourn hG hy2.1).symm (Ne.symm hy12)).mp hy2.1
    have h2 : G.Adj y1 y2 :=
      (hy2.2 y1 (ne_of_adj_tourn hG hy1.1).symm hy12).mp hy1.1
    exact not_adj_rev_tourn hG h1 h2
  have hBad2 : ∀ x1 x2 y : V, BadPair x1 y → BadPair x2 y → x1 = x2 := by
    intro x1 x2 y hx1 hx2
    by_contra hx12
    have h1 : G.Adj x1 x2 :=
      (hx1.2 x2 (Ne.symm hx12) (ne_of_adj_tourn hG hx2.1)).mpr hx2.1
    have h2 : G.Adj x2 x1 :=
      (hx2.2 x1 hx12 (ne_of_adj_tourn hG hx1.1)).mpr hx1.1
    exact not_adj_rev_tourn hG h1 h2
  obtain ⟨f, hf_inj, hf_r0, hNotBad⟩ := exists_core_embedding_pinned_avoid_pair
    m (by omega) Dc hcard_core hDc r0_sub p1_sub q1_sub
    (fun h => hp1q1 (congrArg Subtype.val h))
    (fun h => hp1r0 (congrArg Subtype.val h))
    (fun h => hq1r0 (congrArg Subtype.val h))
    G hG.1 (n - 4) (by omega) hSemi BadPair hBad1 hBad2 v0
  let fc : Csub → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = Lset.card :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  have hsplit_out : ∀ p : Csub,
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : Csub,
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : Csub,
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le : S.card ≤ 5 := by
      have := Finset.card_le_univ S; rw [hLsub_card, hk5'] at this; exact this
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_lt : U_S.card < S.card := by rwa [hUS_eq]
    have hchoices_lb : ∀ l : Lsub, 2 ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    obtain ⟨l0, hl0S⟩ := hSne
    have hUS_ge2 : 2 ≤ U_S.card := by
      have hsub0 : choices l0 ⊆ U_S := by
        rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hl0S
      have := hchoices_lb l0
      have := Finset.card_le_card hsub0
      omega
    -- No out-leaf in S can have parent r0!
    have hno_r0 : ∀ l ∈ S, isOut l → (parent l).val ≠ r0 := by
      intro l hlS hlOut heq
      have hpar_eq : parent l = r0_sub := Subtype.ext heq
      have hfc_eq : fc r0_sub = v0 := hf_r0
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_eq] at h1 h2
      have hch_eq : (choices l).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlOut, ↓reduceIte, hpar_eq, hfc_eq]
      have hsub_l : choices l ⊆ U_S := by
        rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hlS
      have := Finset.card_le_card hsub_l
      omega
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    -- Every leaf in Splus has parent p1, and every leaf in Sminus has parent q1!
    have hSp_par : ∀ l ∈ Splus, parent l = p1_sub := by
      intro l hlSp
      have hlS : l ∈ S := (Finset.mem_filter.mp hlSp).1
      have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
      have hpC : (parent l).val ∈ Cset := (hC_iff (parent l).val).mpr (parent l).property
      have hl_mem : l.val ∈ Lset.filter (fun z => D.Adj (parent l).val z) :=
        Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      have hpos : 0 < (Lset.filter (fun z => D.Adj (parent l).val z)).card :=
        Finset.card_pos.mpr ⟨l.val, hl_mem⟩
      by_contra hne
      have hne_val : (parent l).val ≠ p1 := fun h => hne (Subtype.ext h)
      have h0 := hOut_supp (parent l).val hpC (hno_r0 l hlS hlOut) hne_val
      change (Lset.filter (fun z => D.Adj (parent l).val z)).card = 0 at h0
      omega
    have hSm_par : ∀ l ∈ Sminus, parent l = q1_sub := by
      intro l hlSm
      have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
      have hlIn : D.Adj l.val (parent l).val := by
        rcases adj_or_rev_orient hO (hparent l) with h1 | h2
        · exact h1
        · exact absurd h2 hlNout
      have hpC : (parent l).val ∈ Cset := (hC_iff (parent l).val).mpr (parent l).property
      have hl_mem : l.val ∈ Lset.filter (fun z => D.Adj z (parent l).val) :=
        Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      have hpos : 0 < (Lset.filter (fun z => D.Adj z (parent l).val)).card :=
        Finset.card_pos.mpr ⟨l.val, hl_mem⟩
      by_contra hne
      have hne_val : (parent l).val ≠ q1 := fun h => hne (Subtype.ext h)
      have h0 := hIn_supp (parent l).val hpC hne_val
      change (Lset.filter (fun z => D.Adj z (parent l).val)).card = 0 at h0
      omega
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le2 : Splus.card ≤ 2 := by
      rw [← Finset.card_map embL]
      have hsub : Splus.map embL ⊆ Lset.filter (fun z => D.Adj p1 z) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        have hpeq : (parent l).val = p1 := congrArg Subtype.val (hSp_par l hlSp)
        exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hpeq ▸ hlOut⟩
      exact (Finset.card_le_card hsub).trans hkp_p1
    have hSm_le1 : Sminus.card ≤ 1 := by
      rw [← Finset.card_map embL]
      have hsub : Sminus.map embL ⊆ Lset.filter (fun z => D.Adj z q1) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        have hqeq : (parent l).val = q1 := congrArg Subtype.val (hSm_par l hlSm)
        exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hqeq ▸ hlIn⟩
      exact (Finset.card_le_card hsub).trans hkm_q1
    -- Hence S.card = 3, U_S.card = 2, Splus.Nonempty, and Sminus.Nonempty!
    obtain ⟨lp, hlpSp⟩ := Finset.card_pos.mp (by omega : 0 < Splus.card)
    obtain ⟨lq, hlqSm⟩ := Finset.card_pos.mp (by omega : 0 < Sminus.card)
    have hUS_eq2 : U_S.card = 2 := by omega
    have hx_sub : F.filter (G.Adj (fc p1_sub)) ⊆ U_S := by
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlpSp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlpSp).2
      have h1 : choices lp ⊆ U_S := by
        rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hlpS
      simpa only [choices, hlpOut, ↓reduceIte, hSp_par lp hlpSp] using h1
    have hy_sub : F.filter (fun u => G.Adj u (fc q1_sub)) ⊆ U_S := by
      have hlqS : lq ∈ S := (Finset.mem_filter.mp hlqSm).1
      have hlqNout : ¬ isOut lq := (Finset.mem_filter.mp hlqSm).2
      have h1 : choices lq ⊆ U_S := by
        rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hlqS
      simpa only [choices, hlqNout, ↓reduceIte, hSm_par lq hlqSm] using h1
    have hx_le := Finset.card_le_card hx_sub
    have hy_le := Finset.card_le_card hy_sub
    have hx1 := hsplit_out p1_sub
    have hx2 := hused_deg p1_sub
    have hx3 := (hSemi (fc p1_sub)).1
    have hy1 := hsplit_in q1_sub
    have hy2 := hused_deg q1_sub
    have hy3 := (hSemi (fc q1_sub)).2
    have hx_eq_US : F.filter (G.Adj (fc p1_sub)) = U_S :=
      eq_of_subset_of_card_ge hx_sub (by omega)
    have hy_eq_US : F.filter (fun u => G.Adj u (fc q1_sub)) = U_S :=
      eq_of_subset_of_card_ge hy_sub (by omega)
    have hx_in0 : (used.filter (fun u => G.Adj u (fc p1_sub))).card = 0 := by omega
    have hy_out0 : (used.filter (G.Adj (fc q1_sub))).card = 0 := by omega
    let x := fc p1_sub
    let y := fc q1_sub
    have hxy_ne : x ≠ y := fun h => hp1q1 (congrArg Subtype.val (hfc_inj h))
    have hx_beats_used : ∀ w ∈ used, w ≠ x → G.Adj x w := by
      intro w hwu hwx
      rcases adj_or_rev_tourn hG hwx.symm with hxw | hwx_adj
      · exact hxw
      · have hpos : 0 < (used.filter (fun u => G.Adj u (fc p1_sub))).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwu, hwx_adj⟩⟩
        omega
    have hy_beaten_used : ∀ w ∈ used, w ≠ y → G.Adj w y := by
      intro w hwu hwy
      rcases adj_or_rev_tourn hG hwy with hwy_adj | hyw
      · exact hwy_adj
      · have hpos : 0 < (used.filter (G.Adj (fc q1_sub))).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwu, hyw⟩⟩
        omega
    have hy_mem_used : y ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ q1_sub)
    have hBad_xy : BadPair x y := by
      refine ⟨hx_beats_used y hy_mem_used hxy_ne.symm, fun w hwx hwy => ?_⟩
      by_cases hwu : w ∈ used
      · exact ⟨fun _ => hy_beaten_used w hwu hwy, fun _ => hx_beats_used w hwu hwx⟩
      · have hwF : w ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwu⟩
        have hiff1 : G.Adj x w ↔ w ∈ U_S := by
          rw [← hx_eq_US, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
        have hiff2 : G.Adj w y ↔ w ∈ U_S := by
          rw [← hy_eq_US, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
        exact hiff1.trans hiff2.symm
    exact hNotBad hBad_xy
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : Csub) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : Csub) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : Csub := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : Csub := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

set_option maxHeartbeats 1600000 in
private lemma embeds_alpha_three_singleton_three_out {n : ℕ} (hn : 7 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hk56 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      Lset.card = 5 ∨ Lset.card = 6)
    (hPureSing :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card +
                  (Lset.filter (fun l => D.Adj l p)).card ≤ 1)
    (hKplus3 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) = 3) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  change Lset.card = 5 ∨ Lset.card = 6 at hk56
  change ∀ p ∈ Cset, kp p + km p ≤ 1 at hPureSing
  change (∑ p ∈ Cset, kp p) = 3 at hKplus3
  let k := Lset.card
  let m := Cset.card
  have hk_def : k = Lset.card := rfl
  -- Extract r0 ∈ Cset with km r0 = 1 (and kp r0 = 0)
  have hex_r0 : ∃ r0 ∈ Cset, 1 ≤ km r0 := by
    by_contra! h0
    have hsum0 : ∑ q ∈ Cset, km q = 0 := Finset.sum_eq_zero fun q hq => by have := h0 q hq; omega
    omega
  obtain ⟨r0, hr0C, hr0_m1⟩ := hex_r0
  have hr0_p0 : kp r0 = 0 := by have := hPureSing r0 hr0C; omega
  -- Extract Cplus = {u1, u2, u3} of size 3, disjoint from r0
  let Cplus := Cset.filter (fun p => 1 ≤ kp p)
  have hCplus_card : Cplus.card = 3 := by
    rw [Finset.card_filter]
    have hcongr : (∑ p ∈ Cset, if 1 ≤ kp p then 1 else 0) = ∑ p ∈ Cset, kp p :=
      Finset.sum_congr rfl fun p hp => by have := hPureSing p hp; split_ifs <;> omega
    rw [hcongr, hKplus3]
  obtain ⟨u1, hu1_cp⟩ := Finset.card_pos.mp (by omega : 0 < Cplus.card)
  have hc_er1 : (Cplus.erase u1).card = 2 := by rw [Finset.card_erase_of_mem hu1_cp]; omega
  obtain ⟨u2, hu2_er1⟩ := Finset.card_pos.mp (by omega : 0 < (Cplus.erase u1).card)
  have hu12 : u1 ≠ u2 := (Finset.ne_of_mem_erase hu2_er1).symm
  have hu2_cp : u2 ∈ Cplus := Finset.mem_of_mem_erase hu2_er1
  have hc_er2 : ((Cplus.erase u1).erase u2).card = 1 := by
    rw [Finset.card_erase_of_mem hu2_er1, hc_er1]
  obtain ⟨u3, hu3_eq⟩ := Finset.card_eq_one.mp hc_er2
  have hu3_er2 : u3 ∈ (Cplus.erase u1).erase u2 := hu3_eq ▸ Finset.mem_singleton_self u3
  have hu23 : u2 ≠ u3 := (Finset.ne_of_mem_erase hu3_er2).symm
  have hu3_er1 : u3 ∈ Cplus.erase u1 := Finset.mem_of_mem_erase hu3_er2
  have hu13 : u1 ≠ u3 := (Finset.ne_of_mem_erase hu3_er1).symm
  have hu3_cp : u3 ∈ Cplus := Finset.mem_of_mem_erase hu3_er1
  have hCplus_sub3 : Cplus ⊆ {u1, u2, u3} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hw1 : w = u1
    · exact Or.inl hw1
    by_cases hw2 : w = u2
    · exact Or.inr (Or.inl hw2)
    · right; right
      have hw_er2 : w ∈ (Cplus.erase u1).erase u2 :=
        Finset.mem_erase.mpr ⟨hw2, Finset.mem_erase.mpr ⟨hw1, hw⟩⟩
      rw [hu3_eq] at hw_er2
      exact Finset.mem_singleton.mp hw_er2
  have hu1C : u1 ∈ Cset := (Finset.mem_filter.mp hu1_cp).1
  have hu2C : u2 ∈ Cset := (Finset.mem_filter.mp hu2_cp).1
  have hu3C : u3 ∈ Cset := (Finset.mem_filter.mp hu3_cp).1
  have hu1r0 : u1 ≠ r0 := fun h => by have := (Finset.mem_filter.mp hu1_cp).2; rw [h] at this; omega
  have hu2r0 : u2 ≠ r0 := fun h => by have := (Finset.mem_filter.mp hu2_cp).2; rw [h] at this; omega
  have hu3r0 : u3 ≠ r0 := fun h => by have := (Finset.mem_filter.mp hu3_cp).2; rw [h] at this; omega
  have hm_ge4 : 4 ≤ m := by
    have hsub_er : Cplus ⊆ Cset.erase r0 := fun w hw => by
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, (Finset.mem_filter.mp hw).1⟩
      have := (Finset.mem_filter.mp hw).2; rw [heq] at this; omega
    have hle := Finset.card_le_card hsub_er
    rw [hCplus_card, Finset.card_erase_of_mem hr0C] at hle
    omega
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  let Csub := ({w : W | T.degree w ≠ 1} : Set W)
  let r0_sub : Csub := ⟨r0, (hC_iff r0).mp hr0C⟩
  let u1_sub : Csub := ⟨u1, (hC_iff u1).mp hu1C⟩
  let u2_sub : Csub := ⟨u2, (hC_iff u2).mp hu2C⟩
  let u3_sub : Csub := ⟨u3, (hC_iff u3).mp hu3C⟩
  have hc_ne : Nonempty Csub := ⟨r0_sub⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph Csub := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce Csub, hTc, fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card Csub = m := Fintype.card_of_subtype Cset (fun w => hC_iff w)
  obtain ⟨v0, hv0_in⟩ := exists_inDeg_ge_n_sub_one (by omega) G hV hG
  let BadTriple : V → V → V → Prop := fun x y z =>
    ((G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) ∨ (G.Adj y x ∧ G.Adj z y ∧ G.Adj x z)) ∧
    (∀ w : V, w ≠ x → w ≠ y → w ≠ z → (G.Adj x w ↔ G.Adj y w) ∧ (G.Adj y w ↔ G.Adj z w))
  have hBT_swap : ∀ x y z : V, BadTriple x y z → BadTriple x z y := by
    intro x y z ⟨hcyc, hout⟩
    refine ⟨?_, fun w hwx hwz hwy => ?_⟩
    · rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h3, h2, h1⟩
      · exact Or.inl ⟨h3, h2, h1⟩
    · obtain ⟨e1, e2⟩ := hout w hwx hwy hwz
      exact ⟨e1.trans e2, e2.symm⟩
  have hBT_rot : ∀ x y z : V, BadTriple x y z → BadTriple y z x := by
    intro x y z ⟨hcyc, hout⟩
    refine ⟨?_, fun w hwy hwz hwx => ?_⟩
    · rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h3, h1⟩
      · exact Or.inr ⟨h2, h3, h1⟩
    · obtain ⟨e1, e2⟩ := hout w hwx hwy hwz
      exact ⟨e2, (e1.trans e2).symm⟩
  have hBad3 : ∀ x y z1 z2 : V, BadTriple x y z1 → BadTriple x y z2 → z1 = z2 := by
    intro x y z1 z2 hz1 hz2
    by_contra hz12
    rcases hz2.1 with ⟨_, hyz2, hz2x⟩ | ⟨_, hz2y, hxz2⟩
    · have hiff := (hz1.2 z2 (ne_of_adj_tourn hG hz2x)
        (ne_of_adj_tourn hG hyz2).symm (Ne.symm hz12)).1
      exact not_adj_rev_tourn hG (hiff.mpr hyz2) hz2x
    · have hiff := (hz1.2 z2 (ne_of_adj_tourn hG hxz2).symm
        (ne_of_adj_tourn hG hz2y) (Ne.symm hz12)).1
      exact not_adj_rev_tourn hG (hiff.mp hxz2) hz2y
  have hBad2 : ∀ x y1 y2 z : V, BadTriple x y1 z → BadTriple x y2 z → y1 = y2 :=
    fun x y1 y2 z h1 h2 => hBad3 x z y1 y2 (hBT_swap x y1 z h1) (hBT_swap x y2 z h2)
  have hBad1 : ∀ x1 x2 y z : V, BadTriple x1 y z → BadTriple x2 y z → x1 = x2 :=
    fun x1 x2 y z h1 h2 => hBad3 y z x1 x2 (hBT_rot x1 y z h1) (hBT_rot x2 y z h2)
  obtain ⟨f, hf_inj, hf_r0, hNotBad⟩ := exists_core_embedding_pinned_avoid_triple
    m (by omega) Dc hcard_core hDc r0_sub u1_sub u2_sub u3_sub
    (fun h => hu12 (congrArg Subtype.val h))
    (fun h => hu13 (congrArg Subtype.val h))
    (fun h => hu23 (congrArg Subtype.val h))
    (fun h => hu1r0 (congrArg Subtype.val h))
    (fun h => hu2r0 (congrArg Subtype.val h))
    (fun h => hu3r0 (congrArg Subtype.val h))
    G hG.1 (n - 4) (by omega) hSemi BadTriple hBad3 hBad2 hBad1 v0
  let fc : Csub → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  have hsplit_out : ∀ p : Csub,
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : Csub,
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : Csub,
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_lt : U_S.card < S.card := by rwa [hUS_eq]
    have hchoices_lb : ∀ l : Lsub, k - 3 ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    obtain ⟨l0, hl0S⟩ := hSne
    have hUS_ge_k3 : k - 3 ≤ U_S.card := by
      have hsub0 : choices l0 ⊆ U_S := by
        rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hl0S
      have := hchoices_lb l0
      have := Finset.card_le_card hsub0
      omega
    -- No in-leaf in S can have parent r0!
    have hno_r0_in : ∀ l ∈ S, ¬ isOut l → (parent l).val ≠ r0 := by
      intro l hlS hlNout heq
      have hpar_eq : parent l = r0_sub := Subtype.ext heq
      have hfc_eq : fc r0_sub = v0 := hf_r0
      have h1 := hsplit_in r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_eq] at h1 h2
      have hch_eq : (choices l).card = (F.filter (fun u => G.Adj u v0)).card := by
        simp only [choices, hlNout, ↓reduceIte, hpar_eq, hfc_eq]
      have hsub_l : choices l ⊆ U_S := by
        rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hlS
      have := Finset.card_le_card hsub_l
      omega
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    -- parent is injective on Splus, and Splus.image parent ⊆ {u1_sub, u2_sub, u3_sub}
    have hpar_inj_Sp : ∀ l1 ∈ Splus, ∀ l2 ∈ Splus, parent l1 = parent l2 → l1 = l2 := by
      intro l1 hl1 l2 hl2 hpeq
      have ho1 : isOut l1 := (Finset.mem_filter.mp hl1).2
      have ho2 : isOut l2 := (Finset.mem_filter.mp hl2).2
      have hpC : (parent l1).val ∈ Cset := (hC_iff (parent l1).val).mpr (parent l1).property
      have hkp1 : kp (parent l1).val ≤ 1 := by have := hPureSing (parent l1).val hpC; omega
      have hm1 : l1.val ∈ Lset.filter (fun z => D.Adj (parent l1).val z) :=
        Finset.mem_filter.mpr ⟨(hL_iff l1.val).mpr l1.property, ho1⟩
      have hm2 : l2.val ∈ Lset.filter (fun z => D.Adj (parent l1).val z) := by
        refine Finset.mem_filter.mpr ⟨(hL_iff l2.val).mpr l2.property, ?_⟩
        have hpeq_val : (parent l1).val = (parent l2).val := congrArg Subtype.val hpeq
        rwa [hpeq_val]
      by_contra hne
      have hne_val : l1.val ≠ l2.val := fun h => hne (Subtype.ext h)
      have h2 : 2 ≤ kp (parent l1).val := by
        change 2 ≤ (Lset.filter (fun z => D.Adj (parent l1).val z)).card
        rw [← Finset.card_pair hne_val]
        exact Finset.card_le_card (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
      omega
    have hSp_img_card : (Splus.image parent).card = Splus.card :=
      Finset.card_image_of_injOn fun a ha b hb h =>
        hpar_inj_Sp a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h
    let T3 : Finset Csub := {u1_sub, u2_sub, u3_sub}
    have hT3_le3 : T3.card ≤ 3 := by
      calc T3.card ≤ ({u2_sub, u3_sub} : Finset Csub).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({u3_sub} : Finset Csub).card + 1 + 1 := by
            have := Finset.card_insert_le u2_sub ({u3_sub} : Finset Csub); omega
        _ = 3 := by simp
    have hSp_img_sub : Splus.image parent ⊆ T3 := by
      intro p hp
      obtain ⟨l, hlSp, rfl⟩ := Finset.mem_image.mp hp
      have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
      have hpC : (parent l).val ∈ Cset := (hC_iff (parent l).val).mpr (parent l).property
      have hpos : 1 ≤ kp (parent l).val := Finset.card_pos.mpr
        ⟨l.val, Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩⟩
      have hmem_cp : (parent l).val ∈ Cplus := Finset.mem_filter.mpr ⟨hpC, hpos⟩
      have h3 := hCplus_sub3 hmem_cp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      simp only [T3, Finset.mem_insert, Finset.mem_singleton]
      rcases h3 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have hSp_le3 : Splus.card ≤ 3 := by
      rw [← hSp_img_card]; exact (Finset.card_le_card hSp_img_sub).trans hT3_le3
    -- Sminus.card <= k - 4 since r0 is excluded from Sminus parents!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSm_le_k4 : Sminus.card ≤ k - 4 := by
      rw [← Finset.card_map embL]
      have hsub : Sminus.map embL ⊆ (Cset.erase r0).biUnion (fun q => Lset.filter (fun z => D.Adj z q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlS : l ∈ S := (Finset.mem_filter.mp hlSm).1
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_erase.mpr
            ⟨hno_r0_in l hlS hlNout, (hC_iff (parent l).val).mpr (parent l).property⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      have h1 : (Sminus.map embL).card ≤ ∑ q ∈ Cset.erase r0, km q :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 := Finset.add_sum_erase Cset km hr0C
      omega
    -- Since k - 3 <= U_S.card < S.card = Splus.card + Sminus.card and Sminus.card <= k - 4,
    -- we have 2 <= Splus.card!
    have hSp_ge2 : 2 ≤ Splus.card := by omega
    obtain ⟨lp1, hlp1, lp2, hlp2, hlp12⟩ := exists_ne_of_two_le_card hSp_ge2
    have hp12_ne : parent lp1 ≠ parent lp2 := fun h => hlp12 (hpar_inj_Sp lp1 hlp1 lp2 hlp2 h)
    have hfc12_ne : fc (parent lp1) ≠ fc (parent lp2) := fun h => hp12_ne (hfc_inj h)
    have hUS_ge_k2 : k - 2 ≤ U_S.card := by
      rcases adj_or_rev_tourn hG hfc12_ne with hadj12 | hadj21
      · have hin_pos : 1 ≤ (used.filter (fun u => G.Adj u (fc (parent lp2)))).card :=
          Finset.card_pos.mpr ⟨fc (parent lp1), Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem fc (Finset.mem_univ _), hadj12⟩⟩
        have hl2S : lp2 ∈ S := (Finset.mem_filter.mp hlp2).1
        have hl2Out : isOut lp2 := (Finset.mem_filter.mp hlp2).2
        have hsub2 : choices lp2 ⊆ U_S := by
          rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hl2S
        have hle2 := Finset.card_le_card hsub2
        have hch2 : (choices lp2).card = (F.filter (G.Adj (fc (parent lp2)))).card := by
          simp only [choices, hl2Out, ↓reduceIte]
        have hs1 := hsplit_out (parent lp2)
        have hs2 := hused_deg (parent lp2)
        have hs3 := (hSemi (fc (parent lp2))).1
        omega
      · have hin_pos : 1 ≤ (used.filter (fun u => G.Adj u (fc (parent lp1)))).card :=
          Finset.card_pos.mpr ⟨fc (parent lp2), Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem fc (Finset.mem_univ _), hadj21⟩⟩
        have hl1S : lp1 ∈ S := (Finset.mem_filter.mp hlp1).1
        have hl1Out : isOut lp1 := (Finset.mem_filter.mp hlp1).2
        have hsub1 : choices lp1 ⊆ U_S := by
          rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hl1S
        have hle1 := Finset.card_le_card hsub1
        have hch1 : (choices lp1).card = (F.filter (G.Adj (fc (parent lp1)))).card := by
          simp only [choices, hl1Out, ↓reduceIte]
        have hs1 := hsplit_out (parent lp1)
        have hs2 := hused_deg (parent lp1)
        have hs3 := (hSemi (fc (parent lp1))).1
        omega
    -- Now Splus.card = 3 and U_S.card = k - 2!
    have hSp_eq3 : Splus.card = 3 := by omega
    have hUS_eq_k2 : U_S.card = k - 2 := by omega
    have hSp_img_eq : Splus.image parent = T3 :=
      eq_of_subset_of_card_ge hSp_img_sub (by rw [hSp_img_card, hSp_eq3]; exact hT3_le3)
    have h_each : ∀ p : Csub, p ∈ T3 →
        (used.filter (fun u => G.Adj u (fc p))).card ≤ 1 ∧
        (1 ≤ (used.filter (fun u => G.Adj u (fc p))).card → F.filter (G.Adj (fc p)) = U_S) := by
      intro p hpT3
      rw [← hSp_img_eq] at hpT3
      obtain ⟨lp, hlpSp, hlp_eq⟩ := Finset.mem_image.mp hpT3
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlpSp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlpSp).2
      have hsub_US : F.filter (G.Adj (fc p)) ⊆ U_S := by
        have h1 : choices lp ⊆ U_S := by
          rw [hUS_eq]; exact Finset.subset_biUnion_of_mem choices hlpS
        simpa only [choices, hlpOut, ↓reduceIte, hlp_eq] using h1
      have hle_US : (F.filter (G.Adj (fc p))).card ≤ U_S.card := Finset.card_le_card hsub_US
      have hs1 := hsplit_out p
      have hs2 := hused_deg p
      have hs3 := (hSemi (fc p)).1
      refine ⟨by omega, fun h1 => eq_of_subset_of_card_ge hsub_US (by omega)⟩
    have h_pred : ∀ v q : V, (used.filter (fun u => G.Adj u v)).card ≤ 1 →
        q ∈ used → G.Adj q v →
        1 ≤ (used.filter (fun u => G.Adj u v)).card ∧
        (∀ w ∈ used, w ≠ v → w ≠ q → G.Adj v w) := by
      intro v q hle1 hqu hqv
      have hq_mem : q ∈ used.filter (fun u => G.Adj u v) := Finset.mem_filter.mpr ⟨hqu, hqv⟩
      refine ⟨Finset.card_pos.mpr ⟨q, hq_mem⟩, fun w hwu hwv hwq => ?_⟩
      rcases adj_or_rev_tourn hG hwv.symm with hvw | hwv_adj
      · exact hvw
      · have hw_mem : w ∈ used.filter (fun u => G.Adj u v) := Finset.mem_filter.mpr ⟨hwu, hwv_adj⟩
        have h2 : 2 ≤ (used.filter (fun u => G.Adj u v)).card := by
          rw [← Finset.card_pair hwq.symm]
          exact Finset.card_le_card (by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption)
        omega
    let x := fc u1_sub
    let y := fc u2_sub
    let z := fc u3_sub
    have hxy : x ≠ y := fun h => hu12 (congrArg Subtype.val (hfc_inj h))
    have hxz : x ≠ z := fun h => hu13 (congrArg Subtype.val (hfc_inj h))
    have hyz : y ≠ z := fun h => hu23 (congrArg Subtype.val (hfc_inj h))
    have hxu : x ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ u1_sub)
    have hyu : y ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ u2_sub)
    have hzu : z ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ u3_sub)
    obtain ⟨hx_le1, hx_eqF⟩ := h_each u1_sub (by simp [T3])
    obtain ⟨hy_le1, hy_eqF⟩ := h_each u2_sub (by simp [T3])
    obtain ⟨hz_le1, hz_eqF⟩ := h_each u3_sub (by simp [T3])
    have hBad_xyz : BadTriple x y z := by
      rcases adj_or_rev_tourn hG hxy with hxy_a | hyx_a <;>
      rcases adj_or_rev_tourn hG hyz with hyz_a | hzy_a <;>
      rcases adj_or_rev_tourn hG hxz.symm with hzx_a | hxz_a
      · -- Cycle 1: x -> y -> z -> x
        obtain ⟨hx1, hx_out⟩ := h_pred x z hx_le1 hzu hzx_a
        obtain ⟨hy1, hy_out⟩ := h_pred y x hy_le1 hxu hxy_a
        obtain ⟨hz1, hz_out⟩ := h_pred z y hz_le1 hyu hyz_a
        refine ⟨Or.inl ⟨hxy_a, hyz_a, hzx_a⟩, fun w hwx hwy hwz => ?_⟩
        by_cases hwu : w ∈ used
        · have h1 := hx_out w hwu hwx hwz
          have h2 := hy_out w hwu hwy hwx
          have h3 := hz_out w hwu hwz hwy
          tauto
        · have hwF : w ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwu⟩
          have ex : G.Adj x w ↔ w ∈ U_S := by
            rw [← hx_eqF hx1, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
          have ey : G.Adj y w ↔ w ∈ U_S := by
            rw [← hy_eqF hy1, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
          have ez : G.Adj z w ↔ w ∈ U_S := by
            rw [← hz_eqF hz1, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
          exact ⟨ex.trans ey.symm, ey.trans ez.symm⟩
      · exact absurd ((h_pred z x hz_le1 hxu hxz_a).2 y hyu hyz hxy.symm)
          (not_adj_rev_tourn hG hyz_a)
      · exact absurd ((h_pred y x hy_le1 hxu hxy_a).2 z hzu hyz.symm hxz.symm)
          (not_adj_rev_tourn hG hzy_a)
      · exact absurd ((h_pred y x hy_le1 hxu hxy_a).2 z hzu hyz.symm hxz.symm)
          (not_adj_rev_tourn hG hzy_a)
      · exact absurd ((h_pred x y hx_le1 hyu hyx_a).2 z hzu hxz.symm hyz.symm)
          (not_adj_rev_tourn hG hzx_a)
      · exact absurd ((h_pred z x hz_le1 hxu hxz_a).2 y hyu hyz hxy.symm)
          (not_adj_rev_tourn hG hyz_a)
      · exact absurd ((h_pred x y hx_le1 hyu hyx_a).2 z hzu hxz.symm hyz.symm)
          (not_adj_rev_tourn hG hzx_a)
      · -- Cycle 2: y -> x, z -> y, x -> z
        obtain ⟨hx1, hx_out⟩ := h_pred x y hx_le1 hyu hyx_a
        obtain ⟨hy1, hy_out⟩ := h_pred y z hy_le1 hzu hzy_a
        obtain ⟨hz1, hz_out⟩ := h_pred z x hz_le1 hxu hxz_a
        refine ⟨Or.inr ⟨hyx_a, hzy_a, hxz_a⟩, fun w hwx hwy hwz => ?_⟩
        by_cases hwu : w ∈ used
        · have h1 := hx_out w hwu hwx hwy
          have h2 := hy_out w hwu hwy hwz
          have h3 := hz_out w hwu hwz hwx
          tauto
        · have hwF : w ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwu⟩
          have ex : G.Adj x w ↔ w ∈ U_S := by
            rw [← hx_eqF hx1, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
          have ey : G.Adj y w ↔ w ∈ U_S := by
            rw [← hy_eqF hy1, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
          have ez : G.Adj z w ↔ w ∈ U_S := by
            rw [← hz_eqF hz1, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
          exact ⟨ex.trans ey.symm, ey.trans ez.symm⟩
    exact hNotBad hBad_xyz
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : Csub) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : Csub) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : Csub := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : Csub := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

set_option maxHeartbeats 1600000 in
/-- **Complete IH-Free `[n - 4, n + 1]` Semidegree Theorem (`α = 3`, all `n ≥ 7`)**:
Every oriented tree `D` on `n ≥ 7` vertices with `k ≥ 5` leaves and `n - k ≥ 2` core vertices
embeds in EVERY tournament `G` on `2n - 2` vertices with minimum semidegree `≥ n - 4`! -/
theorem embeds_alpha_three_of_semideg {n : ℕ} (hn : 7 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk5 : 5 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  by_cases hk7 : 7 ≤ Lset.card
  · exact embeds_band_alpha_three_of_leaves_ge_seven (by change 7 ≤ Lset.card at hk7; change 2 ≤ n - Lset.card at hcore2; omega)
      D hW hD G hV hG hSemi hk7 hcore2
  by_cases hMix : ∃ p0 ∈ Cset, 1 ≤ kp p0 ∧ 1 ≤ km p0
  · exact embeds_alpha_three_of_mixed_parent hn D hW hD G hV hG hSemi hk5 hcore2 hMix
  by_cases hHeavy : ∃ r0 ∈ Cset, 3 ≤ kp r0 ∨ 3 ≤ km r0
  · exact embeds_alpha_three_of_max_mult_ge_three (by omega) D hW hD G hV hG hSemi hcore2 hHeavy
  push Not at hMix hHeavy
  have hNoMix : ∀ p ∈ Cset, kp p = 0 ∨ km p = 0 := fun p hp => by
    by_cases h1 : 1 ≤ kp p
    · have := hMix p hp h1; omega
    · omega
  have hle2_p : ∀ p ∈ Cset, kp p ≤ 2 := fun p hp => by have := (hHeavy p hp).1; omega
  have hle2_m : ∀ q ∈ Cset, km q ≤ 2 := fun q hq => by have := (hHeavy q hq).2; omega
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  have hk5' : 5 ≤ Lset.card := hk5
  have hk56 : Lset.card = 5 ∨ Lset.card = 6 := by omega
  -- Digraph reversal setup (used for (1, 4) and (2, 3) dual cases)
  let Drev : Digraph W := ⟨fun x y => D.Adj y x⟩
  let Grev : Digraph V := ⟨fun x y => G.Adj y x⟩
  have hDrev : IsOrientedTree Drev := by
    obtain ⟨T, hT, hO⟩ := hD
    exact ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
  have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
  have hSemi_rev : ∀ v : V, n - 4 ≤ (Finset.univ.filter (Grev.Adj v)).card ∧
                            n - 4 ≤ (Finset.univ.filter (fun u => Grev.Adj u v)).card := by
    intro v
    have h1 : Finset.univ.filter (Grev.Adj v) = Finset.univ.filter (fun u => G.Adj u v) := by
      ext u; simp [Grev]
    have h2 : Finset.univ.filter (fun u => Grev.Adj u v) = Finset.univ.filter (G.Adj v) := by
      ext u; simp [Grev]
    rw [h1, h2]
    exact ⟨(hSemi v).2, (hSemi v).1⟩
  have hLrev_eq : Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)).card = 1) = Lset := by
    ext w
    simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcongr : Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w) =
        Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w) := by
      ext z; simp [Drev, or_comm]
    rw [hcongr]
  have hCrev_eq : Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)).card ≠ 1) = Cset := by
    ext w
    simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcongr : Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w) =
        Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w) := by
      ext z; simp [Drev, or_comm]
    rw [hcongr]
  have hkp_rev : ∀ w : W, (Lset.filter (fun l => Drev.Adj w l)).card = km w := fun _ => rfl
  have hkm_rev : ∀ w : W, (Lset.filter (fun l => Drev.Adj l w)).card = kp w := fun _ => rfl
  have hEmbeds_of_rev : Embeds Drev Grev → Embeds D G := by
    rintro ⟨f, hf⟩
    exact ⟨⟨f, fun {a b} hab => f.map_adj' (u := b) (v := a) hab⟩, hf⟩
  by_cases hRep : ∃ r0 ∈ Cset, 2 ≤ kp r0 ∨ 2 ≤ km r0
  · by_cases hk6 : 6 ≤ Lset.card
    · exact embeds_alpha_three_of_repeated_parent_ge_six
        (by change 2 ≤ n - Lset.card at hcore2; omega) D hW hD G hV hG hSemi hk6 hcore2 hRep
    · have hk_eq5 : Lset.card = 5 := by omega
      have hSemi3 : ∀ v : V, n - 1 - 3 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                              n - 1 - 3 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
        intro v; simpa [Nat.sub_sub] using hSemi v
      have pin_out_k5 : ∀ r0 ∈ Cset, 2 ≤ kp r0 →
          ((∑ q ∈ Cset, km q) = 0 ∨ (∑ p ∈ Cset, kp p) ≤ 2 ∨
            ((∀ p ∈ Cset.erase r0, kp p ≤ 1) ∧ (∀ q ∈ Cset, km q ≤ 1))) →
          Embeds D G := by
        intro r0 hr0C hr0_2 hextra
        refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
          G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
        dsimp only
        intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ hMAp hMAm
        change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
        by_cases hd2 : d < 2
        · have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
          omega
        · have hdeq2 : d = 2 := by omega
          subst hdeq2
          have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
          have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
          have hs1_2 : ∑ p ∈ Aplus, kp p ≤ 2 * Aplus.card := by
            calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 2 := Finset.sum_le_sum fun p hp => hle2_p p (hAp hp)
              _ = Aplus.card * 2 := by simp
              _ = 2 * Aplus.card := Nat.mul_comm _ _
          have hs2_2 : ∑ q ∈ Aminus, km q ≤ 2 * Aminus.card := by
            calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 2 := Finset.sum_le_sum fun q hq => hle2_m q (hAm hq)
              _ = Aminus.card * 2 := by simp
              _ = 2 * Aminus.card := Nat.mul_comm _ _
          rcases hextra with hkm0 | hkp2 | ⟨hp1_er, hm1_all⟩
          · have hs2_0 : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset, km q := Finset.sum_le_sum_of_subset hAm
            omega
          · have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
              Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
            have hs1_rem : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset.erase r0, kp p :=
              Finset.sum_le_sum_of_subset hAp_er
            have her_eq := Finset.add_sum_erase Cset kp hr0C
            omega
          · have hs1_1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
              calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp =>
                    hp1_er p (Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hp), hAp hp⟩)
                _ = Aplus.card := by simp
            have hs2_1 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
              calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => hm1_all q (hAm hq)
                _ = Aminus.card := by simp
            omega
      have pin_in_k5 : ∀ r0 ∈ Cset, 2 ≤ km r0 →
          ((∑ p ∈ Cset, kp p) = 0 ∨ (∑ q ∈ Cset, km q) ≤ 2 ∨
            ((∀ q ∈ Cset.erase r0, km q ≤ 1) ∧ (∀ p ∈ Cset, kp p ≤ 1))) →
          Embeds D G := by
        intro r0 hr0C hr0_2 hextra
        refine embeds_of_master_hall_criterion (a := 3) (by omega) (by decide) D hW hD
          G hV hG hSemi3 (by omega) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
        dsimp only
        intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ hMAp hMAm
        change (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
        by_cases hd2 : d < 2
        · have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
          omega
        · have hdeq2 : d = 2 := by omega
          subst hdeq2
          have hAp1 : Aplus.card ≤ 1 := card_le_one_of_master_zero hMAp
          have hAm1 : Aminus.card ≤ 1 := card_le_one_of_master_zero hMAm
          have hs1_2 : ∑ p ∈ Aplus, kp p ≤ 2 * Aplus.card := by
            calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 2 := Finset.sum_le_sum fun p hp => hle2_p p (hAp hp)
              _ = Aplus.card * 2 := by simp
              _ = 2 * Aplus.card := Nat.mul_comm _ _
          have hs2_2 : ∑ q ∈ Aminus, km q ≤ 2 * Aminus.card := by
            calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 2 := Finset.sum_le_sum fun q hq => hle2_m q (hAm hq)
              _ = Aminus.card * 2 := by simp
              _ = 2 * Aminus.card := Nat.mul_comm _ _
          rcases hextra with hkp0 | hkm2 | ⟨hm1_er, hp1_all⟩
          · have hs1_0 : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset, kp p := Finset.sum_le_sum_of_subset hAp
            omega
          · have hAm_er : Aminus ⊆ Cset.erase r0 := fun x hx =>
              Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAm hx⟩
            have hs2_rem : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset.erase r0, km q :=
              Finset.sum_le_sum_of_subset hAm_er
            have her_eq := Finset.add_sum_erase Cset km hr0C
            omega
          · have hs1_1 : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
              calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => hp1_all p (hAp hp)
                _ = Aplus.card := by simp
            have hs2_1 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
              calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq =>
                    hm1_er q (Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hq), hAm hq⟩)
                _ = Aminus.card := by simp
            omega
      by_cases hex_p2 : ∃ r0 ∈ Cset, 2 ≤ kp r0
      · obtain ⟨r0, hr0C, hr0_2⟩ := hex_p2
        by_cases hkm0 : (∑ q ∈ Cset, km q) = 0
        · exact pin_out_k5 r0 hr0C hr0_2 (Or.inl hkm0)
        by_cases hkp2 : (∑ p ∈ Cset, kp p) ≤ 2
        · exact pin_out_k5 r0 hr0C hr0_2 (Or.inr (Or.inl hkp2))
        by_cases hkm_eq2 : (∑ q ∈ Cset, km q) = 2
        · by_cases hex_m2 : ∃ q0 ∈ Cset, 2 ≤ km q0
          · obtain ⟨q0, hq0C, hq0_2⟩ := hex_m2
            exact pin_in_k5 q0 hq0C hq0_2 (Or.inr (Or.inl (by omega)))
          · push Not at hex_m2
            have her_eq := Finset.add_sum_erase Cset kp hr0C
            refine pin_out_k5 r0 hr0C hr0_2 (Or.inr (Or.inr ⟨fun p hp => ?_, fun q hq => ?_⟩))
            · have hle := Finset.single_le_sum (f := kp) (fun _ _ => Nat.zero_le _) hp
              omega
            · have := hex_m2 q hq; omega
        · -- (Kplus, Kminus) = (4, 1)
          have hkm_eq1 : (∑ q ∈ Cset, km q) = 1 := by omega
          have hkp_eq4 : (∑ p ∈ Cset, kp p) = 4 := by omega
          have hm1_all : ∀ q ∈ Cset, km q ≤ 1 := fun q hq => by
            have := Finset.single_le_sum (f := km) (fun _ _ => Nat.zero_le _) hq; omega
          by_cases hex_p1 : ∃ p1 ∈ Cset.erase r0, 2 ≤ kp p1
          · obtain ⟨p1, hp1_er, hp1_2⟩ := hex_p1
            have hp1C : p1 ∈ Cset := Finset.mem_of_mem_erase hp1_er
            have hp1r0 : p1 ≠ r0 := Finset.ne_of_mem_erase hp1_er
            have hex_q1 : ∃ q1 ∈ Cset, 1 ≤ km q1 := by
              by_contra! h0
              have hs0 : ∑ q ∈ Cset, km q = 0 := Finset.sum_eq_zero fun q hq => by have := h0 q hq; omega
              omega
            obtain ⟨q1, hq1C, hq1_1⟩ := hex_q1
            have hq1_p0 : kp q1 = 0 := by rcases hNoMix q1 hq1C with h | h <;> omega
            have hp1q1 : p1 ≠ q1 := fun h => by rw [h] at hp1_2; omega
            have hq1r0 : q1 ≠ r0 := fun h => by rw [← h] at hr0_2; omega
            have hOut_supp : ∀ p ∈ Cset, p ≠ r0 → p ≠ p1 → kp p = 0 := by
              intro p hpC hpr0 hpp1
              have her1 := Finset.add_sum_erase Cset kp hr0C
              have her2 := Finset.add_sum_erase (Cset.erase r0) kp hp1_er
              have hp_er2 : p ∈ (Cset.erase r0).erase p1 :=
                Finset.mem_erase.mpr ⟨hpp1, Finset.mem_erase.mpr ⟨hpr0, hpC⟩⟩
              have hle := Finset.single_le_sum (f := kp) (fun _ _ => Nat.zero_le _) hp_er2
              omega
            have hIn_supp : ∀ q ∈ Cset, q ≠ q1 → km q = 0 := by
              intro q hqC hqq1
              have her := Finset.add_sum_erase Cset km hq1C
              have hq_er : q ∈ Cset.erase q1 := Finset.mem_erase.mpr ⟨hqq1, hqC⟩
              have hle := Finset.single_le_sum (f := km) (fun _ _ => Nat.zero_le _) hq_er
              omega
            exact embeds_alpha_three_k5_four_one hn D hW hD G hV hG hSemi hk_eq5
              r0 p1 q1 hr0C hp1C hq1C hp1q1 hp1r0 hq1r0 (hle2_p p1 hp1C) (hm1_all q1 hq1C)
              hOut_supp hIn_supp
          · push Not at hex_p1
            exact pin_out_k5 r0 hr0C hr0_2
              (Or.inr (Or.inr ⟨fun p hp => by have := hex_p1 p hp; omega, hm1_all⟩))
      · push Not at hex_p2
        have hp1_all : ∀ p ∈ Cset, kp p ≤ 1 := fun p hp => by have := hex_p2 p hp; omega
        obtain ⟨r0, hr0C, h2p | hr0_2⟩ := hRep
        · exact absurd h2p (not_le_of_gt (hex_p2 r0 hr0C))
        by_cases hkp0 : (∑ p ∈ Cset, kp p) = 0
        · exact pin_in_k5 r0 hr0C hr0_2 (Or.inl hkp0)
        by_cases hkm2 : (∑ q ∈ Cset, km q) ≤ 2
        · exact pin_in_k5 r0 hr0C hr0_2 (Or.inr (Or.inl hkm2))
        by_cases hkp_eq2 : (∑ p ∈ Cset, kp p) = 2
        · have her_eq := Finset.add_sum_erase Cset km hr0C
          refine pin_in_k5 r0 hr0C hr0_2 (Or.inr (Or.inr ⟨fun q hq => ?_, hp1_all⟩))
          have hle := Finset.single_le_sum (f := km) (fun _ _ => Nat.zero_le _) hq
          omega
        · -- (Kplus, Kminus) = (1, 4), dual to (4, 1) via Drev, Grev!
          have hkp_eq1 : (∑ p ∈ Cset, kp p) = 1 := by omega
          have hkm_eq4 : (∑ q ∈ Cset, km q) = 4 := by omega
          by_cases hex_q1 : ∃ q1 ∈ Cset.erase r0, 2 ≤ km q1
          · obtain ⟨q1, hq1_er, hq1_2⟩ := hex_q1
            have hq1C : q1 ∈ Cset := Finset.mem_of_mem_erase hq1_er
            have hq1r0 : q1 ≠ r0 := Finset.ne_of_mem_erase hq1_er
            have hex_p1 : ∃ p1 ∈ Cset, 1 ≤ kp p1 := by
              by_contra! h0
              have hs0 : ∑ p ∈ Cset, kp p = 0 := Finset.sum_eq_zero fun p hp => by have := h0 p hp; omega
              omega
            obtain ⟨p1, hp1C, hp1_1⟩ := hex_p1
            have hp1_m0 : km p1 = 0 := by rcases hNoMix p1 hp1C with h | h <;> omega
            have hq1p1 : q1 ≠ p1 := fun h => by rw [h] at hq1_2; omega
            have hp1r0 : p1 ≠ r0 := fun h => by rw [← h] at hr0_2; omega
            have hIn_supp : ∀ q ∈ Cset, q ≠ r0 → q ≠ q1 → km q = 0 := by
              intro q hqC hqr0 hqq1
              have her1 := Finset.add_sum_erase Cset km hr0C
              have her2 := Finset.add_sum_erase (Cset.erase r0) km hq1_er
              have hq_er2 : q ∈ (Cset.erase r0).erase q1 :=
                Finset.mem_erase.mpr ⟨hqq1, Finset.mem_erase.mpr ⟨hqr0, hqC⟩⟩
              have hle := Finset.single_le_sum (f := km) (fun _ _ => Nat.zero_le _) hq_er2
              omega
            have hOut_supp : ∀ p ∈ Cset, p ≠ p1 → kp p = 0 := by
              intro p hpC hpp1
              have her := Finset.add_sum_erase Cset kp hp1C
              have hp_er : p ∈ Cset.erase p1 := Finset.mem_erase.mpr ⟨hpp1, hpC⟩
              have hle := Finset.single_le_sum (f := kp) (fun _ _ => Nat.zero_le _) hp_er
              omega
            apply hEmbeds_of_rev
            refine embeds_alpha_three_k5_four_one hn Drev hW hDrev Grev hV hGrev hSemi_rev
              (by rw [hLrev_eq]; exact hk_eq5) r0 q1 p1
              (by rwa [hCrev_eq]) (by rwa [hCrev_eq]) (by rwa [hCrev_eq])
              hq1p1 hq1r0 hp1r0
              (by rw [hLrev_eq, hkp_rev]; exact hle2_m q1 hq1C)
              (by rw [hLrev_eq, hkm_rev]; exact hp1_all p1 hp1C)
              (fun q hq hqr0 hqq1 => ?_) (fun p hp hpp1 => ?_)
            · rw [hCrev_eq] at hq; rw [hLrev_eq, hkp_rev]; exact hIn_supp q hq hqr0 hqq1
            · rw [hCrev_eq] at hp; rw [hLrev_eq, hkm_rev]; exact hOut_supp p hp hpp1
          · push Not at hex_q1
            exact pin_in_k5 r0 hr0C hr0_2
              (Or.inr (Or.inr ⟨fun q hq => by have := hex_q1 q hq; omega, hp1_all⟩))
  · -- Singleton parents: kp <= 1 and km <= 1, and no mixed parent so kp + km <= 1!
    push Not at hRep
    have hSing : ∀ p ∈ Cset, kp p ≤ 1 ∧ km p ≤ 1 := fun p hp => by
      have := hRep p hp; exact ⟨by omega, by omega⟩
    have hPureSing : ∀ p ∈ Cset, kp p + km p ≤ 1 := fun p hp => by
      have := hSing p hp; rcases hNoMix p hp with h | h <;> omega
    by_cases hCond : 7 ≤ Lset.card ∨ (∑ p ∈ Cset, kp p) ≤ 1 ∨ (∑ q ∈ Cset, km q) ≤ 1 ∨
        (6 ≤ Lset.card ∧ ((∑ p ∈ Cset, kp p) ≤ 2 ∨ (∑ q ∈ Cset, km q) ≤ 2))
    · exact embeds_alpha_three_of_singleton_parents hn D hW hD G hV hG hSemi hk5 hcore2 hSing hCond
    · by_cases hkp3 : (∑ p ∈ Cset, kp p) = 3
      · exact embeds_alpha_three_singleton_three_out hn D hW hD G hV hG hSemi hcore2
          hk56 hPureSing hkp3
      · have hkm3 : (∑ q ∈ Cset, km q) = 3 := by omega
        apply hEmbeds_of_rev
        refine embeds_alpha_three_singleton_three_out hn Drev hW hDrev Grev hV hGrev hSemi_rev
          (by rw [hLrev_eq]; exact hcore2) (by dsimp only; rw [hLrev_eq]; exact hk56) ?_ ?_
        · dsimp only; rw [hLrev_eq, hCrev_eq]
          intro p hp
          rw [hkp_rev, hkm_rev, Nat.add_comm]
          exact hPureSing p hp
        · dsimp only; rw [hLrev_eq, hCrev_eq]
          have hcongr : (∑ p ∈ Cset, (Lset.filter (fun l => Drev.Adj p l)).card) =
              ∑ p ∈ Cset, km p := Finset.sum_congr rfl fun p _ => hkp_rev p
          rw [hcongr, hkm3]

/-- **Complete IH-Free `[n - 4, n + 1]` Band Theorem (All `n ≥ 7`)**:
Every oriented tree `D` on `n ≥ 7` vertices with `k > 4` leaves and `n - k ≥ 2` core vertices
embeds in EVERY tournament `G` on `2n - 2` vertices whose out-degrees all lie in `[n - 4, n + 1]`! -/
theorem embeds_band_alpha_three_all {n : ℕ} (hn : 7 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hBand : ∀ x : V, n ≤ (Finset.univ.filter (fun u : V => G.Adj x u)).card + 4 ∧
                      (Finset.univ.filter (fun u : V => G.Adj x u)).card ≤ n + 1)
    (hk : 4 < (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    Embeds D G := by
  have hSemi : ∀ v : V, n - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                        n - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v
    have hb := hBand v
    have heq : Finset.univ.filter (fun u : V => G.Adj v u) = Finset.univ.filter (G.Adj v) := by
      ext u; simp
    rw [heq] at hb
    have hsum := degree_sum_finset hG Finset.univ v (Finset.mem_univ v)
    simp only [Finset.card_univ, hV] at hsum
    change (Finset.univ.filter (G.Adj v)).card +
        (Finset.univ.filter (fun u => G.Adj u v)).card = 2 * n - 2 - 1 at hsum
    omega
  exact embeds_alpha_three_of_semideg hn D hW hD G hV hG hSemi (by omega) hcore2

end SumnerHallMaster
