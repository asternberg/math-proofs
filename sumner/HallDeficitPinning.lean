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

private lemma leaf_partition_sum {n : ℕ}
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

end SumnerHallMaster
