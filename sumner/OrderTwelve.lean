import SumnerThroughEleven
import OrderTwelveProfiles

/-! The order-twelve centroid step. The smallest neighborhood may still have
only four vertices. The mixed-branch-excess reduction makes a two-move
certificate sufficient at this order. -/

namespace SumnerOrderTwelve

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open SumnerLowDegree SumnerOrderTen

private lemma exists_centroid {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) (hW : Fintype.card W = 12) :
    ∃ c, ∀ w, T.Adj c w → bs T c w ≤ 6 := by
  by_contra h
  push Not at h
  have impossible : ∀ k c w, T.Adj c w → 6 < bs T c w → bs T c w = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro c w hcw hb hk
      obtain ⟨u, hwu, hu⟩ := h w
      have huc : u ≠ c := by
        rintro rfl
        have := bs_add hT hcw
        omega
      have := bs_lt hT hcw hwu huc
      exact ih _ (by omega) w u hwu hu rfl
  obtain ⟨c⟩ := hT.connected.nonempty
  obtain ⟨w, hcw, hw⟩ := h c
  exact impossible _ c w hcw hw rfl

private lemma pure_out_five (ih : lowdeg_IH 12)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = 12) (hG : G.IsTournament) (t : W) (v : V)
    (hzero : #{w | D.Adj w t} = 0) (ht : 5 ≤ #{w | D.Adj t w})
    (hv : 12 ≤ #{u | G.Adj v u}) : Embeds D G := by
  classical
  have hno (w : W) : ¬ D.Adj w t := by
    intro hadj
    have : 0 < #{z | D.Adj z t} := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩
    omega
  have hIn (w : W) : w ∉ inBranch D t := by
    intro hw
    obtain ⟨_, q, hq, _⟩ := (root_mem_inBranch hO t w).mp hw
    exact hno q hq
  have hcardIn : #(inBranch D t) = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem hIn)
  have hcardOut : #(outBranch D t) = 11 := by
    have := root_card_sum hT hO hW t
    omega
  obtain ⟨S, labels, hs, hlabels, hsame, hc⟩ := exists_branch_labeling hT t
    (univ.filter (D.Adj t)) (fun w hw => hO.1 _ _ (mem_filter.mp hw).2)
  have he : S = outBranch D t := by
    ext w
    rw [hs, root_mem_outBranch hO]
    simp only [mem_filter, mem_univ, true_and]
  rw [he] at hlabels hc
  have cap : max #(outBranch D t) (2 * #(outBranch D t) - 2 * #{w | D.Adj t w}) ≤ 12 := by
    rw [hcardOut]
    exact max_le (by decide) (by omega)
  refine embeds_of_root_fit ih hW ⟨T,hT,hO⟩ hG t v labels (fun _ => 0)
    hlabels (fun w => by simp [hIn w])
    (fun _ _ hab => hsame _ _ (hO.1 _ _ hab)) (by simp)
    12 0 hv (by omega) ?_ ?_
  · intro i hi
    have h := hc i hi
    exact ⟨h.1.trans (Nat.add_le_add_right cap 2), h.2.trans cap⟩
  · intro i hi
    simp [show (0 : ℕ) ≠ i by omega]

private def sizes (d : ℕ → ℕ) (a : ℕ) : List ℕ := [d 0, d 1, d 2, d 3].take a

private lemma sizes_length (d : ℕ → ℕ) {a : ℕ} (ha : a ≤ 4) : (sizes d a).length = a := by
  simpa [sizes] using min_eq_left ha

private lemma sizes_sum (d : ℕ → ℕ) {a : ℕ} (ha : a ≤ 4)
    (hz : ∀ j, a ≤ j → d j = 0) : (sizes d a).sum = d 0 + d 1 + d 2 + d 3 := by
  interval_cases a <;> simp [sizes, hz, Nat.add_assoc]

private lemma sizes_sorted (d : ℕ → ℕ) (a : ℕ) (h1 : d 1 ≤ d 0) (h2 : d 2 ≤ d 1)
    (h3 : d 3 ≤ d 2) : (sizes d a).Pairwise (fun a b => b ≤ a) := by
  have hs : [d 0,d 1,d 2,d 3].Pairwise (fun x y => y ≤ x) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    grind
  exact hs.take

private lemma sizes_get (d : ℕ → ℕ) {a j : ℕ} (hj : j < 4)
    (hz : ∀ j, a ≤ j → d j = 0) : ((sizes d a)[j]?).getD 0 = d j := by
  by_cases h : j < a
  · unfold sizes
    rw [List.getElem?_take_of_lt h]
    interval_cases j <;> rfl
  · have he : a ≤ j := by omega
    rw [sizes, List.getElem?_take_eq_none he, hz j he]
    rfl

private lemma sizes_head (d : ℕ → ℕ) {a : ℕ} (ha : a ≤ 4)
    (hz : ∀ j, a ≤ j → d j = 0) : (sizes d a).headD 0 = d 0 := by
  interval_cases a <;> simp [sizes, hz]

private lemma sizes_mem (d : ℕ → ℕ) {a b : ℕ} (ha : a ≤ 4)
    (hz : ∀ j, a ≤ j → d j = 0) (hb : b ∈ sizes d a) :
    ∃ j, j < a ∧ d j = b := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hb
  have hj' : j < a := by rwa [sizes_length d ha] at hj
  refine ⟨j,hj',?_⟩
  have h := sizes_get d (hj'.trans_le ha) hz
  rw [List.getElem?_eq_getElem hj, he] at h
  exact h.symm

private structure Realizes {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (D : Digraph W) [DecidableRel D.Adj]
    (G : Digraph V) [DecidableRel G.Adj] (t : W) (p : Profile.Shape) : Prop where
  member : p ∈ Profile.profiles
  outUpper : ∀ w, D.Adj t w → bs T t w ≤ p.1.headD 0
  inUpper : ∀ w, D.Adj w t → bs T t w ≤ p.2.headD 0
  outWitness : ∀ b ∈ p.1, ∃ w, D.Adj t w ∧ bs T t w = b
  inWitness : ∀ b ∈ p.2, ∃ w, D.Adj w t ∧ bs T t w = b
  embed : ∀ v : V, Profile.fits p #{u | G.Adj v u} → Embeds D G

set_option maxHeartbeats 1000000 in
private theorem profile_at (ih : lowdeg_IH 12)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = 12) (hV : Fintype.card V = 22) (hG : G.IsTournament) (t : W)
    (hdeg : #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4)
    (hexc : 1 ≤ #{w | D.Adj t w} → 1 ≤ #{w | D.Adj w t} →
      #{w | D.Adj t w} + #{w | D.Adj w t} <
      (#(outBranch D t) - 2 * #{w | D.Adj t w}) +
      (#(inBranch D t) - 2 * #{w | D.Adj w t})) :
    ∃ p, Realizes T D G t p := by
  classical
  obtain ⟨ρo, d, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := out_data hT hO t
  obtain ⟨ρi, e, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := in_data hT hO t
  have ha : #{w | D.Adj t w} ≤ 4 := by omega
  have hb : #{w | D.Adj w t} ≤ 4 := by omega
  let A := sizes d #{w | D.Adj t w}
  let B := sizes e #{w | D.Adj w t}
  have hAl : A.length = #{w | D.Adj t w} := sizes_length d ha
  have hBl : B.length = #{w | D.Adj w t} := sizes_length e hb
  have hAs : A.sum = #(outBranch D t) := (sizes_sum d ha o7).trans (o5 ha).symm
  have hBs : B.sum = #(inBranch D t) := (sizes_sum e hb i7).trans (i5 hb).symm
  have hsum : A.sum + B.sum = 11 := by rw [hAs, hBs]; exact root_card_sum hT hO hW t
  have hAs11 : A.sum ≤ 11 := by omega
  have hBs11 : B.sum ≤ 11 := by omega
  have Apos : ∀ b ∈ A, 0 < b := by
    intro b hx
    obtain ⟨j, hj, rfl⟩ := sizes_mem d ha o7 hx
    exact o6 j hj
  have Bpos : ∀ b ∈ B, 0 < b := by
    intro b hx
    obtain ⟨j, hj, rfl⟩ := sizes_mem e hb i7 hx
    exact i6 j hj
  have admissible : Profile.admissible (A,B) := by
    change A.length + B.length ≤ 4 ∧ (0 < A.length → 0 < B.length → _)
    rw [hAl, hBl, hAs, hBs]
    exact ⟨hdeg, hexc⟩
  refine ⟨(A,B), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply Profile.mem_profiles hsum (sizes_sorted d _ o4.1 o4.2.1 o4.2.2)
      (sizes_sorted e _ i4.1 i4.2.1 i4.2.2) ?_ ?_ admissible
    · exact fun b h => ⟨Apos b h, (List.le_sum_of_mem h).trans hAs11⟩
    · exact fun b h => ⟨Bpos b h, (List.le_sum_of_mem h).trans hBs11⟩
  · intro w hw
    rw [show A.headD 0 = d 0 from sizes_head d ha o7]
    exact o8 w hw
  · intro w hw
    rw [show B.headD 0 = e 0 from sizes_head e hb i7]
    exact i8 w hw
  · intro b h
    obtain ⟨j, hj, rfl⟩ := sizes_mem d ha o7 h
    obtain ⟨w, hw, hw'⟩ := o9 j hj
    exact ⟨w, hw, hw'.symm⟩
  · intro b h
    obtain ⟨j, hj, rfl⟩ := sizes_mem e hb i7 h
    obtain ⟨w, hw, hw'⟩ := i9 j hj
    exact ⟨w, hw, hw'.symm⟩
  · intro v h
    let Ko := #{u | G.Adj v u}
    let Ki := #{u | G.Adj u v}
    have hie := out_add_in hG v
    rw [hV] at hie
    have hiEq : 21 - Ko = Ki := by omega
    change Profile.demand A ≤ Ko ∧ Profile.demand B ≤ 21 - Ko at h
    rw [hiEq] at h
    have ho := h.1
    have hi := h.2
    simp only [Profile.demand, max_le_iff, hAs,
      show A[0]?.getD 0 = d 0 from sizes_get d (by decide) o7,
      show A[1]?.getD 0 = d 1 from sizes_get d (by decide) o7,
      show A[2]?.getD 0 = d 2 from sizes_get d (by decide) o7,
      show A[3]?.getD 0 = d 3 from sizes_get d (by decide) o7] at ho
    simp only [Profile.demand, max_le_iff, hBs,
      show B[0]?.getD 0 = e 0 from sizes_get e (by decide) i7,
      show B[1]?.getD 0 = e 1 from sizes_get e (by decide) i7,
      show B[2]?.getD 0 = e 2 from sizes_get e (by decide) i7,
      show B[3]?.getD 0 = e 3 from sizes_get e (by decide) i7] at hi
    exact embeds_of_root_fit ih hW ⟨T,hT,hO⟩ hG t v ρo ρi o1 i1 o2 i2 Ko Ki le_rfl le_rfl
      (o3 Ko ha ho.1 (by omega) (by omega) (by omega) (by omega))
      (i3 Ki hb hi.1 (by omega) (by omega) (by omega) (by omega))

private lemma positive_head_mem {xs : List ℕ} (h : 0 < xs.headD 0) : xs.headD 0 ∈ xs := by
  cases xs <;> simp_all

private lemma returning_in {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hW : Fintype.card W = 12)
    {t u : W} {p : Profile.Shape} (rp : Realizes T D G u p)
    (h : D.Adj t u) (hb : bs T t u ≤ 6) : p.2.headD 0 = 12 - bs T t u := by
  have htu := hO.1 _ _ h
  have hs := bs_add hT htu
  rw [hW] at hs
  have hlo := rp.inUpper t h
  obtain ⟨w, hw, hs'⟩ := rp.inWitness _ (positive_head_mem (by omega))
  by_cases he : w = t
  · subst w
    omega
  · have hsmall := bs_lt hT htu (hO.1 _ _ hw).symm he
    omega

private lemma returning_out {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hW : Fintype.card W = 12)
    {t u : W} {p : Profile.Shape} (rp : Realizes T D G u p)
    (h : D.Adj u t) (hb : bs T t u ≤ 6) : p.1.headD 0 = 12 - bs T t u := by
  have htu := (hO.1 _ _ h).symm
  have hs := bs_add hT htu
  rw [hW] at hs
  have hlo := rp.outUpper t h
  obtain ⟨w, hw, hs'⟩ := rp.outWitness _ (positive_head_mem (by omega))
  by_cases he : w = t
  · subst w
    omega
  · have hsmall := bs_lt hT htu (hO.1 _ _ hw) he
    omega

private theorem works_sound {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hW : Fintype.card W = 12)
    (p : W → Profile.Shape) (hp : ∀ t, Realizes T D G t (p t)) (lo hi : V) :
    ∀ fuel t, Profile.works #{u | G.Adj lo u} #{u | G.Adj hi u} fuel (p t) = true → Embeds D G := by
  have already (t : W) (h : decide (Profile.fits (p t) #{u | G.Adj lo u} ∨
      Profile.fits (p t) #{u | G.Adj hi u}) = true) : Embeds D G := by
    rcases of_decide_eq_true h with h | h
    · exact (hp t).embed lo h
    · exact (hp t).embed hi h
  intro fuel
  induction fuel with
  | zero =>
    intro t h
    exact already t h
  | succ fuel ih =>
    intro t h
    rw [Profile.works] at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact already t h
    · obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp h
      obtain ⟨u, hu, hu'⟩ := (hp t).outWitness b hb
      obtain ⟨hsmall, hall⟩ := Bool.and_eq_true_iff.mp hc
      have hs : (p u).2.headD 0 = 12 - b :=
        (returning_in hT hO hW (hp u) hu (by rw [hu']; exact (of_decide_eq_true hsmall).2)).trans
          (congrArg (12 - ·) hu')
      have htarget := List.all_eq_true.mp hall (p u) (hp u).member
      rw [if_pos hs] at htarget
      exact ih u htarget
    · obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp h
      obtain ⟨u, hu, hu'⟩ := (hp t).inWitness b hb
      obtain ⟨hsmall, hall⟩ := Bool.and_eq_true_iff.mp hc
      have hs : (p u).1.headD 0 = 12 - b :=
        (returning_out hT hO hW (hp u) hu (by rw [hu']; exact (of_decide_eq_true hsmall).2)).trans
          (congrArg (12 - ·) hu')
      have htarget := List.all_eq_true.mp hall (p u) (hp u).member
      rw [if_pos hs] at htarget
      exact ih u htarget

private theorem embeds_extremes (ih : lowdeg_IH 12)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hW : Fintype.card W = 12) (hD : IsOrientedTree D) (hV : Fintype.card V = 22)
    (hG : G.IsTournament) (lo hi : V) (hlo₁ : 4 ≤ #{u | G.Adj lo u})
    (hlo₂ : #{u | G.Adj lo u} ≤ 7) (hhi₁ : 12 ≤ #{u | G.Adj hi u})
    (hhi₂ : #{u | G.Adj hi u} ≤ 17) : Embeds D G := by
  classical
  by_contra fail
  have hV' : Fintype.card V = 2 * 12 - 2 := hV
  obtain ⟨T, hT, hO⟩ := id hD
  have hdeg (t : W) : #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4 := by
    by_contra! h
    by_cases hOut : #{w | D.Adj t w} = 0
    · let Dr : Digraph W := ⟨fun u v => D.Adj v u⟩
      let Gr : Digraph V := ⟨fun u v => G.Adj v u⟩
      let _ : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
      let _ : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
      apply fail
      apply lowdeg_embeds_rev
      have hOr : Dr.IsOrientation T :=
        ⟨fun a b hab => (hO.1 b a hab).symm, fun a b hab => hO.2 b a hab.symm⟩
      have hGr : Gr.IsTournament := ⟨hG.1, fun a b hab => hG.2 b a hab.symm⟩
      have hLo := out_add_in hG lo
      refine pure_out_five ih hT hOr hW hGr t lo ?_ ?_ ?_
      · exact hOut
      · change 5 ≤ #{w | D.Adj w t}; omega
      · change 12 ≤ #{u | G.Adj u lo}; omega
    · by_cases hIn : #{w | D.Adj w t} = 0
      · exact fail (pure_out_five ih hT hO hW hG t hi hIn (by omega) hhi₁)
      · exact fail (embeds_of_mixed_degree_bound (by decide) ih hW hD hV' hG t
          (Nat.pos_of_ne_zero hOut) (Nat.pos_of_ne_zero hIn) (by omega))
  have hexc (t : W) (ha : 1 ≤ #{w | D.Adj t w}) (hb : 1 ≤ #{w | D.Adj w t}) :
      #{w | D.Adj t w} + #{w | D.Adj w t} <
      (#(outBranch D t) - 2 * #{w | D.Adj t w}) +
      (#(inBranch D t) - 2 * #{w | D.Adj w t}) := by
    by_contra! h
    exact fail (embeds_of_mixed_root_excess (by decide) ih hW hD hV' hG t ha hb h)
  have profiles (t : W) : ∃ p, Realizes T D G t p :=
    profile_at ih hT hO hW hV hG t (hdeg t) (hexc t)
  choose p hp using profiles
  obtain ⟨c, hc⟩ := exists_centroid hT hW
  have hC1 : (p c).1.headD 0 ≤ 6 := by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := (hp c).outWitness _ (positive_head_mem (by omega))
    exact (not_lt_of_ge (hw' ▸ hc w (hO.1 _ _ hw))) h
  have hC2 : (p c).2.headD 0 ≤ 6 := by
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := (hp c).inWitness _ (positive_head_mem (by omega))
    exact (not_lt_of_ge (hw' ▸ hc w (hO.1 _ _ hw).symm)) h
  have hAll := Profile.centroid_certificate _ _ hlo₁ hlo₂ hhi₁ hhi₂
  unfold Profile.covers_centroids at hAll
  have hWork := List.all_eq_true.mp hAll (p c) (hp c).member
  rw [if_pos ⟨hC1, hC2⟩] at hWork
  exact fail (works_sound hT hO hW p hp lo hi 2 c hWork)

private theorem low_score (ih : lowdeg_IH 12)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hW : Fintype.card W = 12) (hD : IsOrientedTree D)
    (hk : 6 ≤ #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (hc : 2 ≤ 12 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    (hV : Fintype.card V = 22) (hG : G.IsTournament)
    (hdeg : ∀ v, 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 17)
    (lo : V) (hlo : #{u | G.Adj lo u} ≤ 7) : Embeds D G := by
  classical
  by_cases hbig : ∃ hi : V, 12 ≤ #{u | G.Adj hi u}
  · obtain ⟨hi,hhi⟩ := hbig
    exact embeds_extremes ih hW hD hV hG lo hi (hdeg lo).1 hlo hhi (hdeg hi).2
  · push Not at hbig
    let exc (v : V) := #{u | G.Adj v u} ≠ 10 ∧ #{u | G.Adj v u} ≠ 11
    have hbound (v : V) : #{u | G.Adj v u} + 2 * (if exc v then 1 else 0) ≤ 11 := by
      have hv := hbig v
      by_cases he : exc v
      · unfold exc at he
        rw [if_pos he]
        omega
      · rw [if_neg he]
        omega
    have hsum : ∑ v : V, #{u | G.Adj v u} = 231 := by
      have h := SumnerHallMaster.two_mul_sum_outDeg_finset hG (univ : Finset V)
      simp only [card_univ, hV] at h
      change 2 * (∑ v : V, #{u | G.Adj v u}) = 22 * (22 - 1) at h
      omega
    have hle : ∑ v : V, (#{u | G.Adj v u} + 2 * (if exc v then 1 else 0)) ≤ ∑ _v : V, 11 :=
      sum_le_sum (fun v _ => hbound v)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, hV, smul_eq_mul, hsum] at hle
    have hcard : ∑ v : V, (if exc v then 1 else 0) = #{v | exc v} := (card_filter _ _).symm
    rw [hcard] at hle
    have hExc : #{v | exc v} < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} := by omega
    exact SumnerFewExc.few_branch 12 D hW hD hc G hV hG hExc

set_option maxHeartbeats 1000000 in
/-- Every tournament on twenty-two vertices contains every oriented tree on twelve vertices. -/
theorem sumner_order_twelve
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = 12) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 22) (hG : G.IsTournament) : Embeds D G := by
  classical
  have ih : lowdeg_IH 12 := fun m hm hlt =>
    SumnerOrderEleven.sumner_through_eleven m hm (by omega)
  refine SumnerInduction.reduce_to_unbalanced (by decide) ih hW hD hV hG ?_
  intro noOut noIn hk hc hout
  by_cases hk6 : 6 ≤ #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  swap
  · exact ProofWork.DrossHavet.embeds_dross_havet_3k_le_n_add_3 (by decide) D hW hD G hV hG (by omega)
  have hc2 : 2 ≤ 12 - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} := (by decide : 2 ≤ 5).trans hc
  by_cases hlow : ∃ x : V, #{u | G.Adj u x} ≤ 3 ∨ #{u | G.Adj x u} ≤ 3
  · exact embeds_of_min_semidegree_le_three (by decide) ih hW hD noOut noIn hV hG hlow
  push Not at hlow
  have deg (v : V) : 4 ≤ #{u | G.Adj v u} ∧ #{u | G.Adj v u} ≤ 17 := by
    have hsum := out_add_in hG v
    have hmin := hlow v
    omega
  obtain ⟨v, hv | hv⟩ := hout
  · exact low_score ih hW hD hk6 hc2 hV hG deg v (by omega)
  · obtain ⟨T,hT,hO⟩ := id hD
    let Dr : Digraph W := ⟨fun a b => D.Adj b a⟩
    let Gr : Digraph V := ⟨fun a b => G.Adj b a⟩
    let _ : DecidableRel Dr.Adj := fun a b => inferInstanceAs (Decidable (D.Adj b a))
    let _ : DecidableRel Gr.Adj := fun a b => inferInstanceAs (Decidable (G.Adj b a))
    have hDr : IsOrientedTree Dr :=
      ⟨T, hT, ⟨fun a b h => (hO.1 b a h).symm, fun a b h => hO.2 b a h.symm⟩⟩
    have hGr : Gr.IsTournament := ⟨hG.1, fun a b h => hG.2 b a h.symm⟩
    have hDegree (w : W) : #{z | Dr.Adj w z ∨ Dr.Adj z w} =
        #{z | D.Adj w z ∨ D.Adj z w} := by
      congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and]
      exact or_comm
    have hLeaves : #{w | #{z | Dr.Adj w z ∨ Dr.Adj z w} = 1} =
        #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} := by
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, hDegree]
    apply lowdeg_embeds_rev
    refine low_score ih hW hDr (by rwa [hLeaves]) (by rwa [hLeaves]) hV hGr ?_ v ?_
    · intro u
      change 4 ≤ #{z | G.Adj z u} ∧ #{z | G.Adj z u} ≤ 17
      have hsum := out_add_in hG u
      have hmin := hlow u
      omega
    · change #{u | G.Adj u v} ≤ 7
      have hsum := out_add_in hG v
      omega

/-- Sumner's exact bound holds from order two through twelve. -/
theorem sumner_through_twelve :
    ∀ (n : ℕ), 2 ≤ n → n ≤ 12 →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G := by
  intro n hn hu W _ _ D _ hW hD V _ _ G _ hV hG
  by_cases hsmall : n ≤ 11
  · exact SumnerOrderEleven.sumner_through_eleven n hn hsmall D hW hD G hV hG
  · have e : n = 12 := by omega
    subst e
    exact sumner_order_twelve D hW hD G (by omega) hG

end SumnerOrderTwelve
