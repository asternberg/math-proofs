import AnalyticOrderTen

/-!
# Centroid argument at order eleven

The branch demands at a centroid or one of its nearby vertices fit a low and a high
outdegree available in the host tournament.
-/

namespace SumnerOrderEleven

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture SumnerLowDegree SumnerOrderTen

private lemma exists_centroid_of_le {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) {b : ℕ} (hW : Fintype.card W ≤ 2 * b + 1) :
    ∃ c, ∀ w, T.Adj c w → bs T c w ≤ b := by
  by_contra h
  push Not at h
  have key : ∀ k c w, T.Adj c w → b < bs T c w → bs T c w = k → False := by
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
  exact key _ c w hcw hw rfl

private lemma side_small_three {x a M : ℕ} (hx : x ≤ 3) : SideOK 4 x a M 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private lemma side_small_four {x a : ℕ} (hx : x ≤ 4) : SideOK 4 x a 3 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private lemma side_small_five {x a : ℕ} (hx : x ≤ 5) : SideOK 5 x a 3 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private lemma side_medium {x a : ℕ} (hx : x ≤ 6) : SideOK 8 x a 5 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private lemma side_upto_nine {x a M : ℕ} (hx : x ≤ 9) (hM : M ≤ 5) : SideOK 11 x a M 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private lemma side_ten_three_branches {x a : ℕ} (hx : x = 10) (ha : 3 ≤ a) : SideOK 11 x a 5 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ hp2 _ _ _ _ _ _ _ _
  have := hp2 (by omega)
  omega

private lemma side_upto_ten {x a M : ℕ} (hx : x ≤ 10) (hM : M ≤ 5) : SideOK 13 x a M 0 := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private lemma side_with_large_branch {K x a b : ℕ} (hx : x ≤ 10) (hK : 10 ≤ K)
    (hbig : 2 * b ≤ K + 2) (hrest : 20 ≤ K + 2 + b) : SideOK K x a b b := by
  intro d0 d1 d2 d3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  omega

private structure Context {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) [DecidableRel D.Adj] (G : Digraph V) [DecidableRel G.Adj]
    (T : SimpleGraph W) (vlo vhi : V) : Prop where
  ih : lowdeg_IH 11
  hW : Fintype.card W = 11
  hT : T.IsTree
  hO : D.IsOrientation T
  hG : G.IsTournament
  hV : Fintype.card V = 20
  deg4 : ∀ t : W, #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4
  lo : 4 ≤ #{u | G.Adj vlo u} ∧ #{u | G.Adj vlo u} ≤ 6
  hi : 11 ≤ #{u | G.Adj vhi u} ∧ #{u | G.Adj vhi u} ≤ 15

section Dispatch

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} {vlo vhi : V}

private lemma Context.lo_in (C : Context D G T vlo vhi) : 13 ≤ #{u | G.Adj u vlo} := by
  have := out_add_in C.hG vlo
  have := C.lo.2
  have := C.hV
  omega

private lemma Context.hi_in (C : Context D G T vlo vhi) : 4 ≤ #{u | G.Adj u vhi} := by
  have := out_add_in C.hG vhi
  have := C.hi.2
  have := C.hV
  omega

private lemma Context.side_sum (C : Context D G T vlo vhi) (t : W) :
    #(outBranch D t) + #(inBranch D t) = 10 := by
  have := root_card_sum C.hT C.hO C.hW t
  omega

private lemma Context.fit (C : Context D G T vlo vhi) (t : W) (v : V) (Ko Ki Mo Lo Mi Li : ℕ)
    (hKo : Ko ≤ #{u | G.Adj v u}) (hKi : Ki ≤ #{u | G.Adj u v})
    (hMo : ∀ w, D.Adj t w → bs T t w ≤ Mo) (hLo : Lo = 0 ∨ ∃ w, D.Adj t w ∧ Lo ≤ bs T t w)
    (hMi : ∀ w, D.Adj w t → bs T t w ≤ Mi) (hLi : Li = 0 ∨ ∃ w, D.Adj w t ∧ Li ≤ bs T t w)
    (hso : SideOK Ko #(outBranch D t) #{w | D.Adj t w} Mo Lo)
    (hsi : SideOK Ki #(inBranch D t) #{w | D.Adj w t} Mi Li) : Embeds D G := by
  have := C.deg4 t
  exact embeds_of_root_numeric C.ih C.hT C.hO C.hW C.hG t v Ko Ki Mo Lo Mi Li hKo hKi
    hMo hLo hMi hLi (by omega) (by omega) hso hsi

private lemma Context.fit_caps (C : Context D G T vlo vhi) (t : W) (v : V) (Ko Ki Mo Mi : ℕ)
    (hKo : Ko ≤ #{u | G.Adj v u}) (hKi : Ki ≤ #{u | G.Adj u v})
    (hMo : ∀ w, D.Adj t w → bs T t w ≤ Mo) (hMi : ∀ w, D.Adj w t → bs T t w ≤ Mi)
    (hso : SideOK Ko #(outBranch D t) #{w | D.Adj t w} Mo 0)
    (hsi : SideOK Ki #(inBranch D t) #{w | D.Adj w t} Mi 0) : Embeds D G :=
  C.fit t v Ko Ki Mo 0 Mi 0 hKo hKi hMo (Or.inl rfl) hMi (Or.inl rfl) hso hsi

private lemma Context.out_small_after_move (C : Context D G T vlo vhi) {t u : W}
    (htu : D.Adj t u) (hsize : bs T t u ≤ 4) : ∀ w, D.Adj u w → bs T u w ≤ 3 := by
  intro w huw
  have hne : w ≠ t := by rintro rfl; exact root_asymm C.hO htu huw
  have := bs_lt C.hT (C.hO.1 _ _ htu) (C.hO.1 _ _ huw) hne
  omega

private lemma Context.in_small_after_move (C : Context D G T vlo vhi) {t u : W}
    (htu : D.Adj u t) (hsize : bs T t u ≤ 4) : ∀ w, D.Adj w u → bs T u w ≤ 3 := by
  intro w hwu
  have hne : w ≠ t := by rintro rfl; exact root_asymm C.hO htu hwu
  have := bs_lt C.hT (C.hO.1 _ _ htu).symm (C.hO.1 _ _ hwu).symm hne
  omega

private lemma Context.fit_back_in (C : Context D G T vlo vhi) {t u : W} (htu : D.Adj t u)
    {s K : ℕ} (hs : bs T t u = s) (hs5 : s ≤ 5)
    (hsmall : ∀ w, D.Adj u w → bs T u w ≤ 3) (hK : K ≤ #{w | G.Adj w vlo})
    (h10 : 10 ≤ K) (hlarge : 2 * (11 - s) ≤ K + 2) (hrest : 20 ≤ K + 2 + (11 - s)) :
    Embeds D G := by
  have ht : T.Adj t u := C.hO.1 _ _ htu
  have hadd := bs_add C.hT ht
  rw [C.hW, hs] at hadd
  have hB : bs T u t = 11 - s := by omega
  have hy := bs_le_in C.hO htu
  have hsum := C.side_sum u
  have hMi : ∀ w, D.Adj w u → bs T u w ≤ 11 - s := by
    intro w hw
    by_cases hwt : w = t
    · rw [hwt, hB]
    · have := bs_lt C.hT ht (C.hO.1 _ _ hw).symm hwt
      omega
  exact C.fit u vlo 4 K 3 0 (11 - s) (11 - s) C.lo.1 hK hsmall (Or.inl rfl)
    hMi (Or.inr ⟨t, htu, by omega⟩) (side_small_four (by omega))
    (side_with_large_branch (by omega) h10 hlarge hrest)

private lemma Context.fit_back_out (C : Context D G T vlo vhi) {t u : W} (htu : D.Adj u t)
    {s K : ℕ} (hs : bs T t u = s) (hs5 : s ≤ 5)
    (hsmall : ∀ w, D.Adj w u → bs T u w ≤ 3) (hK : K ≤ #{w | G.Adj vhi w})
    (h10 : 10 ≤ K) (hlarge : 2 * (11 - s) ≤ K + 2) (hrest : 20 ≤ K + 2 + (11 - s)) :
    Embeds D G := by
  have ht : T.Adj t u := (C.hO.1 _ _ htu).symm
  have hadd := bs_add C.hT ht
  rw [C.hW, hs] at hadd
  have hB : bs T u t = 11 - s := by omega
  have hx := bs_le_out C.hO htu
  have hsum := C.side_sum u
  have hMo : ∀ w, D.Adj u w → bs T u w ≤ 11 - s := by
    intro w hw
    by_cases hwt : w = t
    · rw [hwt, hB]
    · have := bs_lt C.hT ht (C.hO.1 _ _ hw) hwt
      omega
  exact C.fit u vhi K 4 (11 - s) (11 - s) 3 0 hK C.hi_in hMo
    (Or.inr ⟨t, htu, by omega⟩) hsmall (Or.inl rfl)
    (side_with_large_branch (by omega) h10 hlarge hrest) (side_small_four (by omega))

private lemma Context.move_four_in (C : Context D G T vlo vhi) {t u : W}
    (htu : D.Adj t u) (hsize : bs T t u = 4) : Embeds D G :=
  C.fit_back_in htu hsize (by omega) (C.out_small_after_move htu (by omega))
    (show 12 ≤ #{w | G.Adj w vlo} from le_trans (by omega) C.lo_in) (by omega) (by omega) (by omega)

private lemma Context.move_four (C : Context D G T vlo vhi) {t u : W}
    (htu : T.Adj t u) (hsize : bs T t u = 4) (hhi : 12 ≤ #{w | G.Adj vhi w}) : Embeds D G := by
  rcases SumnerFewExc.adj_or_rev_orient C.hO htu with h | h
  · exact C.move_four_in h hsize
  · exact C.fit_back_out h hsize (by omega) (C.in_small_after_move h (by omega)) hhi
      (by omega) (by omega) (by omega)

private lemma Context.move_five (C : Context D G T vlo vhi) {t u : W}
    (htu : T.Adj t u) (hsize : bs T t u = 5) (hhi : 12 ≤ #{w | G.Adj vhi w}) : Embeds D G := by
  by_cases h4 : ∃ w, T.Adj u w ∧ bs T u w = 4
  · obtain ⟨w, huw, hw⟩ := h4
    exact C.move_four huw hw hhi
  have hsmall : ∀ w, T.Adj u w → w ≠ t → bs T u w ≤ 3 := by
    intro w huw hne
    have := bs_lt C.hT htu huw hne
    have hne4 : bs T u w ≠ 4 := fun he => h4 ⟨w, huw, he⟩
    omega
  rcases SumnerFewExc.adj_or_rev_orient C.hO htu with h | h
  · have ho : ∀ w, D.Adj u w → bs T u w ≤ 3 := by
      intro w hw
      have hne : w ≠ t := by rintro rfl; exact root_asymm C.hO h hw
      exact hsmall w (C.hO.1 _ _ hw) hne
    exact C.fit_back_in h hsize (by omega) ho
      (show 12 ≤ #{w | G.Adj w vlo} from le_trans (by omega) C.lo_in)
      (by omega) (by omega) (by omega)
  · have hi : ∀ w, D.Adj w u → bs T u w ≤ 3 := by
      intro w hw
      have hne : w ≠ t := by rintro rfl; exact root_asymm C.hO h hw
      exact hsmall w (C.hO.1 _ _ hw).symm hne
    exact C.fit_back_out h hsize (by omega) hi hhi (by omega) (by omega) (by omega)

private lemma Context.move_three (C : Context D G T vlo vhi) {t u : W}
    (htu : T.Adj t u) (hsize : bs T t u = 3) (hlo : 14 ≤ #{w | G.Adj w vlo})
    (hhi : 14 ≤ #{w | G.Adj vhi w}) : Embeds D G := by
  rcases SumnerFewExc.adj_or_rev_orient C.hO htu with h | h
  · exact C.fit_back_in h hsize (by omega) (C.out_small_after_move h (by omega)) hlo
      (by omega) (by omega) (by omega)
  · exact C.fit_back_out h hsize (by omega) (C.in_small_after_move h (by omega)) hhi
      (by omega) (by omega) (by omega)

private lemma Context.centroid_out_ten (C : Context D G T vlo vhi) (c : W)
    (hc : ∀ w, T.Adj c w → bs T c w ≤ 5) (hx : #(outBranch D c) = 10) : Embeds D G := by
  have hMo : ∀ w, D.Adj c w → bs T c w ≤ 5 := fun w h => hc w (C.hO.1 _ _ h)
  have hMi : ∀ w, D.Adj w c → bs T c w ≤ 5 := fun w h => hc w (C.hO.1 _ _ h).symm
  have hy := C.side_sum c
  have hdeg := C.deg4 c
  by_cases ha : 3 ≤ #{w | D.Adj c w}
  · exact C.fit_caps c vhi 11 4 5 5 C.hi.1 C.hi_in hMo hMi
      (side_ten_three_branches hx ha) (side_small_three (by omega))
  · obtain ⟨_, d, _, _, _, hsort, hsum, _, hzero, _, hbranch⟩ := out_data C.hT C.hO c
    have htotal := hsum (by omega)
    have hpos : 0 < #{w | D.Adj c w} := by
      by_contra! hn
      have h0 := hzero 0 (by omega)
      have h1 := hzero 1 (by omega)
      have h2 := hzero 2 (by omega)
      have h3 := hzero 3 (by omega)
      omega
    obtain ⟨u, hu, hd⟩ := hbranch 0 hpos
    have hcap := hMo u hu
    have h2 := hzero 2 (by omega)
    have h3 := hzero 3 (by omega)
    have hu5 : bs T c u = 5 := by have := hsort.1; omega
    by_cases h4 : ∃ w, D.Adj u w ∧ bs T u w = 4
    · obtain ⟨w, huw, hw⟩ := h4
      exact C.move_four_in huw hw
    · have hsmall : ∀ w, D.Adj u w → bs T u w ≤ 3 := by
        intro w huw
        have hne : w ≠ c := by rintro rfl; exact root_asymm C.hO hu huw
        have := bs_lt C.hT (C.hO.1 _ _ hu) (C.hO.1 _ _ huw) hne
        have hne4 : bs T u w ≠ 4 := fun he => h4 ⟨w, huw, he⟩
        omega
      exact C.fit_back_in hu hu5 (by omega) hsmall
        (show 12 ≤ #{w | G.Adj w vlo} from le_trans (by omega) C.lo_in)
        (by omega) (by omega) (by omega)

private lemma three_branches_of_size_five {a d0 d1 d2 d3 : ℕ} (h0 : d0 ≤ 2) (h1 : d1 ≤ d0)
    (htot : d0 + d1 + d2 + d3 = 5) (hz2 : a ≤ 2 → d2 = 0) (hz3 : a ≤ 3 → d3 = 0) :
    3 ≤ a := by
  by_contra! ha
  have h2 := hz2 (by omega)
  have h3 := hz3 (by omega)
  omega

private lemma Context.has_three_branch (C : Context D G T vlo vhi) (c : W)
    (hc : ∀ w, T.Adj c w → bs T c w ≤ 3)
    (hx : #(outBranch D c) = 5) (hy : #(inBranch D c) = 5) :
    ∃ w, T.Adj c w ∧ bs T c w = 3 := by
  by_contra h3
  have h2 : ∀ w, T.Adj c w → bs T c w ≤ 2 := by
    intro w hw
    have hne : bs T c w ≠ 3 := fun he => h3 ⟨w, hw, he⟩
    have := hc w hw
    omega
  have hdeg := C.deg4 c
  obtain ⟨_, d, _, _, _, osort, osum, _, ozero, _, obranch⟩ := out_data C.hT C.hO c
  obtain ⟨_, e, _, _, _, isort, isum, _, izero, _, ibranch⟩ := in_data C.hT C.hO c
  have hd0 : d 0 ≤ 2 := by
    rcases Nat.eq_zero_or_pos #{w | D.Adj c w} with h | h
    · rw [ozero 0 (by omega)]
      omega
    · obtain ⟨w, hw, hd⟩ := obranch 0 h
      exact hd ▸ h2 w (C.hO.1 _ _ hw)
  have he0 : e 0 ≤ 2 := by
    rcases Nat.eq_zero_or_pos #{w | D.Adj w c} with h | h
    · rw [izero 0 (by omega)]
      omega
    · obtain ⟨w, hw, he⟩ := ibranch 0 h
      exact he ▸ h2 w (C.hO.1 _ _ hw).symm
  have ho3 := three_branches_of_size_five hd0 osort.1 ((osum (by omega)).symm.trans hx) (ozero 2) (ozero 3)
  have hi3 := three_branches_of_size_five he0 isort.1 ((isum (by omega)).symm.trans hy) (izero 2) (izero 3)
  omega

private lemma Context.centroid_small_branches (C : Context D G T vlo vhi) (c : W)
    (hc : ∀ w, T.Adj c w → bs T c w ≤ 3)
    (hxlo : 4 ≤ #(outBranch D c)) (hxhi : #(outBranch D c) ≤ 6) : Embeds D G := by
  have hMo : ∀ w, D.Adj c w → bs T c w ≤ 3 := fun w h => hc w (C.hO.1 _ _ h)
  have hMi : ∀ w, D.Adj w c → bs T c w ≤ 3 := fun w h => hc w (C.hO.1 _ _ h).symm
  have hxy := C.side_sum c
  by_cases hx4 : #(outBranch D c) = 4
  · exact C.fit_caps c vlo 4 13 3 3 C.lo.1 C.lo_in hMo hMi
      (side_small_four (by omega)) (side_upto_ten (by omega) (by omega))
  by_cases hx6 : #(outBranch D c) = 6
  · exact C.fit_caps c vhi 11 4 3 3 C.hi.1 C.hi_in hMo hMi
      (side_upto_nine (by omega) (by omega)) (side_small_four (by omega))
  have hx5 : #(outBranch D c) = 5 := by omega
  have hy5 : #(inBranch D c) = 5 := by omega
  by_cases hlo5 : 5 ≤ #{u | G.Adj vlo u}
  · exact C.fit_caps c vlo 5 5 3 3 hlo5 (le_trans (by omega) C.lo_in) hMo hMi
      (side_small_five (by omega)) (side_small_five (by omega))
  by_cases hhi5 : 5 ≤ #{u | G.Adj u vhi}
  · exact C.fit_caps c vhi 5 5 3 3 (le_trans (by omega) C.hi.1) hhi5 hMo hMi
      (side_small_five (by omega)) (side_small_five (by omega))
  obtain ⟨w, hcw, hw⟩ := C.has_three_branch c hc hx5 hy5
  have hl := out_add_in C.hG vlo
  have hh := out_add_in C.hG vhi
  have := C.hV
  exact C.move_three hcw hw (by omega) (by omega)

private theorem Context.embeds (C : Context D G T vlo vhi) : Embeds D G := by
  obtain ⟨c, hc5⟩ := exists_centroid_of_le C.hT (b := 5) (by have := C.hW; omega)
  have hMo : ∀ w, D.Adj c w → bs T c w ≤ 5 := fun w h => hc5 w (C.hO.1 _ _ h)
  have hMi : ∀ w, D.Adj w c → bs T c w ≤ 5 := fun w h => hc5 w (C.hO.1 _ _ h).symm
  have hxy := C.side_sum c
  by_cases h3 : #(outBranch D c) ≤ 3
  · exact C.fit_caps c vlo 4 13 5 5 C.lo.1 C.lo_in hMo hMi
      (side_small_three h3) (side_upto_ten (by omega) (by omega))
  by_cases h10 : #(outBranch D c) = 10
  · exact C.centroid_out_ten c hc5 h10
  by_cases h7 : 7 ≤ #(outBranch D c)
  · exact C.fit_caps c vhi 11 4 5 5 C.hi.1 C.hi_in hMo hMi
      (side_upto_nine (by omega) (by omega)) (side_small_three (by omega))
  by_cases hhi12 : 12 ≤ #{u | G.Adj vhi u}
  · by_cases h4 : ∃ w, T.Adj c w ∧ bs T c w = 4
    · obtain ⟨w, hw, hbw⟩ := h4
      exact C.move_four hw hbw hhi12
    by_cases h5 : ∃ w, T.Adj c w ∧ bs T c w = 5
    · obtain ⟨w, hw, hbw⟩ := h5
      exact C.move_five hw hbw hhi12
    have hc3 : ∀ w, T.Adj c w → bs T c w ≤ 3 := by
      intro w hw
      have hne4 : bs T c w ≠ 4 := fun he => h4 ⟨w, hw, he⟩
      have hne5 : bs T c w ≠ 5 := fun he => h5 ⟨w, hw, he⟩
      have := hc5 w hw
      omega
    exact C.centroid_small_branches c hc3 (by omega) (by omega)
  · have hh := out_add_in C.hG vhi
    have := C.hV
    exact C.fit_caps c vhi 8 8 5 5 (le_trans (by omega) C.hi.1) (by omega) hMo hMi
      (side_medium (by omega)) (side_medium (by omega))

end Dispatch

/-- The extreme host scores suffice for the centroid argument at order eleven. -/
theorem embeds_eleven_extremes (ih : SumnerLowDegree.lowdeg_IH 11)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = 11) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 20) (hG : G.IsTournament)
    (hdeg4 : ∀ t : W, #{w | D.Adj t w} + #{w | D.Adj w t} ≤ 4) (vlo vhi : V)
    (hlo : 4 ≤ #{u | G.Adj vlo u} ∧ #{u | G.Adj vlo u} ≤ 6)
    (hhi : 11 ≤ #{u | G.Adj vhi u} ∧ #{u | G.Adj vhi u} ≤ 15) : Embeds D G := by
  obtain ⟨T, hT, hO⟩ := hD
  exact Context.embeds (D := D) (G := G) (T := T) (vlo := vlo) (vhi := vhi)
    ⟨ih, hW, hT, hO, hG, hV, hdeg4, hlo, hhi⟩

end SumnerOrderEleven
