import OrderEleven
import OrderElevenReduction

/-! # Sumner's conjecture through order eleven -/
namespace SumnerOrderEleven
open Digraph SumnerUniversalTournamentConjecture

/-- Every tournament on twenty vertices contains every oriented tree on eleven vertices. -/
theorem sumner_order_eleven
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = 11) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 20) (hG : G.IsTournament) : Embeds D G :=
  sumner_order_eleven_of_extremes (fun ih _ _ _ _ _ hW hD _ _ _ _ _ hV hG h4 lo hi hLo hHi =>
    embeds_eleven_extremes ih hW hD hV hG h4 lo hi hLo hHi) D hW hD G hV hG

/-- Sumner's exact tournament size suffices at every order from two through eleven. -/
theorem sumner_through_eleven :
    ∀ (n : ℕ), 2 ≤ n → n ≤ 11 →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2*n-2 → G.IsTournament → Embeds D G := by
  intro n hn hu W _ _ D _ hW hD V _ _ G _ hV hG
  by_cases small : n ≤ 10
  · exact SumnerOrderTen.sumner_through_ten n hn small D hW hD G hV hG
  · have eleven : n = 11 := by omega
    subst eleven
    exact sumner_order_eleven D hW hD G hV hG

end SumnerOrderEleven
