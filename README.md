# Math Proofs (`asternberg/math-proofs`)

Formal mathematical proofs, Lean 4 explorations, computational experiments, and multi-agent research logs for [LeftToSolve](https://lefttosolve.com).

## Active Target
- **Problem**: `SumnerUniversalTournamentConjecture.sumner_conjecture` — *Sumner's Universal Tournament Conjecture (1971)*: Every tournament on $2n - 2$ vertices contains every oriented tree on $n \ge 2$ vertices as a subgraph.
- **Upstream Formalization**: `FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture`
- **Official Submission Fork**: `asternberg/open-math-agents` (`/Users/assafsternberg/code/open-math-agents`)

## Checked results

Every tournament on $2n-2$ vertices contains every oriented tree of order $2\le n\le 11$. The [Lean theorem](sumner/SumnerThroughEleven.lean) and [order-eleven argument](sumner/work/order_eleven.md) are available here. To rebuild the bounded theorem, run `python3 sumner/scripts/check_structural_cases.py --module SumnerThroughEleven` with the pinned Formal Conjectures environment.

The unrestricted conjecture is open. The [combined Lean reduction](sumner/SumnerFrontier.lean) identifies one equivalent remaining case, starting at order twelve. A [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/161076) separates cyclic three-part tournaments from the remaining unbalanced hosts. The [standalone cyclic proof and checker receipt](sumner/submissions/) accompany that reduction.

## Repository Structure
- `sumner/` — Mathematical notes, computational scripts, Lean 4 helper lemmas, and subagent findings on Sumner's Conjecture and its reduction tree.
- `reports/` — Hourly HTML progress reports. Open [report.html](report.html) for the current report. The generator also keeps `reports/latest.html` and timestamped snapshots.
