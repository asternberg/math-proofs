# Sumner Codebase & Proof Audit (`open-math-agents`)

## Summary of Upstream Proved Theorems in Lean 4
- **`variants.el_sahili.lean` (1,600 lines)**: El Sahili (2004) $3n-3$ bound for all $n \ge 2$.
- **`variants.sharp.lean` (30 lines)**: Out-star on $n$ fails in regular $(2n-3)$-tournament.
- **`R1.lean` (4,827 lines)**: Non-2-strong reduction (`twoStrong_reduction`), local median order (`exists_median_order`), greedy out-branching (`greedy_out_branching_embeds`), Heart $h \le 2$, $n - k \le 3$ (all $n \le 5$).
- **`R1.H1.lean` (4,008 lines)**: Sharpened Dross-Havet (`3k <= n + 3` unconditionally, AND `3k <= n + 4` for all non-antidirected trees via `embeds_dross_havet_non_antidirected`!), plus $(n, k) = (8, 4)$ antidirected $P_4$-core.
- **`R1.H2.lean` (412 lines)**: Reid-Wormald (1983) for all near-regular $(2n-2)$-tournaments (`embeds_rooted_of_minDeg_ge`).
- **`R1.H3.R1.lean` (6,820 lines) + `R1.H3.R1.H1.lean` (5,464 lines)**: Heart $h = 3$ and Heart $h = 4$ in no-source/no-sink $(2n-2)$-tournaments, proving $n - k = 4 \implies h \le 4$ and eliminating all $n \le 9$.
- **`R1.H3.R1.H2.lean` (2,378 lines)**: $3k \le n + 3$ in `R1.H3`.
- **`R1.H3.R1.H3.R1.lean` (645 lines)**: Proves `H1` ($|B| < k$, fewer exceptional vertices than leaves); `H2` ($|B| \ge k$) open.
- **`R1.H3.R1.H3.R2.lean` (584 lines)**: Proves `H1` (directed-path hearts of arbitrary length with $s^+ + s^- \le n + a + b$); `H2` open.
- **`R4.lean` (356 lines)**: Restores strong induction $\forall m < n$ on the open core + proves leaf absorption/domination (`embeds_of_absorbing_leaves`, `embeds_of_dominating_leaves`).
- **`R4.H2.R1.lean` (350 lines)**: Proves single-vertex chunk split (`embeds_of_split`); splits remaining open core into `H1` (almost-regular band $d^+(x) \in [n-4, n+1]$) and `H2` ($\exists x$ outside $[n-4, n+1]$).
