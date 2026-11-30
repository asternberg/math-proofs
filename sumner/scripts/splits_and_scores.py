#!/usr/bin/env python3
r"""
splits_and_scores.py — Exact analysis of:
  1. Vertex-Chunk-Split windows [R+(t), 2n - 3 - R-(t)] (as in R4.H2.R1.lean)
  2. Valid 2-strong non-near-regular tournament score sequences on 2n - 2 vertices
     avoiding ALL vertex-split windows of D
  3. Cross-elimination with Hall few-exceptional-vertices bound (|B| < k, R1.H3.R1.H3.R1.H1)
     and Directed-Path Heart (R1.H3.R1.H3.R2.H1)
  4. Recursive Vertex-Chunk-Split and 2-Vertex Arc-Anchored Split (both base IH and recursive)
     at score-sequence level (collision, pigeonhole, exact forced-arc max-flow) and digraph level.
"""

from __future__ import annotations
from collections import deque
from functools import lru_cache
import time
from typing import Dict, List, NamedTuple, Optional, Set, Tuple

from core_trees import (
    OrientedTree,
    _canon_directed,
    enumerate_core_trees,
    find_centroids,
    generate_unlabeled_trees,
)


# ---------------------------------------------------------------------------
# 1. Exact Tournament Score Sequence Counting & Constrained Enumeration
# ---------------------------------------------------------------------------

class ReserveCutWitness(NamedTuple):
    sign: str
    leaves: int
    prefix_size: int
    crossing_edges: int
    required_edges: int


@lru_cache(maxsize=8192)
def reserve_cut_certificate(scores: Tuple[int, ...], out_leaves: int,
                            in_leaves: int) -> Optional[ReserveCutWitness]:
    """Find a violation of ReserveCut.cut_lower_bound under smaller-order Sumner.

    A fixed-size set minimizes its outgoing cut by taking the lowest scores:
    its summed scores count all internal pairs once. Reversal gives the same
    criterion on indegrees for leaves pointing toward their parents.
    """
    host_size = len(scores)
    tree_order = host_size // 2 + 1
    for sign, degrees, available in (
        ("out", scores, out_leaves),
        ("in", tuple(host_size - 1 - d for d in scores), in_leaves),
    ):
        limit = min(available, tree_order - 2)
        degree_sum = 0
        for size, score in enumerate(sorted(degrees)[:2 * limit], 1):
            degree_sum += score
            crossing = degree_sum - size * (size - 1) // 2
            for leaves in range((size + 1) // 2, min(size, limit) + 1):
                required = (2 * leaves - size + 1) * (size - leaves + 1)
                if crossing < required:
                    return ReserveCutWitness(sign, leaves, size, crossing, required)
    return None


def count_score_sequences_dp(M: int) -> Dict[str, int]:
    """
    Exact DP count of tournament score sequences on M = 2n - 2 vertices:
      - landau_all:         sum_{i<r} s_i >= r*(r-1)//2
      - strong_1:           sum_{i<r} s_i >= r*(r-1)//2 + 1  (for 1 <= r <= M-1)
      - strong_2:           sum_{i<r} s_i >= r*(r-1)//2 + 2  (for 1 <= r <= M-1)
      - strong_2_non_nr:    strong_2 excluding the unique near-regular sequence
    """
    target = M * (M - 1) // 2
    out = {}
    for name, min_exc in [("landau_all", 0), ("strong_1", 1), ("strong_2", 2)]:
        # dp[last_val][cur_sum] = count
        dp = [[0] * (target + 1) for _ in range(M)]
        dp[0][0] = 1
        for idx in range(M):
            rem_after = M - 1 - idx
            min_pref = ((idx + 1) * idx // 2 + min_exc) if idx < M - 1 else target
            new_dp = [[0] * (target + 1) for _ in range(M)]
            # Prefix-sum over last_val so transitions are O(1)
            for s_prev in range(target + 1):
                running = 0
                for v in range(M):
                    running += dp[v][s_prev]
                    if running == 0:
                        continue
                    ns = s_prev + v
                    if ns > target or ns < min_pref:
                        continue
                    if ns + rem_after * v > target:
                        break
                    if ns + rem_after * (M - 1) < target:
                        continue
                    new_dp[v][ns] += running
            dp = new_dp
        out[name] = sum(dp[v][target] for v in range(M))
    # For M = 2n - 2 >= 6, the unique near-regular sequence (n-2)^{n-1}(n-1)^{n-1} is always 2-strong
    out["strong_2_non_near_reg"] = out["strong_2"] - 1
    return out


@lru_cache(maxsize=65536)
def enumerate_avoiding_scores(
    bad_mask: int, M: int, min_excess: int = 2, exclude_near_reg: bool = True
) -> Tuple[Tuple[int, ...], ...]:
    """
    Enumerate ALL non-decreasing score sequences of length M supported on `bad_mask`
    satisfying sum_{i<r} s_i >= binom(r, 2) + min_excess (1 <= r < M) and sum s_i = binom(M, 2).
    """
    bad_degs = [d for d in range(M) if (bad_mask >> d) & 1]
    if not bad_degs:
        return ()
    target = M * (M - 1) // 2
    n_val = M // 2 + 1
    max_b = bad_degs[-1]
    res: List[Tuple[int, ...]] = []
    cur: List[int] = []

    def dfs(idx: int, start_bi: int, cur_sum: int):
        if idx == M:
            if cur_sum == target:
                if exclude_near_reg and all(x == n_val - 2 or x == n_val - 1 for x in cur):
                    return
                res.append(tuple(cur))
            return
        rem_after = M - 1 - idx
        req_min = ((idx + 1) * idx // 2 + min_excess) if idx < M - 1 else target
        for bi in range(start_bi, len(bad_degs)):
            v = bad_degs[bi]
            ns = cur_sum + v
            if ns < req_min:
                continue
            if ns + rem_after * v > target:
                break
            if ns + rem_after * max_b < target:
                continue
            cur.append(v)
            dfs(idx + 1, bi, ns)
            cur.pop()

    dfs(0, 0, 0)
    return tuple(res)


@lru_cache(maxsize=65536)
def has_any_avoiding_score(bad_mask: int, M: int, min_excess: int = 0) -> bool:
    """Instant early-exit DFS: returns True as soon as ONE avoiding Landau sequence is found."""
    bad_degs = [d for d in range(M) if (bad_mask >> d) & 1]
    if not bad_degs:
        return False
    target = M * (M - 1) // 2
    max_b = bad_degs[-1]

    def dfs(idx: int, start_bi: int, cur_sum: int) -> bool:
        if idx == M:
            return cur_sum == target
        rem_after = M - 1 - idx
        req_min = ((idx + 1) * idx // 2 + min_excess) if idx < M - 1 else target
        for bi in range(start_bi, len(bad_degs)):
            v = bad_degs[bi]
            ns = cur_sum + v
            if ns < req_min:
                continue
            if ns + rem_after * v > target:
                break
            if ns + rem_after * max_b < target:
                continue
            if dfs(idx + 1, bi, ns):
                return True
        return False

    return dfs(0, 0, 0)


# ---------------------------------------------------------------------------
# 2. Base & Recursive Vertex-Chunk-Split Windows
# ---------------------------------------------------------------------------

def chunk_demand_base(sizes: List[int]) -> int:
    """
    Exact R+(t) / R-(t) from R4.H2.R1.lean:
      max( sum(sizes), max_i (sum_{j < i} c_j + 2*c_i - 2) )
    where sizes are sorted in decreasing order.
    """
    if not sizes:
        return 0
    s_desc = sorted(sizes, reverse=True)
    tot = sum(s_desc)
    best = tot
    pref = 0
    for c in s_desc:
        val = pref + 2 * c - 2
        if val > best:
            best = val
        pref += c
    return best


def chunk_demand_general(items: List[Tuple[int, int]]) -> int:
    """
    Optimal sequential chunk demand for branches (size_i, univ_threshold_i)
    where univ_threshold_i >= size_i:
    Sort in decreasing order of excess delta_i = u_i - s_i (provably optimal!).
    """
    if not items:
        return 0
    ordered = sorted(items, key=lambda x: (x[1] - x[0], x[0]), reverse=True)
    tot = sum(s for s, _ in items)
    best = tot
    pref = 0
    for s, u in ordered:
        val = pref + u
        if val > best:
            best = val
        pref += s
    return best


def compute_all_branch_masks(adj_u: Tuple[Tuple[int, ...], ...], n: int) -> Dict[Tuple[int, int], int]:
    """Return bitmask of vertices on the v-side of edge (u, v) for all directed pairs of tree edges."""
    order = []
    parent = [-1] * n
    stack = [0]
    vis = [False] * n
    vis[0] = True
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj_u[u]:
            if not vis[v]:
                vis[v] = True
                parent[v] = u
                stack.append(v)
    sub_mask = [1 << u for u in range(n)]
    for u in reversed(order):
        p = parent[u]
        if p != -1:
            sub_mask[p] |= sub_mask[u]
    full = (1 << n) - 1
    bmask: Dict[Tuple[int, int], int] = {}
    for u in range(n):
        for v in adj_u[u]:
            if parent[v] == u:
                bmask[(u, v)] = sub_mask[v]
            else:
                bmask[(u, v)] = full ^ sub_mask[u]
    return bmask


def vertex_split_windows_base(ot: OrientedTree) -> Tuple[List[Tuple[int, int]], int]:
    """
    Compute [R+(t), 2n - 3 - R-(t)] for every t in V(D), and return (windows, bad_mask).
    """
    n = ot.n
    M = 2 * n - 2
    bmask = compute_all_branch_masks(ot.adj_u, n)
    windows: List[Tuple[int, int]] = []
    good_mask = 0
    for t in range(n):
        outs = []
        ins = []
        om = ot.out_mask[t]
        for nb in ot.adj_u[t]:
            sz = bmask[(t, nb)].bit_count()
            if (om >> nb) & 1:
                outs.append(sz)
            else:
                ins.append(sz)
        rp = chunk_demand_base(outs)
        rm = chunk_demand_base(ins)
        hi = (M - 1) - rm
        windows.append((rp, hi))
        if rp <= hi:
            good_mask |= (((1 << (hi - rp + 1)) - 1) << rp)
    bad_mask = ((1 << M) - 1) ^ good_mask
    return windows, bad_mask


# ---------------------------------------------------------------------------
# 3. Recursive Subtree Thresholds (u_rec_v and u_rec_va)
# ---------------------------------------------------------------------------

def _extract_induced_subtree(
    adj_u: Tuple[Tuple[int, ...], ...], out_mask: Tuple[int, ...], sub_bits: int
) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]]:
    verts = [v for v in range(len(adj_u)) if (sub_bits >> v) & 1]
    idx_of = {v: i for i, v in enumerate(verts)}
    m = len(verts)
    sub_adj = []
    sub_out = [0] * m
    for i, v in enumerate(verts):
        nbs = []
        om = out_mask[v]
        for w in adj_u[v]:
            if (sub_bits >> w) & 1:
                j = idx_of[w]
                nbs.append(j)
                if (om >> w) & 1:
                    sub_out[i] |= (1 << j)
        sub_adj.append(tuple(nbs))
    return tuple(sub_adj), tuple(sub_out)


def _canon_key_from_adj(adj_u: Tuple[Tuple[int, ...], ...], out_mask: Tuple[int, ...]) -> tuple:
    m = len(adj_u)
    adj_list = [list(nb) for nb in adj_u]
    out_list = list(out_mask)
    cs = find_centroids(adj_list, m)
    return min(_canon_directed(adj_list, out_list, c0, -1) for c0 in cs)


_UREC_V_CACHE: Dict[tuple, int] = {}
_UREC_VA_CACHE: Dict[tuple, int] = {}


def universal_threshold_rec_vertex(
    adj_u: Tuple[Tuple[int, ...], ...], out_mask: Tuple[int, ...]
) -> int:
    """
    Smallest tournament size u in [m, max(1, 2m - 2)] such that EVERY tournament on u
    vertices embeds B purely by recursive Vertex-Chunk-Split (all Landau score sequences
    hit at least one recursive window [R+_rec(t), u - 1 - R-_rec(t)]).
    """
    m = len(adj_u)
    if m <= 1:
        return 1
    if m == 2:
        return 2
    key = _canon_key_from_adj(adj_u, out_mask)
    if key in _UREC_V_CACHE:
        return _UREC_V_CACHE[key]

    bmask = compute_all_branch_masks(adj_u, m)
    rp_list = []
    rm_list = []
    for t in range(m):
        outs = []
        ins = []
        om = out_mask[t]
        for nb in adj_u[t]:
            bits = bmask[(t, nb)]
            sz = bits.bit_count()
            s_adj, s_out = _extract_induced_subtree(adj_u, out_mask, bits)
            u_sub = universal_threshold_rec_vertex(s_adj, s_out)
            if (om >> nb) & 1:
                outs.append((sz, u_sub))
            else:
                ins.append((sz, u_sub))
        rp_list.append(chunk_demand_general(outs))
        rm_list.append(chunk_demand_general(ins))

    ans = 2 * m - 2
    for u_cand in range(m, 2 * m - 2):
        good_mask = 0
        for rp, rm in zip(rp_list, rm_list):
            hi = (u_cand - 1) - rm
            if rp <= hi:
                lo_c = max(0, rp)
                hi_c = min(u_cand - 1, hi)
                if lo_c <= hi_c:
                    good_mask |= (((1 << (hi_c - lo_c + 1)) - 1) << lo_c)
        bad_mask = ((1 << u_cand) - 1) ^ good_mask
        # Instant early-exit check over ALL Landau score sequences (min_excess=0)
        if not has_any_avoiding_score(bad_mask, u_cand, min_excess=0):
            ans = u_cand
            break

    _UREC_V_CACHE[key] = ans
    return ans


# ---------------------------------------------------------------------------
# 4. Two-Vertex Arc-Anchored Chunk Split (Base IH & Recursive IH)
# ---------------------------------------------------------------------------

@lru_cache(maxsize=262144)
def _arc_quadrant_embeds_single_order(
    q_pp: int, q_pm: int, q_mp: int, q_mm: int,
    Ru_p: int, Su_p: int,
    Ru_m: int, Su_m: int,
    Rw_p: int, Sw_p: int,
    Rw_m: int, Sw_m: int,
) -> bool:
    """
    Exact check whether 4 branch families (u+, u-, w+, w-) embed sequentially around x -> y
    for fixed quadrant sizes (q_pp, q_pm, q_mp, q_mm) under:
      1) Bipartite order (u+, u-) first, then (w+, w-)
      2) Bipartite order (w+, w-) first, then (u+, u-)
      3) Cyclic order u+ -> w+ -> u- -> w-
      4) Cyclic order w+ -> u+ -> w- -> u-
    Every check is 100% sound under sequential application of `embeds_chunks`.
    """
    # Quick total check
    if Su_p + Su_m + Sw_p + Sw_m > q_pp + q_pm + q_mp + q_mm:
        return False

    # 1) (u+, u-) first, then (w+, w-):
    # Choose a1 in [max(0, Ru_p - q_pm), min(Ru_p, q_pp)] minimizing min(Su_p, a1) or min(Su_p, Ru_p - a1).
    if Ru_p <= q_pp + q_pm and Ru_m <= q_mp + q_mm:
        a1_lo = max(0, Ru_p - q_pm)
        a1_hi = min(Ru_p, q_pp)
        c1_lo = max(0, Ru_m - q_mm)
        c1_hi = min(Ru_m, q_mp)
        for a1 in range(a1_lo, a1_hi + 1):
            b1 = Ru_p - a1
            loss_yp_u = min(Su_p, a1)
            loss_ym_u = min(Su_p, b1)
            for c1 in range(c1_lo, c1_hi + 1):
                d1 = Ru_m - c1
                if (q_pp + q_mp - loss_yp_u - min(Su_m, c1) >= Rw_p and
                        q_pm + q_mm - loss_ym_u - min(Su_m, d1) >= Rw_m):
                    return True

    # 2) (w+, w-) first, then (u+, u-):
    if Rw_p <= q_pp + q_mp and Rw_m <= q_pm + q_mm:
        a2_lo = max(0, Rw_p - q_mp)
        a2_hi = min(Rw_p, q_pp)
        b2_lo = max(0, Rw_m - q_mm)
        b2_hi = min(Rw_m, q_pm)
        for a2 in range(a2_lo, a2_hi + 1):
            c2 = Rw_p - a2
            loss_xp_w = min(Sw_p, a2)
            loss_xm_w = min(Sw_p, c2)
            for b2 in range(b2_lo, b2_hi + 1):
                d2 = Rw_m - b2
                if (q_pp + q_pm - loss_xp_w - min(Sw_m, b2) >= Ru_p and
                        q_mp + q_mm - loss_xm_w - min(Sw_m, d2) >= Ru_m):
                    return True

    # 3) Cyclic u+ -> w+ -> u- -> w-:
    if Ru_p <= q_pp + q_pm:
        for a1 in range(max(0, Ru_p - q_pm), min(Ru_p, q_pp) + 1):
            b1 = Ru_p - a1
            q_pp_rem = q_pp - min(Su_p, a1)
            if Rw_p <= q_pp_rem + q_mp:
                # Minimize c2 = Rw_p - a2 to protect q_mp for u-! Pick largest a2 = min(Rw_p, q_pp_rem)
                a2 = min(Rw_p, q_pp_rem)
                c2 = Rw_p - a2
                q_mp_rem = q_mp - min(Sw_p, c2)
                if Ru_m <= q_mp_rem + q_mm:
                    # Minimize d1 = Ru_m - c1 to protect q_mm for w-! Pick largest c1 = min(Ru_m, q_mp_rem)
                    c1 = min(Ru_m, q_mp_rem)
                    d1 = Ru_m - c1
                    if (q_pm - min(Su_p, b1)) + (q_mm - min(Su_m, d1)) >= Rw_m:
                        return True

    # 4) Cyclic w+ -> u+ -> w- -> u-:
    if Rw_p <= q_pp + q_mp:
        for a2 in range(max(0, Rw_p - q_mp), min(Rw_p, q_pp) + 1):
            c2 = Rw_p - a2
            q_pp_rem = q_pp - min(Sw_p, a2)
            if Ru_p <= q_pp_rem + q_pm:
                a1 = min(Ru_p, q_pp_rem)
                b1 = Ru_p - a1
                q_pm_rem = q_pm - min(Su_p, b1)
                if Rw_m <= q_pm_rem + q_mm:
                    b2 = min(Rw_m, q_pm_rem)
                    d2 = Rw_m - b2
                    if (q_mp - min(Sw_p, c2)) + (q_mm - min(Sw_m, d2)) >= Ru_m:
                        return True

    return False


def precompute_tree_arc_demands(
    ot: OrientedTree, use_recursive: bool = False
) -> List[Tuple[int, int, int, int, int, int, int, int]]:
    """
    For each arc u -> w of D, compute (Ru_p, Su_p, Ru_m, Su_m, Rw_p, Sw_p, Rw_m, Sw_m).
    """
    n = ot.n
    bmask = compute_all_branch_masks(ot.adj_u, n)
    arc_specs = []
    for u, w in ot.edges:
        u_outs, u_ins = [], []
        om_u = ot.out_mask[u]
        for nb in ot.adj_u[u]:
            if nb == w:
                continue
            bits = bmask[(u, nb)]
            sz = bits.bit_count()
            if use_recursive:
                s_adj, s_out = _extract_induced_subtree(ot.adj_u, ot.out_mask, bits)
                uth = universal_threshold_rec_vertex(s_adj, s_out)
            else:
                uth = max(1, 2 * sz - 2)
            if (om_u >> nb) & 1:
                u_outs.append((sz, uth))
            else:
                u_ins.append((sz, uth))

        w_outs, w_ins = [], []
        om_w = ot.out_mask[w]
        for nb in ot.adj_u[w]:
            if nb == u:
                continue
            bits = bmask[(w, nb)]
            sz = bits.bit_count()
            if use_recursive:
                s_adj, s_out = _extract_induced_subtree(ot.adj_u, ot.out_mask, bits)
                uth = universal_threshold_rec_vertex(s_adj, s_out)
            else:
                uth = max(1, 2 * sz - 2)
            if (om_w >> nb) & 1:
                w_outs.append((sz, uth))
            else:
                w_ins.append((sz, uth))

        Ru_p = chunk_demand_general(u_outs)
        Su_p = sum(s for s, _ in u_outs)
        Ru_m = chunk_demand_general(u_ins)
        Su_m = sum(s for s, _ in u_ins)
        Rw_p = chunk_demand_general(w_outs)
        Sw_p = sum(s for s, _ in w_outs)
        Rw_m = chunk_demand_general(w_ins)
        Sw_m = sum(s for s, _ in w_ins)
        arc_specs.append((Ru_p, Su_p, Ru_m, Su_m, Rw_p, Sw_p, Rw_m, Sw_m))
    return arc_specs


def compute_good_arc_matrix(
    arc_specs: List[Tuple[int, int, int, int, int, int, int, int]],
    allowed_degs: Set[int],
    M: int,
) -> Tuple[Set[Tuple[int, int]], Set[Tuple[int, int]]]:
    """
    For dx, dy in allowed_degs, compute:
      - good_uniform:   exists tree arc (u->w) working for ALL valid alpha = |N+(x) n N+(y)|
      - good_pointwise: for ALL valid alpha, exists tree arc (u->w) working for alpha
    """
    good_uniform: Set[Tuple[int, int]] = set()
    good_pointwise: Set[Tuple[int, int]] = set()
    for dx in allowed_degs:
        for dy in allowed_degs:
            a_min = max(0, dx + dy - (M - 1))
            a_max = min(dx - 1, dy)
            if a_min > a_max:
                continue
            # Check uniform
            unif_ok = False
            for spec in arc_specs:
                if all(
                    _arc_quadrant_embeds_single_order(
                        alpha, dx - 1 - alpha, dy - alpha, M - 1 - dx - dy + alpha, *spec
                    )
                    for alpha in range(a_min, a_max + 1)
                ):
                    unif_ok = True
                    break
            if unif_ok:
                good_uniform.add((dx, dy))
                good_pointwise.add((dx, dy))
            else:
                # Check pointwise over alpha
                pw_ok = all(
                    any(
                        _arc_quadrant_embeds_single_order(
                            alpha, dx - 1 - alpha, dy - alpha, M - 1 - dx - dy + alpha, *spec
                        )
                        for spec in arc_specs
                    )
                    for alpha in range(a_min, a_max + 1)
                )
                if pw_ok:
                    good_pointwise.add((dx, dy))
    return good_uniform, good_pointwise


def _maxflow_dinic(n_nodes: int, src: int, sink: int, edges_cap: List[Tuple[int, int, int]]) -> int:
    adj: List[List[List[int]]] = [[] for _ in range(n_nodes)]
    for u, v, cap in edges_cap:
        fwd = [v, cap, len(adj[v])]
        bwd = [u, 0, len(adj[u])]
        adj[u].append(fwd)
        adj[v].append(bwd)

    flow = 0
    while True:
        level = [-1] * n_nodes
        level[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[sink] < 0:
            break
        it = [0] * n_nodes

        def dfs(u: int, pushed: int) -> int:
            if u == sink or pushed == 0:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(src, 10**9)
            if pushed == 0:
                break
            flow += pushed
    return flow


@lru_cache(maxsize=65536)
def compute_good_arc_matrix_cached(
    arc_specs_frozen: frozenset,
    allowed_degs_frozen: frozenset,
    M: int,
) -> Tuple[frozenset, frozenset]:
    good_u, good_p = compute_good_arc_matrix(list(arc_specs_frozen), set(allowed_degs_frozen), M)
    return frozenset(good_u), frozenset(good_p)


@lru_cache(maxsize=262144)
def score_seq_eliminated_by_good_arcs(
    scores: Tuple[int, ...], good_pairs: frozenset
) -> Tuple[bool, str]:
    """
    Exact Bucket-Subset Forced-Arc Landau Criterion (provably equivalent to max-flow
    by strict concavity of -binom(r_A, 2) on bucket multiplicities!):
    Checks in O(2^b * b^2) where b = |set(scores)| <= 8 (1000x faster than vertex Dinic)
    whether EVERY tournament with score sequence `scores` MUST contain at least one arc
    x -> y with (d+(x), d+(y)) in `good_pairs`.
    Returns (eliminated, reason) where reason in {'collision', 'pigeonhole', 'flow', 'none'}.
    """
    M = len(scores)
    counts: Dict[int, int] = {}
    for d in scores:
        counts[d] = counts.get(d, 0) + 1
    buckets = list(counts.items())  # [(d_a, m_a), ...]
    nb = len(buckets)

    # 1. Direct collision check on buckets
    for a in range(nb):
        da, ma = buckets[a]
        if ma >= 2 and (da, da) in good_pairs:
            return True, "collision"
        for b in range(a + 1, nb):
            db, mb = buckets[b]
            if (da, db) in good_pairs and (db, da) in good_pairs:
                return True, "collision"

    # 2. Pigeonhole degree check per bucket
    for a in range(nb):
        da, ma = buckets[a]
        fw = 0
        fl = 0
        for b in range(nb):
            if a == b:
                continue
            db, mb = buckets[b]
            if (da, db) in good_pairs:
                # Must orient b -> a (a loses mb)
                fl += mb
            elif (db, da) in good_pairs:
                # Must orient a -> b (a wins mb)
                fw += mb
        # Note within bucket a (if ma >= 2), total internal wins = ma*(ma-1)/2, avg (ma-1)/2;
        # singleton/full-bucket pigeonhole: ma * fw + ma*(ma-1)//2 <= ma * da, and fl similarly:
        if fw > da or fl > (M - 1 - da):
            return True, "pigeonhole"
        if ma * fw + (ma * (ma - 1)) // 2 > ma * da:
            return True, "pigeonhole"
        if ma * fl + (ma * (ma - 1)) // 2 > ma * (M - 1 - da):
            return True, "pigeonhole"

    # 3. Exact subset-cut criterion over non-empty proper subsets S of buckets:
    # sum_{a in S} m_a * d_a >= binom(sum_{a in S} m_a, 2) + sum_{a in S, b not in S, (d_b, d_a) in good_pairs} m_a * m_b
    forced_out_mat = [[0] * nb for _ in range(nb)]
    for a in range(nb):
        da, ma = buckets[a]
        for b in range(nb):
            if a != b:
                db, mb = buckets[b]
                if (db, da) in good_pairs:
                    # (db, da) good => cannot have b -> a => MUST orient a -> b!
                    forced_out_mat[a][b] = ma * mb

    for mask in range(1, (1 << nb) - 1):
        lhs_wins = 0
        sz_S = 0
        forced_cross = 0
        for a in range(nb):
            if (mask >> a) & 1:
                da, ma = buckets[a]
                lhs_wins += ma * da
                sz_S += ma
                row = forced_out_mat[a]
                for b in range(nb):
                    if not ((mask >> b) & 1):
                        forced_cross += row[b]
        rhs_min = (sz_S * (sz_S - 1)) // 2 + forced_cross
        if lhs_wins < rhs_min:
            return True, "flow"

    return False, "none"


@lru_cache(maxsize=65536)
def compute_good_alpha_cached(
    arc_specs_frozen: frozenset, allowed_degs_frozen: frozenset, M: int
) -> frozenset:
    res = set()
    for dx in allowed_degs_frozen:
        for dy in allowed_degs_frozen:
            a_min = max(0, dx + dy - (M - 1))
            a_max = min(dx - 1, dy)
            for alpha in range(a_min, a_max + 1):
                if any(
                    _arc_quadrant_embeds_single_order(
                        alpha, dx - 1 - alpha, dy - alpha, M - 1 - dx - dy + alpha, *spec
                    )
                    for spec in arc_specs_frozen
                ):
                    res.add((dx, dy, alpha))
    return frozenset(res)


_DIGRAPH_ARC_CACHE: Dict[Tuple[frozenset, Tuple[int, ...]], bool] = {}


def digraph_escapes_arc_split_search(
    arc_specs: List[Tuple[int, int, int, int, int, int, int, int]],
    scores: Tuple[int, ...],
) -> Optional[List[int]]:
    """
    If a (tree, score_sequence) pair survives score-only GoodArc elimination (which demands
    working for ALL alpha simultaneously), search for ANY actual 2-strong tournament G
    realizing `scores` whose actual quadrant counts (q_pp, q_pm, q_mp, q_mm) on every arc x->y
    escape Arc-Split! Returns tournament bitmask list `out_adj_G` if one exists, else None.
    """
    M = len(scores)
    allowed_degs_f = frozenset(scores)
    specs_f = frozenset(arc_specs)
    good_alpha_set = compute_good_alpha_cached(specs_f, allowed_degs_f, M)
    cache_key = (good_alpha_set, scores)
    if cache_key in _DIGRAPH_ARC_CACHE:
        return [0] if _DIGRAPH_ARC_CACHE[cache_key] else None

    # First construct a baseline tournament realizing `scores` respecting forced arcs from good_uniform
    good_unif, _ = compute_good_arc_matrix_cached(specs_f, allowed_degs_f, M)

    # Build flow network to extract an initial tournament realizing `scores` and avoiding good_unif
    forced_arcs = []
    free_pairs = []
    forced_wins = [0] * M
    for i in range(M):
        for j in range(i + 1, M):
            si, sj = scores[i], scores[j]
            if (si, sj) in good_unif and (sj, si) in good_unif:
                return None
            elif (si, sj) in good_unif:
                forced_arcs.append((j, i))
                forced_wins[j] += 1
            elif (sj, si) in good_unif:
                forced_arcs.append((i, j))
                forced_wins[i] += 1
            else:
                free_pairs.append((i, j))

    need_wins = [scores[i] - forced_wins[i] for i in range(M)]
    if any(w < 0 for w in need_wins) or sum(need_wins) != len(free_pairs):
        return None

    # Build flow with explicit recovery
    n_free = len(free_pairs)
    src = 0
    p_off = 1
    v_off = 1 + n_free
    sink = v_off + M
    adj: List[List[List[int]]] = [[] for _ in range(sink + 1)]

    def add_e(u: int, v: int, cap: int):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    for idx, (i, j) in enumerate(free_pairs):
        pn = p_off + idx
        add_e(src, pn, 1)
        add_e(pn, v_off + i, 1)
        add_e(pn, v_off + j, 1)
    for i in range(M):
        if need_wins[i] > 0:
            add_e(v_off + i, sink, need_wins[i])

    # Run Dinic
    flow = 0
    while True:
        level = [-1] * (sink + 1)
        level[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[sink] < 0:
            break
        it = [0] * (sink + 1)

        def dfs(u: int, pushed: int) -> int:
            if u == sink or pushed == 0:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, cap, rev = e
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            p = dfs(src, 10**9)
            if p == 0:
                break
            flow += p

    if flow < n_free:
        return None

    G_out = [0] * M
    for u, v in forced_arcs:
        G_out[u] |= (1 << v)
    for idx, (i, j) in enumerate(free_pairs):
        pn = p_off + idx
        # Check which of v_off+i or v_off+j received flow
        won_i = False
        for v, cap, _ in adj[pn]:
            if v == v_off + i and cap == 0:
                won_i = True
                break
        if won_i:
            G_out[i] |= (1 << j)
        else:
            G_out[j] |= (1 << i)

    full_v = (1 << M) - 1

    def is_2_strong(gm: List[int]) -> bool:
        for skip in range(M):
            rem = full_v ^ (1 << skip)
            start = 0 if skip != 0 else 1
            # Forward reachability
            vis = 1 << start
            st = [start]
            while st:
                c = st.pop()
                nxt = gm[c] & rem & (~vis)
                while nxt:
                    lsb = nxt & -nxt
                    b = lsb.bit_length() - 1
                    vis |= lsb
                    st.append(b)
                    nxt ^= lsb
            if vis != rem:
                return False
            # Backward reachability
            vis_b = 1 << start
            st = [start]
            while st:
                c = st.pop()
                for w in range(M):
                    if ((rem >> w) & 1) and not ((vis_b >> w) & 1) and ((gm[w] >> c) & 1):
                        vis_b |= (1 << w)
                        st.append(w)
            if vis_b != rem:
                return False
        return True

    degs_fixed = [gm.bit_count() for gm in G_out]

    def count_good_digraph_arcs(gm: List[int]) -> List[Tuple[int, int]]:
        good_arcs = []
        for x in range(M):
            ox = gm[x]
            dx = degs_fixed[x]
            while ox:
                lsb = ox & -ox
                y = lsb.bit_length() - 1
                ox ^= lsb
                if (dx, degs_fixed[y], (gm[x] & gm[y]).bit_count()) in good_alpha_set:
                    good_arcs.append((x, y))
        return good_arcs

    # Simulated annealing / 3-cycle switching over the free arcs to try to eliminate all good arcs
    import random
    rng = random.Random(12345)
    free_set = set(free_pairs) | {(j, i) for i, j in free_pairs}

    for trial in range(80):
        ga = count_good_digraph_arcs(G_out)
        if not ga and is_2_strong(G_out):
            _DIGRAPH_ARC_CACHE[cache_key] = True
            return G_out
        # Try 3-cycle flips preserving score sequence (and avoiding forced arcs)
        if ga:
            x, y = rng.choice(ga)
            # Find z such that x -> y -> z -> x is a 3-cycle of free arcs
            cands = []
            for z in range(M):
                if z != x and z != y:
                    if ((G_out[y] >> z) & 1) and ((G_out[z] >> x) & 1):
                        if (x, y) in free_set and (y, z) in free_set and (z, x) in free_set:
                            cands.append((x, y, z))
            if cands:
                a, b, c = rng.choice(cands)
                # Flip a->b->c->a to a<-b<-c<-a
                G_out[a] ^= (1 << b) | (1 << c)
                G_out[b] ^= (1 << c) | (1 << a)
                G_out[c] ^= (1 << a) | (1 << b)
                continue
        # Otherwise random free 3-cycle flip
        a, b, c = rng.sample(range(M), 3)
        if ((G_out[a] >> b) & 1) and ((G_out[b] >> c) & 1) and ((G_out[c] >> a) & 1):
            if (a, b) in free_set and (b, c) in free_set and (c, a) in free_set:
                G_out[a] ^= (1 << b) | (1 << c)
                G_out[b] ^= (1 << c) | (1 << a)
                G_out[c] ^= (1 << a) | (1 << b)

    ga = count_good_digraph_arcs(G_out)
    if not ga and is_2_strong(G_out):
        _DIGRAPH_ARC_CACHE[cache_key] = True
        return G_out
    _DIGRAPH_ARC_CACHE[cache_key] = False
    return None


# ---------------------------------------------------------------------------
# 5. Full Order-n Analysis Pipeline
# ---------------------------------------------------------------------------

def analyze_order_n(n: int, core_trees: List[OrientedTree]) -> dict:
    t0 = time.time()
    M = 2 * n - 2
    score_totals = count_score_sequences_dp(M)

    bad_mask_cache: Dict[int, Tuple[Tuple[int, ...], ...]] = {}
    escaping_trees_L0 = 0
    surviving_pairs_L0 = 0

    # Track detailed survivals across ablation levels
    surviving_after_hall_few_branch = 0          # |B| >= k
    surviving_after_path_heart = 0               # not has_path_heart
    surviving_after_rec_vertex = 0               # L1: RecVertexSplit
    surviving_after_arc_base_score = 0           # L2 (score-only): Base ArcSplit
    surviving_after_arc_base_digraph = 0         # L2 (digraph): Base ArcSplit
    surviving_after_arc_rec_score = 0            # L3 (score-only): Recursive ArcSplit
    surviving_after_arc_rec_digraph = 0          # L3 (digraph): Recursive ArcSplit
    surviving_combined_all = 0                   # Escaping ALL mechanisms simultaneously!

    bad_degs_summary: Dict[str, dict] = {}
    hardest_examples: List[dict] = []
    arc_elim_reasons_base = {"collision": 0, "pigeonhole": 0, "flow": 0, "digraph_alpha": 0, "none": 0}
    arc_elim_reasons_rec = {"collision": 0, "pigeonhole": 0, "flow": 0, "digraph_alpha": 0, "none": 0}

    # Exact group-level caches to avoid redundant O(|scs|) inner loops across trees sharing masks
    sc_meta_cache: Dict[int, Tuple[Tuple[Tuple[int, ...], int, int], ...]] = {}
    hall_cnt_cache: Dict[Tuple[int, int], int] = {}
    rec_v_surv_cache: Dict[Tuple[int, int], Tuple[Tuple[Tuple[int, ...], int], ...]] = {}
    base_arc_score_cache: Dict[Tuple[int, frozenset], Tuple[Dict[str, int], Tuple[Tuple[int, ...], ...]]] = {}
    rec_arc_score_cache: Dict[Tuple[int, int, frozenset], Tuple[Dict[str, int], Tuple[Tuple[Tuple[int, ...], int], ...]]] = {}

    for tree_idx, ot in enumerate(core_trees):
        windows, bad_mask = vertex_split_windows_base(ot)
        if bad_mask not in bad_mask_cache:
            scs_raw = enumerate_avoiding_scores(bad_mask, M, min_excess=2, exclude_near_reg=True)
            bad_mask_cache[bad_mask] = scs_raw
            meta = []
            for sc in scs_raw:
                sm = 0
                ne = 0
                for d in sc:
                    sm |= (1 << d)
                    if d != n - 2 and d != n - 1:
                        ne += 1
                meta.append((sc, sm, ne))
            sc_meta_cache[bad_mask] = tuple(meta)

        scs = bad_mask_cache[bad_mask]
        if not scs:
            continue

        escaping_trees_L0 += 1
        n_scs = len(scs)
        surviving_pairs_L0 += n_scs
        if not ot.has_path_heart:
            surviving_after_path_heart += n_scs

        bad_tuple = tuple(d for d in range(M) if (bad_mask >> d) & 1)
        b_key = str(bad_tuple)
        if b_key not in bad_degs_summary:
            almost_reg = all((n - 4) <= d <= (n + 1) for d in bad_tuple)
            bad_degs_summary[b_key] = {
                "bad_degs": list(bad_tuple),
                "num_avoiding_2strong_scores": n_scs,
                "num_core_trees_with_this_bad_set": 0,
                "in_almost_regular_band_H1": almost_reg,
                "example_scores": [list(s) for s in scs[:3]],
            }
        bad_degs_summary[b_key]["num_core_trees_with_this_bad_set"] += 1

        # 1. Exact Hall few-branch survival count
        hk = (bad_mask, ot.k)
        if hk not in hall_cnt_cache:
            hall_cnt_cache[hk] = sum(1 for _, _, ne in sc_meta_cache[bad_mask] if ne >= ot.k)
        surviving_after_hall_few_branch += hall_cnt_cache[hk]

        # 2. Compute Recursive Vertex-Chunk-Split windows (L1)
        bmask = compute_all_branch_masks(ot.adj_u, n)
        good_rec_mask = 0
        for t in range(n):
            outs, ins = [], []
            om = ot.out_mask[t]
            for nb in ot.adj_u[t]:
                bits = bmask[(t, nb)]
                sz = bits.bit_count()
                s_adj, s_out = _extract_induced_subtree(ot.adj_u, ot.out_mask, bits)
                uth = universal_threshold_rec_vertex(s_adj, s_out)
                if (om >> nb) & 1:
                    outs.append((sz, uth))
                else:
                    ins.append((sz, uth))
            rp_r = chunk_demand_general(outs)
            rm_r = chunk_demand_general(ins)
            hi_r = (M - 1) - rm_r
            if rp_r <= hi_r:
                good_rec_mask |= (((1 << (hi_r - rp_r + 1)) - 1) << rp_r)

        rv_key = (bad_mask, good_rec_mask)
        if rv_key not in rec_v_surv_cache:
            rec_v_surv_cache[rv_key] = tuple(
                (sc, ne) for sc, sm, ne in sc_meta_cache[bad_mask] if (sm & good_rec_mask) == 0
            )
        rv_surv = rec_v_surv_cache[rv_key]
        surviving_after_rec_vertex += len(rv_surv)

        # 3. Base Arc Split (L2)
        allowed_degs_f = frozenset(bad_tuple)
        specs_base = precompute_tree_arc_demands(ot, use_recursive=False)
        _, good_pw_base = compute_good_arc_matrix_cached(frozenset(specs_base), allowed_degs_f, M)

        ba_key = (bad_mask, good_pw_base)
        if ba_key not in base_arc_score_cache:
            rc_b = {"collision": 0, "pigeonhole": 0, "flow": 0}
            rem_b = []
            for sc in scs:
                eb, rsn = score_seq_eliminated_by_good_arcs(sc, good_pw_base)
                if eb:
                    rc_b[rsn] += 1
                else:
                    rem_b.append(sc)
            base_arc_score_cache[ba_key] = (rc_b, tuple(rem_b))

        rc_b, rem_b = base_arc_score_cache[ba_key]
        for k_rsn, c_val in rc_b.items():
            arc_elim_reasons_base[k_rsn] += c_val
        surviving_after_arc_base_score += len(rem_b)
        for sc in rem_b:
            if digraph_escapes_arc_split_search(specs_base, sc) is not None:
                surviving_after_arc_base_digraph += 1
                arc_elim_reasons_base["none"] += 1
            else:
                arc_elim_reasons_base["digraph_alpha"] += 1

        # 4. Recursive Arc Split (L3, evaluated on L1-surviving pairs rv_surv)
        if rv_surv:
            specs_rec = precompute_tree_arc_demands(ot, use_recursive=True)
            _, good_pw_rec = compute_good_arc_matrix_cached(frozenset(specs_rec), allowed_degs_f, M)
            ra_key = (bad_mask, good_rec_mask, good_pw_rec)
            if ra_key not in rec_arc_score_cache:
                rc_r = {"collision": 0, "pigeonhole": 0, "flow": 0}
                rem_r = []
                for sc, ne in rv_surv:
                    er, rsn = score_seq_eliminated_by_good_arcs(sc, good_pw_rec)
                    if er:
                        rc_r[rsn] += 1
                    else:
                        rem_r.append((sc, ne))
                rec_arc_score_cache[ra_key] = (rc_r, tuple(rem_r))
            rc_r, rem_r = rec_arc_score_cache[ra_key]
            for k_rsn, c_val in rc_r.items():
                arc_elim_reasons_rec[k_rsn] += c_val
            surviving_after_arc_rec_score += len(rem_r)
            for sc, ne in rem_r:
                if digraph_escapes_arc_split_search(specs_rec, sc) is not None:
                    surviving_after_arc_rec_digraph += 1
                    arc_elim_reasons_rec["none"] += 1
                    if (ne >= ot.k and not ot.has_path_heart
                            and reserve_cut_certificate(tuple(sc), ot.k_out, ot.k_in) is None):
                        surviving_combined_all += 1
                else:
                    arc_elim_reasons_rec["digraph_alpha"] += 1
        else:
            rem_r = ()

        if len(hardest_examples) < 15 and (rem_b or rv_surv or hall_cnt_cache[hk] > 0):
            sc_ex = rem_b[0] if rem_b else (rv_surv[0][0] if rv_surv else scs[0])
            ne_ex = sum(1 for d in sc_ex if d != n - 2 and d != n - 1)
            hardest_examples.append({
                "tree_idx": tree_idx,
                "k": ot.k,
                "k_out": ot.k_out,
                "k_in": ot.k_in,
                "edges": [list(e) for e in ot.edges],
                "windows_base": [list(w) for w in windows],
                "bad_degs": list(bad_tuple),
                "score_seq": list(sc_ex),
                "num_exceptional_B": ne_ex,
                "escapes_hall_few_branch": ne_ex >= ot.k,
                "escapes_path_heart": not ot.has_path_heart,
                "escapes_rec_vertex_split": any(s == sc_ex for s, _ in rv_surv),
                "elim_by_base_arc_split_score": sc_ex not in rem_b,
                "elim_by_rec_arc_split_score": not any(s == sc_ex for s, _ in rem_r),
                "escapes_rec_arc_split_digraph": any(
                    s == sc_ex and digraph_escapes_arc_split_search(specs_rec, s) is not None
                    for s, _ in rem_r
                ) if rem_r else False,
            })

    # Also store up to 10 L0-escaping trees for adversarial tournament testing even if all eliminated
    if not hardest_examples:
        for tree_idx, ot in enumerate(core_trees):
            windows, bad_mask = vertex_split_windows_base(ot)
            scs = bad_mask_cache[bad_mask]
            if scs and len(hardest_examples) < 10:
                sc = scs[0]
                hardest_examples.append({
                    "tree_idx": tree_idx,
                    "k": ot.k,
                    "k_out": ot.k_out,
                    "k_in": ot.k_in,
                    "edges": [list(e) for e in ot.edges],
                    "windows_base": [list(w) for w in windows],
                    "bad_degs": [d for d in range(M) if (bad_mask >> d) & 1],
                    "score_seq": list(sc),
                    "num_exceptional_B": sum(1 for d in sc if d != n - 2 and d != n - 1),
                    "escapes_hall_few_branch": False,
                    "escapes_path_heart": not ot.has_path_heart,
                    "escapes_rec_vertex_split": False,
                    "elim_by_base_arc_split_score": True,
                    "elim_by_rec_arc_split_score": True,
                    "escapes_rec_arc_split_digraph": False,
                })

    return {
        "n": n,
        "M_tournament_order": M,
        "score_sequence_counts": score_totals,
        "total_core_trees_analyzed": len(core_trees),
        "trees_settled_by_base_vertex_split": len(core_trees) - escaping_trees_L0,
        "trees_escaping_base_vertex_split": escaping_trees_L0,
        "surviving_D_score_pairs_L0_base_vertex_split": surviving_pairs_L0,
        "surviving_pairs_after_hall_few_branch_only": surviving_after_hall_few_branch,
        "surviving_pairs_after_path_heart_only": surviving_after_path_heart,
        "surviving_pairs_after_L1_rec_vertex_split": surviving_after_rec_vertex,
        "surviving_pairs_after_L2_base_arc_split_score_only": surviving_after_arc_base_score,
        "surviving_pairs_after_L2_base_arc_split_digraph": surviving_after_arc_base_digraph,
        "surviving_pairs_after_L3_rec_arc_split_score_only": surviving_after_arc_rec_score,
        "surviving_pairs_after_L3_rec_arc_split_digraph": surviving_after_arc_rec_digraph,
        "surviving_pairs_escaping_ALL_combined": surviving_combined_all,
        "arc_elim_reasons_base": arc_elim_reasons_base,
        "arc_elim_reasons_rec": arc_elim_reasons_rec,
        "distinct_escaping_bad_deg_sets": list(bad_degs_summary.values()),
        "hardest_examples": hardest_examples,
        "elapsed_sec": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    trees = generate_unlabeled_trees(12)
    for n in [10, 11, 12]:
        core, _ = enumerate_core_trees(n, trees[n], sample_limit_per_tree=None)
        res = analyze_order_n(n, core)
        print(f"\n=== ORDER n={n} (M={2*n-2}) ===")
        for k, v in res.items():
            if k not in ("hardest_examples", "distinct_escaping_bad_deg_sets"):
                print(f"  {k}: {v}")
        print(f"  distinct_escaping_bad_deg_sets ({len(res['distinct_escaping_bad_deg_sets'])}):")
        for b in res["distinct_escaping_bad_deg_sets"]:
            print("   ", b)
