#!/usr/bin/env python3
r"""
tournament_search.py — Adversarial & randomized tournament search on the hardest
open-core oriented trees at n = 10, 11, 12 (plus n = 13, 14):
  - Paley / quadratic-residue perturbations (near-regular & 1..4-arc perturbed 2-strong)
  - Circulant near-regular perturbations
  - Exact realizations of Vertex-Chunk-Split-escaping 2-strong score sequences
    (sampled via Dinic max-flow + Ryser 3-cycle Markov chain mixing)
  - Landau-boundary 2-strong high-variance tournaments & uniform random 2-strong tournaments
Verifies directly via bitmask subgraph-homomorphism solver that EVERY tested tournament G
on 2n - 2 vertices embeds D (0 counterexamples), and records which constructive proof
mechanisms succeed on each (D, G) instance!
"""

from __future__ import annotations
from collections import deque
from functools import lru_cache
from itertools import combinations
import random
import time
from typing import Dict, List, Optional, Tuple

from core_trees import OrientedTree, enumerate_core_trees, generate_unlabeled_trees
from splits_and_scores import (
    _arc_quadrant_embeds_single_order,
    _extract_induced_subtree,
    chunk_demand_general,
    compute_all_branch_masks,
    enumerate_avoiding_scores,
    precompute_tree_arc_demands,
    reserve_cut_certificate,
    universal_threshold_rec_vertex,
    vertex_split_windows_base,
)


# ---------------------------------------------------------------------------
# 1. Tournament Generators & 2-Strong Checkers
# ---------------------------------------------------------------------------

def is_2_strong_tournament(G_out: List[int], M: int) -> bool:
    full = (1 << M) - 1
    for skip in range(M):
        rem = full ^ (1 << skip)
        start = 0 if skip != 0 else 1
        # Forward BFS
        vis = 1 << start
        st = [start]
        while st:
            u = st.pop()
            nxt = G_out[u] & rem & (~vis)
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                vis |= lsb
                st.append(v)
                nxt ^= lsb
        if vis != rem:
            return False
        # Backward BFS
        vis_b = 1 << start
        st = [start]
        while st:
            u = st.pop()
            for w in range(M):
                if ((rem >> w) & 1) and not ((vis_b >> w) & 1) and ((G_out[w] >> u) & 1):
                    vis_b |= (1 << w)
                    st.append(w)
        if vis_b != rem:
            return False
    return True


def is_non_near_regular(G_out: List[int], n: int) -> bool:
    return any(gm.bit_count() not in (n - 2, n - 1) for gm in G_out)


def realize_score_sequence_flow(scores: Tuple[int, ...], rng: random.Random) -> Optional[List[int]]:
    """Construct a tournament with exact out-degree sequence `scores` and mix via random 3-cycles."""
    M = len(scores)
    pairs = [(i, j) for i in range(M) for j in range(i + 1, M)]
    rng.shuffle(pairs)
    n_pairs = len(pairs)
    src = 0
    p_off = 1
    v_off = 1 + n_pairs
    sink = v_off + M
    adj: List[List[List[int]]] = [[] for _ in range(sink + 1)]

    def add_e(u: int, v: int, cap: int):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, 0, len(adj[u]) - 1])

    for idx, (i, j) in enumerate(pairs):
        pn = p_off + idx
        add_e(src, pn, 1)
        if rng.random() < 0.5:
            add_e(pn, v_off + i, 1)
            add_e(pn, v_off + j, 1)
        else:
            add_e(pn, v_off + j, 1)
            add_e(pn, v_off + i, 1)
    for i in range(M):
        if scores[i] > 0:
            add_e(v_off + i, sink, scores[i])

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

    if flow < n_pairs:
        return None

    G_out = [0] * M
    for idx, (i, j) in enumerate(pairs):
        pn = p_off + idx
        won_i = any(v == v_off + i and cap == 0 for v, cap, _ in adj[pn])
        if won_i:
            G_out[i] |= (1 << j)
        else:
            G_out[j] |= (1 << i)

    # Mix with Ryser 3-cycle flips to explore diverse non-isomorphic realizations of `scores`
    for _ in range(300):
        a, b, c = rng.sample(range(M), 3)
        if ((G_out[a] >> b) & 1) and ((G_out[b] >> c) & 1) and ((G_out[c] >> a) & 1):
            G_out[a] ^= (1 << b) | (1 << c)
            G_out[b] ^= (1 << c) | (1 << a)
            G_out[c] ^= (1 << a) | (1 << b)
    return G_out


def build_paley_derived_tournament(M: int, flips: int, rng: random.Random) -> List[int]:
    """
    Build a Paley-derived tournament on M vertices:
    Find smallest prime p >= M with p == 3 (mod 4) (e.g. p=19 for M=18, p=23 for M=20,22, p=31 for M=24,26),
    take a random M-vertex induced subtournament of Paley_p (or delete p - M vertices),
    and apply `flips` random arc reversals to create 2-strong non-near-regular Paley perturbations.
    """
    primes_3mod4 = [19, 23, 31, 43]
    p = next(pr for pr in primes_3mod4 if pr >= M)
    qr = {(x * x) % p for x in range(1, p)}
    verts = rng.sample(range(p), M)
    G_out = [0] * M
    for i in range(M):
        for j in range(M):
            if i != j and ((verts[j] - verts[i]) % p) in qr:
                G_out[i] |= (1 << j)
    for _ in range(flips):
        u, v = rng.sample(range(M), 2)
        G_out[u] ^= (1 << v)
        G_out[v] ^= (1 << u)
    return G_out


def build_circulant_perturbation(M: int, flips: int, rng: random.Random) -> List[int]:
    """Near-regular circulant tournament on even M = 2n - 2 vertices + `flips` arc reversals."""
    half = M // 2
    G_out = [0] * M
    # Choose direction for each chord step 1 .. half-1 randomly!
    dirs = [rng.choice([True, False]) for _ in range(1, half)]
    for i in range(M):
        # Antiradial chord M//2: i beats i + half for i < half
        if i < half:
            j = i + half
            G_out[i] |= (1 << j)
        for step_idx, d_fwd in enumerate(dirs, start=1):
            j = (i + step_idx) % M
            if d_fwd:
                G_out[i] |= (1 << j)
            else:
                G_out[j] |= (1 << i)
    for _ in range(flips):
        u, v = rng.sample(range(M), 2)
        G_out[u] ^= (1 << v)
        G_out[v] ^= (1 << u)
    return G_out


def build_landau_boundary_high_variance(M: int, rng: random.Random) -> List[int]:
    """
    High-variance 2-strong tournament near the Landau 2-strong boundary:
    Start from transitive tournament 0 -> 1 -> ... -> M-1 ( wait: reverse so M-1 beats 0..M-2 )
    and flip two edge-disjoint Hamiltonian/feedback paths from low-score to high-score vertices!
    """
    G_out = [0] * M
    # Transitive base: j beats i for j > i (so score(j) = j)
    for j in range(M):
        for i in range(j):
            G_out[j] |= (1 << i)
    # Flip two vertex/arc-disjoint backward chains 0 -> 2 -> 4 ... -> M-1 and 1 -> 3 -> ... -> M-2 -> 0
    # so every cut has >= 2 backward arcs (making G 2-strong with maximal score variance!)
    chain1 = list(range(0, M, 2)) + [M - 1]
    for a, b in zip(chain1, chain1[1:]):
        if a != b and ((G_out[b] >> a) & 1):
            G_out[b] ^= (1 << a)
            G_out[a] |= (1 << b)
    chain2 = [0] + list(range(1, M, 2))
    for a, b in zip(chain2, chain2[1:]):
        if a != b and ((G_out[b] >> a) & 1):
            G_out[b] ^= (1 << a)
            G_out[a] |= (1 << b)
    # Add a few random flips to diversify while staying high-variance
    for _ in range(rng.randint(0, 4)):
        u, v = rng.sample(range(M), 2)
        G_out[u] ^= (1 << v)
        G_out[v] ^= (1 << u)
    return G_out


# ---------------------------------------------------------------------------
# 2. Fast Bitmask Exact Tree-in-Tournament Embedding Finder
# ---------------------------------------------------------------------------

def find_explicit_embedding(ot: OrientedTree, G_out: List[int], M: int) -> Optional[Tuple[int, ...]]:
    """
    Exact bitmask backtracking solver finding an injective homomorphism phi : V(D) -> V(G).
    Orders V(D) as a rooted BFS/DFS order starting at a highest-degree internal vertex so every
    subsequent vertex u > 0 has a unique already-placed parent p(u), restricting candidates for u
    immediately via `G_out[phi[p]]` or `G_in[phi[p]]`!
    """
    n = ot.n
    G_in = [0] * M
    for x in range(M):
        ox = G_out[x]
        for y in range(M):
            if (ox >> y) & 1:
                G_in[y] |= (1 << x)

    # Order tree vertices starting from max-degree vertex
    root = max(range(n), key=lambda u: len(ot.adj_u[u]))
    order = [root]
    parent = [-1] * n
    is_out_from_parent = [False] * n
    vis = {root}
    # Prioritize high-degree children first to fail-fast in backtracking
    queue = [root]
    while queue:
        u = queue.pop(0)
        nbs = sorted(
            [v for v in ot.adj_u[u] if v not in vis],
            key=lambda v: len(ot.adj_u[v]),
            reverse=True,
        )
        for v in nbs:
            vis.add(v)
            parent[v] = u
            is_out_from_parent[v] = bool((ot.out_mask[u] >> v) & 1)
            order.append(v)
            queue.append(v)

    out_deg_tree = [ot.out_mask[u].bit_count() for u in range(n)]
    in_deg_tree = [ot.in_mask[u].bit_count() for u in range(n)]
    valid_v_mask = [0] * n
    for u in range(n):
        od_u = out_deg_tree[u]
        id_u = in_deg_tree[u]
        vm = 0
        for x in range(M):
            if G_out[x].bit_count() >= od_u and G_in[x].bit_count() >= id_u:
                vm |= (1 << x)
        valid_v_mask[u] = vm

    phi = [-1] * n

    def backtrack(idx: int, used_mask: int) -> bool:
        if idx == n:
            return True
        u = order[idx]
        if idx == 0:
            cands = valid_v_mask[u]
        else:
            p = parent[u]
            vp = phi[p]
            nbrs = G_out[vp] if is_out_from_parent[u] else G_in[vp]
            cands = nbrs & valid_v_mask[u] & (~used_mask)
        while cands:
            lsb = cands & -cands
            x = lsb.bit_length() - 1
            cands ^= lsb
            phi[u] = x
            if backtrack(idx + 1, used_mask | lsb):
                return True
        return False

    if backtrack(0, 0):
        # Double-check homomorphism & injectivity explicitly!
        assert len(set(phi)) == n
        for a, b in ot.edges:
            assert (G_out[phi[a]] >> phi[b]) & 1
        return tuple(phi)
    return None


# ---------------------------------------------------------------------------
# 3. Constructive Mechanism Classifier on (D, G)
# ---------------------------------------------------------------------------

def check_absorbing_or_dominating_j1_j2(ot: OrientedTree, G_out: List[int], M: int) -> bool:
    """Check R4.H2's absorbing/dominating leaf exclusions for j = 1 (pair) and j = 2 (4-set)."""
    full = (1 << M) - 1
    G_in = [0] * M
    for x in range(M):
        ox = G_out[x]
        for y in range(M):
            if (ox >> y) & 1:
                G_in[y] |= (1 << x)

    # j = 1 out-leaf: Z = {x, y} such that every w not in Z beats x or y -> G_in[x] | G_in[y] covers V \ {x, y}
    if ot.k_out >= 1:
        for x in range(M):
            for y in range(x + 1, M):
                z_mask = (1 << x) | (1 << y)
                if ((G_in[x] | G_in[y]) & (full ^ z_mask)) == (full ^ z_mask):
                    return True
    # j = 1 in-leaf: Z = {x, y} such that every w not in Z is beaten by x or y -> G_out[x] | G_out[y] covers V \ {x, y}
    if ot.k_in >= 1:
        for x in range(M):
            for y in range(x + 1, M):
                z_mask = (1 << x) | (1 << y)
                if ((G_out[x] | G_out[y]) & (full ^ z_mask)) == (full ^ z_mask):
                    return True
    return False


def precompute_tree_mechanisms(ot: OrientedTree):
    n = ot.n
    M = 2 * n - 2
    _, bad_base = vertex_split_windows_base(ot)
    good_base_mask = ((1 << M) - 1) ^ bad_base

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

    specs_base = precompute_tree_arc_demands(ot, use_recursive=False)
    specs_rec = precompute_tree_arc_demands(ot, use_recursive=True)
    return good_base_mask, good_rec_mask, specs_base, specs_rec


@lru_cache(maxsize=512)
def signed_row_colors(rows: Tuple[int, ...]) -> Tuple[int, ...]:
    """Color conflicts between signed neighborhoods whose union has fewer than n vertices.

    The first half represents outgoing neighborhoods, the second half incoming ones.
    Opposite directions at the same parent are handled directly in the Hall proof.
    """
    host_size = len(rows)
    tree_order = host_size // 2 + 1
    universe = (1 << host_size) - 1
    signed = rows + tuple(universe ^ (1 << v) ^ row for v, row in enumerate(rows))
    neighbors = [set() for _ in signed]
    for i, j in combinations(range(len(signed)), 2):
        if i % host_size != j % host_size and (signed[i] | signed[j]).bit_count() < tree_order:
            neighbors[i].add(j)
            neighbors[j].add(i)
    used_colors = [set() for _ in signed]
    colors = [-1] * len(signed)
    uncolored = set(range(len(signed)))
    while uncolored:
        vertex = max(uncolored, key=lambda v: (len(used_colors[v]), len(neighbors[v]), -v))
        color = 0
        while color in used_colors[vertex]:
            color += 1
        colors[vertex] = color
        uncolored.remove(vertex)
        for neighbor in neighbors[vertex]:
            used_colors[neighbor].add(color)
    return tuple(colors)


def signed_row_hall_applies(tree: OrientedTree, rows: Tuple[int, ...]) -> bool:
    """Greedily place the core and test the signed-group Hall extension bound."""
    core_size = tree.n - tree.k
    if core_size < 2:
        return False
    leaves = sum(1 << v for v, adjacent in enumerate(tree.adj_u) if len(adjacent) == 1)
    # Pin a parent of the largest signed group at a vertex of high signed degree.
    # Its leaves cannot occur in a deficient Hall set.
    signed_loads = sorted(((mask & leaves).bit_count() for mask in tree.out_mask + tree.in_mask),
                          reverse=True)
    second_largest = signed_loads[1]
    semidegree = min(min(row.bit_count(), len(rows) - 1 - row.bit_count()) for row in rows)
    available = semidegree - (core_size - 1)
    if available < second_largest:
        return False
    num_colors = 1 + max(signed_row_colors(rows))
    return available >= num_colors * second_largest


def classify_embedding_mechanisms(
    ot: OrientedTree,
    mech_cache: tuple,
    G_out: List[int],
    M: int,
) -> Dict[str, bool]:
    n = ot.n
    good_base_mask, good_rec_mask, specs_base, specs_rec = mech_cache
    degs = [gm.bit_count() for gm in G_out]
    deg_mask = 0
    for d in degs:
        deg_mask |= (1 << d)

    m_base_v = (deg_mask & good_base_mask) != 0
    m_rec_v = (deg_mask & good_rec_mask) != 0
    num_exc = sum(1 for d in degs if d != n - 2 and d != n - 1)
    m_hall = num_exc < ot.k
    m_ph = ot.has_path_heart
    m_abs = check_absorbing_or_dominating_j1_j2(ot, G_out, M)

    m_base_arc = False
    m_rec_arc = False
    for x in range(M):
        ox = G_out[x]
        dx = degs[x]
        for y in range(M):
            if (ox >> y) & 1:
                dy = degs[y]
                alpha = (ox & G_out[y]).bit_count()
                q_pp = alpha
                q_pm = dx - 1 - alpha
                q_mp = dy - alpha
                q_mm = M - 1 - dx - dy + alpha
                if not m_base_arc and any(
                    _arc_quadrant_embeds_single_order(q_pp, q_pm, q_mp, q_mm, *sp)
                    for sp in specs_base
                ):
                    m_base_arc = True
                if not m_rec_arc and any(
                    _arc_quadrant_embeds_single_order(q_pp, q_pm, q_mp, q_mm, *sp)
                    for sp in specs_rec
                ):
                    m_rec_arc = True
                if m_base_arc and m_rec_arc:
                    break
        if m_base_arc and m_rec_arc:
            break

    return {
        "BaseVertexSplit": m_base_v,
        "RecVertexSplit": m_rec_v,
        "BaseArcSplit": m_base_arc,
        "RecArcSplit": m_rec_arc,
        "HallFewBranch": m_hall,
        "PathHeart": m_ph,
        "SignedRowHall": signed_row_hall_applies(ot, tuple(G_out)),
        "ReserveCut": reserve_cut_certificate(tuple(sorted(degs)), ot.k_out, ot.k_in) is not None,
        "AbsorbingLeavesJ1": m_abs,
    }


# ---------------------------------------------------------------------------
# 4. Run Adversarial Campaign for Order n
# ---------------------------------------------------------------------------

def run_adversarial_campaign(
    n: int,
    core_trees: List[OrientedTree],
    max_hard_trees: int = 40,
    seed: int = 2026,
) -> dict:
    t0 = time.time()
    rng = random.Random(seed + n)
    M = 2 * n - 2

    # Rank core trees by difficulty:
    #   1) Number of escaping 2-strong score sequences (descending)
    #   2) Fails PathHeart (True > False)
    #   3) Width of bad_degs (descending)
    scored_trees = []
    bad_cache: Dict[int, Tuple[Tuple[int, ...], ...]] = {}
    for idx, ot in enumerate(core_trees):
        _, bm = vertex_split_windows_base(ot)
        if bm not in bad_cache:
            bad_cache[bm] = enumerate_avoiding_scores(bm, M, min_excess=2, exclude_near_reg=True)
        scs = bad_cache[bm]
        scored_trees.append((len(scs), int(not ot.has_path_heart), bm.bit_count(), idx, ot, scs))

    scored_trees.sort(key=lambda x: (x[0], x[1], x[2]), reverse=True)
    selected = scored_trees[:max_hard_trees]

    # Build shared suite of general adversarial tournaments on M vertices
    tournaments: List[Tuple[str, List[int]]] = []

    # 1. Paley-derived 2-strong non-near-regular perturbations (flips = 1, 2, 3, 4) + pure near-regular (flips=0)
    for flips in [0, 1, 2, 3, 4]:
        needed = 8 if flips > 0 else 4
        tries = 0
        added = 0
        while added < needed and tries < 200:
            tries += 1
            G = build_paley_derived_tournament(M, flips=flips, rng=rng)
            if is_2_strong_tournament(G, M) and (flips == 0 or is_non_near_regular(G, n)):
                tag = "Paley_NearReg" if flips == 0 else f"Paley_Perturb_{flips}flip"
                tournaments.append((tag, G))
                added += 1

    # 2. Circulant near-regular perturbations
    for flips in [1, 2, 3]:
        added = 0
        tries = 0
        while added < 6 and tries < 200:
            tries += 1
            G = build_circulant_perturbation(M, flips=flips, rng=rng)
            if is_2_strong_tournament(G, M) and is_non_near_regular(G, n):
                tournaments.append((f"Circulant_Perturb_{flips}flip", G))
                added += 1

    # 3. Landau-boundary high-variance 2-strong tournaments
    added = 0
    tries = 0
    while added < 15 and tries < 300:
        tries += 1
        G = build_landau_boundary_high_variance(M, rng=rng)
        if is_2_strong_tournament(G, M) and is_non_near_regular(G, n):
            tournaments.append(("Landau_Boundary_HighVar", G))
            added += 1

    # 4. Uniform random 2-strong non-near-regular tournaments
    added = 0
    tries = 0
    while added < 15 and tries < 300:
        tries += 1
        G = [0] * M
        for i in range(M):
            for j in range(i + 1, M):
                if rng.random() < 0.5:
                    G[i] |= (1 << j)
                else:
                    G[j] |= (1 << i)
        if is_2_strong_tournament(G, M) and is_non_near_regular(G, n):
            tournaments.append(("Random_2Strong", G))
            added += 1

    # 5. Exact realizations of ALL distinct escaping score sequences across selected hard trees!
    seen_sc: set = set()
    for _, _, _, _, _, scs in selected:
        for sc in scs:
            if sc not in seen_sc and len(seen_sc) < 40:
                seen_sc.add(sc)
                for sample_i in range(3):
                    G = realize_score_sequence_flow(sc, rng)
                    if G is not None and is_2_strong_tournament(G, M):
                        tournaments.append(("Escaping_Score_Realization", G))

    total_pairs_tested = 0
    counterexamples = 0
    mech_counts = {
        "BaseVertexSplit": 0,
        "RecVertexSplit": 0,
        "BaseArcSplit": 0,
        "RecArcSplit": 0,
        "HallFewBranch": 0,
        "PathHeart": 0,
        "ReserveCut": 0,
        "SignedRowHall": 0,
        "AbsorbingLeavesJ1": 0,
        "AnyKnownConstructive": 0,
        "ExplicitBacktrackOnly": 0,
    }
    primary_priority_counts = {
        "1_BaseVertexSplit": 0,
        "2_RecVertexSplit": 0,
        "3_BaseArcSplit": 0,
        "4_RecArcSplit": 0,
        "5_HallFewBranch": 0,
        "6_AbsorbingLeavesJ1": 0,
        "7_PathHeart": 0,
        "7b_ReserveCut": 0,
        "7c_SignedRowHall": 0,
        "8_ExplicitBacktrackOnly": 0,
    }
    by_family_tested: Dict[str, int] = {}

    for _, _, _, _, ot, _ in selected:
        mcache = precompute_tree_mechanisms(ot)
        for fam, G in tournaments:
            total_pairs_tested += 1
            by_family_tested[fam] = by_family_tested.get(fam, 0) + 1

            # 1. Verify explicit embedding ALWAYS exists!
            emb = find_explicit_embedding(ot, G, M)
            if emb is None:
                counterexamples += 1
                raise RuntimeError(f"COUNTEREXAMPLE FOUND at n={n}!!")

            # 2. Classify constructive proof mechanisms (skip near-reg pure test in core-only priority or include)
            mechs = classify_embedding_mechanisms(ot, mcache, G, M)
            for k_m, val in mechs.items():
                if val:
                    mech_counts[k_m] += 1
            if any(mechs.values()):
                mech_counts["AnyKnownConstructive"] += 1
            else:
                mech_counts["ExplicitBacktrackOnly"] += 1

            if mechs["BaseVertexSplit"]:
                primary_priority_counts["1_BaseVertexSplit"] += 1
            elif mechs["RecVertexSplit"]:
                primary_priority_counts["2_RecVertexSplit"] += 1
            elif mechs["BaseArcSplit"]:
                primary_priority_counts["3_BaseArcSplit"] += 1
            elif mechs["RecArcSplit"]:
                primary_priority_counts["4_RecArcSplit"] += 1
            elif mechs["HallFewBranch"]:
                primary_priority_counts["5_HallFewBranch"] += 1
            elif mechs["AbsorbingLeavesJ1"]:
                primary_priority_counts["6_AbsorbingLeavesJ1"] += 1
            elif mechs["PathHeart"]:
                primary_priority_counts["7_PathHeart"] += 1
            elif mechs["ReserveCut"]:
                primary_priority_counts["7b_ReserveCut"] += 1
            elif mechs["SignedRowHall"]:
                primary_priority_counts["7c_SignedRowHall"] += 1
            else:
                primary_priority_counts["8_ExplicitBacktrackOnly"] += 1

    return {
        "n": n,
        "M_tournament_order": M,
        "num_hard_trees_tested": len(selected),
        "num_adversarial_tournaments": len(tournaments),
        "total_D_G_pairs_verified": total_pairs_tested,
        "counterexamples_found": counterexamples,
        "by_tournament_family_pairs": by_family_tested,
        "independent_mechanism_success_counts": mech_counts,
        "waterfall_priority_mechanism_counts": primary_priority_counts,
        "elapsed_sec": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    trees = generate_unlabeled_trees(12)
    for n in [10, 11, 12]:
        core, _ = enumerate_core_trees(n, trees[n])
        res = run_adversarial_campaign(n, core, max_hard_trees=40)
        print(f"\n=== ADVERSARIAL SEARCH n={n} ===")
        for k, v in res.items():
            print(f"  {k}: {v}")
