#!/usr/bin/env python3
r"""
core_trees.py — Fast exact enumeration & targeted sampling of oriented trees
in the surviving open core of Sumner's Universal Tournament Conjecture
(R1.H3.R1.H3 / R4.H2), plus Directed-Path Heart (R1.H3.R1.H3.R2.H1) analysis.

Open-core conditions on an oriented tree D with underlying tree T on n vertices:
  1. k = |{w : deg_T(w) = 1}| >= 5
  2. 3*k >= n + 4
  3. n - k >= 5  (at least 5 internal vertices)
  4. Non-Heart-4: NO connected 4-vertex subtree H of T such that every connected
     component C of T \ H satisfies (forall x in C, indeg_D(x) = 1) or
     (forall y in C, outdeg_D(y) = 1).

Directed-Path Heart condition (R1.H3.R1.H3.R2.H1):
  Exists a directed path u_0 -> u_1 -> ... -> u_h in D such that T \ U partitions
  into nonempty out-forest A (forall x in A, indeg_D(x) = 1) and nonempty in-forest B
  (forall y in B, outdeg_D(y) = 1) with no arcs between A and B, and
      s^+ + s^- <= n + a + b,
  where:
    - s^+ = #{w in A u U : no out-neighbor of w in A}
    - s^- = #{w in B u U : no in-neighbor of w in B}
    - a   = length of initial run u_0, ..., u_{a-1} with no out-neighbor in A
    - b   = length of final run u_{h+1-b}, ..., u_h with no in-neighbor in B
"""

from __future__ import annotations
import random
import time
from dataclasses import dataclass
from itertools import combinations, product
from typing import Dict, List, Optional, Set, Tuple


@dataclass
class OrientedTree:
    n: int
    k: int
    k_out: int
    k_in: int
    edges: Tuple[Tuple[int, int], ...]  # Directed arcs (u, v) meaning u -> v
    adj_u: Tuple[Tuple[int, ...], ...]  # Undirected adjacency list
    out_mask: Tuple[int, ...]           # Bitmask of out-neighbors per vertex
    in_mask: Tuple[int, ...]            # Bitmask of in-neighbors per vertex
    has_path_heart: bool = False


def _canon_undirected(adj: List[List[int]], u: int, p: int) -> tuple:
    return tuple(sorted(_canon_undirected(adj, v, u) for v in adj[u] if v != p))


def _canon_directed(adj: List[List[int]], out_mask: List[int], u: int, p: int) -> tuple:
    return tuple(
        sorted(
            ((1 if (out_mask[u] >> v) & 1 else -1), _canon_directed(adj, out_mask, v, u))
            for v in adj[u]
            if v != p
        )
    )


def find_centroids(adj: List[List[int]], n: int) -> List[int]:
    """Return the 1 or 2 centroids of an undirected tree on n vertices."""
    order = []
    parent = [-1] * n
    stack = [0]
    vis = [False] * n
    vis[0] = True
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                parent[v] = u
                stack.append(v)
    sz = [1] * n
    for u in reversed(order):
        p = parent[u]
        if p != -1:
            sz[p] += sz[u]
    centroids = []
    half = n // 2
    for u in range(n):
        max_comp = n - sz[u]
        for v in adj[u]:
            if v != parent[u] and sz[v] > max_comp:
                max_comp = sz[v]
        if max_comp <= half:
            centroids.append(u)
    return centroids


def generate_unlabeled_trees(max_n: int) -> Dict[int, List[List[Tuple[int, int]]]]:
    """Generate all non-isomorphic unlabeled trees up to max_n vertices."""
    trees: Dict[int, List[List[Tuple[int, int]]]] = {1: [[]]}
    for m in range(2, max_n + 1):
        seen = {}
        for edges in trees[m - 1]:
            for v in range(m - 1):
                ne = edges + [(v, m - 1)]
                adj = [[] for _ in range(m)]
                for a, b in ne:
                    adj[a].append(b)
                    adj[b].append(a)
                cs = find_centroids(adj, m)
                c = min(_canon_undirected(adj, c0, -1) for c0 in cs)
                if c not in seen:
                    seen[c] = ne
        trees[m] = list(seen.values())
    return trees


def precompute_tree_topology(edges: List[Tuple[int, int]], n: int):
    """Precompute bitmasks for branches and connected 4-subtrees of an undirected tree."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    cs = find_centroids(adj, n)

    # Precompute branch bitmask on the v-side when cutting edge (u, v)
    branch_mask: Dict[Tuple[int, int], int] = {}
    for u in range(n):
        for v in adj[u]:
            mask = 0
            st = [v]
            vis = (1 << u) | (1 << v)
            while st:
                curr = st.pop()
                mask |= (1 << curr)
                for w in adj[curr]:
                    if not ((vis >> w) & 1):
                        vis |= (1 << w)
                        st.append(w)
            branch_mask[(u, v)] = mask

    # Precompute all connected 4-vertex subtrees H and component bitmasks of T \ H
    conn4_comps: List[Tuple[int, ...]] = []
    for H in combinations(range(n), 4):
        h_mask = (1 << H[0]) | (1 << H[1]) | (1 << H[2]) | (1 << H[3])
        # Check connectivity of H
        st = [H[0]]
        vis = 1 << H[0]
        cnt = 0
        while st:
            curr = st.pop()
            cnt += 1
            for w in adj[curr]:
                if ((h_mask >> w) & 1) and not ((vis >> w) & 1):
                    vis |= (1 << w)
                    st.append(w)
        if cnt == 4:
            # Components of T \ H are simply branch_mask[(u, w)] for u in H, w not in H
            comps = []
            for u in H:
                for w in adj[u]:
                    if not ((h_mask >> w) & 1):
                        comps.append(branch_mask[(u, w)])
            conn4_comps.append(tuple(comps))

    return adj, cs, branch_mask, conn4_comps


def check_heart4_fast(
    conn4_comps: List[Tuple[int, ...]], indeg1_mask: int, outdeg1_mask: int
) -> bool:
    """Return True iff D admits a 4-vertex heart (so False means D is in the Non-Heart-4 core)."""
    for comps in conn4_comps:
        ok = True
        for comp in comps:
            if (comp & indeg1_mask) != comp and (comp & outdeg1_mask) != comp:
                ok = False
                break
        if ok:
            return True
    return False


def check_directed_path_heart_fast(
    adj: List[List[int]],
    out_mask: List[int],
    in_mask: List[int],
    indeg1_mask: int,
    outdeg1_mask: int,
    branch_mask: Dict[Tuple[int, int], int],
    n: int,
) -> bool:
    """Exact bitmask check of Directed-Path Heart condition (R1.H3.R1.H3.R2.H1)."""
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            curr, path, u_mask = stack.pop()
            # Evaluate path as candidate heart
            A_mask = 0
            B_mask = 0
            ok = True
            for u in path:
                for nb in adj[u]:
                    if not ((u_mask >> nb) & 1):
                        comp = branch_mask[(u, nb)]
                        if (comp & indeg1_mask) == comp:
                            A_mask |= comp
                        elif (comp & outdeg1_mask) == comp:
                            B_mask |= comp
                        else:
                            ok = False
                            break
                if not ok:
                    break
            if ok and A_mask != 0 and B_mask != 0:
                a = 0
                for u_i in path:
                    if out_mask[u_i] & A_mask:
                        break
                    a += 1
                b = 0
                for u_i in reversed(path):
                    if in_mask[u_i] & B_mask:
                        break
                    b += 1
                AU = A_mask | u_mask
                BU = B_mask | u_mask
                sp = 0
                sm = 0
                for w in range(n):
                    if ((AU >> w) & 1) and (out_mask[w] & A_mask) == 0:
                        sp += 1
                    if ((BU >> w) & 1) and (in_mask[w] & B_mask) == 0:
                        sm += 1
                if sp + sm <= n + a + b:
                    return True

            # Extend directed path along outgoing arcs
            om = out_mask[curr]
            for nxt in adj[curr]:
                if ((om >> nxt) & 1) and not ((u_mask >> nxt) & 1):
                    stack.append((nxt, path + [nxt], u_mask | (1 << nxt)))
    return False


def enumerate_core_trees(
    n: int,
    unlabeled_trees: List[List[Tuple[int, int]]],
    sample_limit_per_tree: Optional[int] = None,
    rng_seed: int = 42,
) -> Tuple[List[OrientedTree], dict]:
    """
    Enumerate (or sample if sample_limit_per_tree is set) non-isomorphic oriented
    trees in the open core at order n.
    Uses exact twin-leaf symmetry breaking: leaves sharing a parent only depend on (m_out, m_in).
    """
    t0 = time.time()
    rng = random.Random(rng_seed)
    iso_seen: Set[tuple] = set()
    core_list: List[OrientedTree] = []

    eligible_unlabeled = 0
    unlabeled_with_core = 0
    by_k: Dict[int, int] = {}
    by_k_ph: Dict[int, int] = {}

    for edges in unlabeled_trees:
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        leaves = [u for u in range(n) if deg[u] == 1]
        k = len(leaves)
        if not (k >= 5 and 3 * k >= n + 4 and n - k >= 5):
            continue

        eligible_unlabeled += 1
        leaf_set = set(leaves)
        parent_leaves: Dict[int, List[int]] = {}
        int_edges: List[Tuple[int, int]] = []
        for u, v in edges:
            if u in leaf_set:
                parent_leaves.setdefault(v, []).append(u)
            elif v in leaf_set:
                parent_leaves.setdefault(u, []).append(v)
            else:
                int_edges.append((u, v))

        adj, cs, branch_mask, conn4_comps = precompute_tree_topology(edges, n)
        adj_tuple = tuple(tuple(nb) for nb in adj)

        p_items = list(parent_leaves.items())
        leaf_ranges = [range(len(ls) + 1) for _, ls in p_items]
        total_leaf_combos = 1
        for r in leaf_ranges:
            total_leaf_combos *= len(r)
        total_combos = (1 << len(int_edges)) * total_leaf_combos

        # Decide exact vs targeted+random sampling
        if sample_limit_per_tree is not None and total_combos > sample_limit_per_tree:
            # Stratified/adversarial + uniform random sampling:
            # Always include balanced leaf splits (hardest against absorbing sets & heart-4!)
            configs = []
            # 1. Balanced leaf splits across all internal masks (or sampled internal masks)
            n_int = len(int_edges)
            int_masks = list(range(1 << n_int))
            if len(int_masks) > sample_limit_per_tree // 2:
                int_masks = rng.sample(int_masks, sample_limit_per_tree // 2)
            for m_int in int_masks:
                bal_counts = tuple(len(ls) // 2 for _, ls in p_items)
                configs.append((m_int, bal_counts))
                if any(len(ls) % 2 == 1 for _, ls in p_items):
                    alt_counts = tuple((len(ls) + 1) // 2 for _, ls in p_items)
                    configs.append((m_int, alt_counts))
            while len(configs) < sample_limit_per_tree:
                m_int = rng.randrange(1 << n_int)
                rc = tuple(rng.randrange(len(ls) + 1) for _, ls in p_items)
                configs.append((m_int, rc))
            iterator = configs
        else:
            iterator = (
                (m_int, counts)
                for m_int in range(1 << len(int_edges))
                for counts in product(*leaf_ranges)
            )

        found_for_T = False
        for m_int, counts in iterator:
            out_mask = [0] * n
            in_mask = [0] * n
            indeg = [0] * n
            outdeg = [0] * n
            arc_list = []

            for idx, (u, v) in enumerate(int_edges):
                if (m_int >> idx) & 1:
                    out_mask[u] |= (1 << v)
                    in_mask[v] |= (1 << u)
                    outdeg[u] += 1
                    indeg[v] += 1
                    arc_list.append((u, v))
                else:
                    out_mask[v] |= (1 << u)
                    in_mask[u] |= (1 << v)
                    outdeg[v] += 1
                    indeg[u] += 1
                    arc_list.append((v, u))

            k_out = 0
            k_in = 0
            for (p, ls), n_out in zip(p_items, counts):
                k_out += n_out
                k_in += len(ls) - n_out
                for i, lf in enumerate(ls):
                    if i < n_out:
                        out_mask[p] |= (1 << lf)
                        in_mask[lf] |= (1 << p)
                        outdeg[p] += 1
                        indeg[lf] += 1
                        arc_list.append((p, lf))
                    else:
                        out_mask[lf] |= (1 << p)
                        in_mask[p] |= (1 << lf)
                        outdeg[lf] += 1
                        indeg[p] += 1
                        arc_list.append((lf, p))

            indeg1_mask = 0
            outdeg1_mask = 0
            for x in range(n):
                if indeg[x] == 1:
                    indeg1_mask |= (1 << x)
                if outdeg[x] == 1:
                    outdeg1_mask |= (1 << x)

            if check_heart4_fast(conn4_comps, indeg1_mask, outdeg1_mask):
                continue

            cd = min(_canon_directed(adj, out_mask, c0, -1) for c0 in cs)
            if cd in iso_seen:
                continue
            iso_seen.add(cd)
            found_for_T = True

            has_ph = check_directed_path_heart_fast(
                adj, out_mask, in_mask, indeg1_mask, outdeg1_mask, branch_mask, n
            )
            ot = OrientedTree(
                n=n,
                k=k,
                k_out=k_out,
                k_in=k_in,
                edges=tuple(arc_list),
                adj_u=adj_tuple,
                out_mask=tuple(out_mask),
                in_mask=tuple(in_mask),
                has_path_heart=has_ph,
            )
            core_list.append(ot)
            by_k[k] = by_k.get(k, 0) + 1
            if has_ph:
                by_k_ph[k] = by_k_ph.get(k, 0) + 1

        if found_for_T:
            unlabeled_with_core += 1

    elapsed = time.time() - t0
    ph_total = sum(1 for t in core_list if t.has_path_heart)
    stats = {
        "n": n,
        "sampled": sample_limit_per_tree is not None,
        "total_unlabeled_trees": len(unlabeled_trees),
        "eligible_unlabeled_trees": eligible_unlabeled,
        "unlabeled_trees_with_core_orientations": unlabeled_with_core,
        "core_nonisomorphic": len(core_list),
        "path_heart_H1_satisfied": ph_total,
        "path_heart_H1_failed": len(core_list) - ph_total,
        "by_k_total": by_k,
        "by_k_path_heart": by_k_ph,
        "elapsed_sec": round(elapsed, 3),
    }
    return core_list, stats


if __name__ == "__main__":
    trees = generate_unlabeled_trees(14)
    for n in [10, 11, 12]:
        _, st = enumerate_core_trees(n, trees[n], sample_limit_per_tree=None)
        print(f"EXACT n={n}: {st}")
    for n in [13, 14]:
        _, st = enumerate_core_trees(n, trees[n], sample_limit_per_tree=256)
        print(f"SAMPLED n={n}: {st}")
