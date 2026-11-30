#!/usr/bin/env python3
"""Reproduce the signed-neighborhood certificate for a 142-vertex host."""

from itertools import combinations
from random import Random

from tournament_search import signed_row_colors


def build_host():
    part_size = 71
    rng = Random(1701)
    rows = [0] * (2 * part_size)
    for start in (0, part_size):
        labels = list(range(start, start + part_size))
        rng.shuffle(labels)
        for i, j in combinations(range(part_size), 2):
            tail, head = (labels[i], labels[j]) if 2 * (j - i) < part_size else (labels[j], labels[i])
            rows[tail] |= 1 << head

    reversed_offsets = set(rng.sample(range(part_size), 22))
    for i in range(part_size):
        for j in range(part_size):
            tail, head = (part_size + j, i) if (j - i) % part_size in reversed_offsets else (i, part_size + j)
            rows[tail] |= 1 << head
    return tuple(rows)


def main():
    host = build_host()
    size = len(host)
    order = size // 2 + 1
    assert all(not row & (1 << v) for v, row in enumerate(host))
    assert all(((host[u] >> v) & 1) != ((host[v] >> u) & 1) for u, v in combinations(range(size), 2))
    universe = (1 << size) - 1
    neighborhoods = host + tuple(universe ^ row ^ (1 << v) for v, row in enumerate(host))
    colors = signed_row_colors(host)
    num_colors = max(colors) + 1
    conflicts = 0
    for i, j in combinations(range(2 * size), 2):
        if i % size != j % size and (neighborhoods[i] | neighborhoods[j]).bit_count() < order:
            assert colors[i] != colors[j]
            conflicts += 1
    assert num_colors == 2 and conflicts == 10
    scores = sorted({row.bit_count() for row in host})
    semidegree = min(scores[0], size - 1 - scores[-1])
    assert semidegree == 57
    print(f"Host order {size}, tree order {order}, scores {scores}.")
    print(f"{conflicts} conflicts among {2 * size} signed rows. All checked using {num_colors} colors.")
    print(f"Semidegree {semidegree} suffices whenever m - 1 + {num_colors}J₂ ≤ {semidegree} and m ≥ 2.")


if __name__ == "__main__":
    main()
