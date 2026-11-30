#!/usr/bin/env python3
r"""
run_all.py — Master reproducible pipeline for Computational Obstruction Exploration
of Sumner's Universal Tournament Conjecture (R1.H3.R1.H3 / R4.H2).

Runs:
  1. Exact core tree enumeration & Directed-Path Heart check for n = 10, 11, 12
     + targeted/stratified sampling for n = 13, 14.
  2. Exact Vertex-Chunk-Split window & 2-strong non-near-regular score-sequence analysis,
     cross-checked against Hall few-exceptional-vertices (|B| < k), Recursive Vertex-Split,
     and 2-Vertex Arc-Anchored Split (both base IH and recursive IH).
  3. Adversarial & randomized tournament verification (Paley/QR perturbations, circulant
     perturbations, Landau-boundary high-variance 2-strong, escaping score realizations)
     confirming 0 counterexamples and recording constructive mechanism breakdowns.

Outputs structured results to `/Users/assafsternberg/code/math-proofs/sumner/scripts/results.json`.
"""

from __future__ import annotations
import json
import os
import time

from core_trees import enumerate_core_trees, generate_unlabeled_trees
from splits_and_scores import analyze_order_n
from tournament_search import run_adversarial_campaign


def main():
    t_start = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))
    results_path = os.path.join(out_dir, "results.json")

    print("[1/4] Generating unlabeled trees up to n = 14...")
    unlabeled = generate_unlabeled_trees(14)

    summary = {
        "exact_orders": {},
        "sampled_orders": {},
        "adversarial_search": {},
    }

    # Exact orders n = 10, 11, 12
    for n in [10, 11, 12]:
        print(f"\n[2/4] Exact enumeration & split/score analysis for n = {n}...")
        core, tree_stats = enumerate_core_trees(n, unlabeled[n], sample_limit_per_tree=None)
        split_stats = analyze_order_n(n, core)
        adv_stats = run_adversarial_campaign(n, core, max_hard_trees=45)
        summary["exact_orders"][str(n)] = {
            "tree_enumeration": tree_stats,
            "splits_and_scores": split_stats,
        }
        summary["adversarial_search"][str(n)] = adv_stats
        print(
            f"  n={n}: core={tree_stats['core_nonisomorphic']}, "
            f"path_heart_ok={tree_stats['path_heart_H1_satisfied']}, "
            f"L0_escaping_trees={split_stats['trees_escaping_base_vertex_split']}, "
            f"L0_surviving_pairs={split_stats['surviving_D_score_pairs_L0_base_vertex_split']}, "
            f"after_base_arc_score={split_stats['surviving_pairs_after_L2_base_arc_split_score_only']}, "
            f"after_rec_arc_digraph={split_stats['surviving_pairs_after_L3_rec_arc_split_digraph']}, "
            f"after_all_combined={split_stats['surviving_pairs_escaping_ALL_combined']}, "
            f"adv_tested={adv_stats['total_D_G_pairs_verified']} (counterexamples={adv_stats['counterexamples_found']})"
        )

    # Targeted sampling for n = 13, 14
    for n, slim in [(13, 192), (14, 96)]:
        print(f"\n[3/4] Targeted sampling & split/score analysis for n = {n} (limit={slim}/tree)...")
        core, tree_stats = enumerate_core_trees(n, unlabeled[n], sample_limit_per_tree=slim)
        split_stats = analyze_order_n(n, core)
        adv_stats = run_adversarial_campaign(n, core, max_hard_trees=25)
        summary["sampled_orders"][str(n)] = {
            "tree_enumeration": tree_stats,
            "splits_and_scores": split_stats,
        }
        summary["adversarial_search"][str(n)] = adv_stats
        print(
            f"  n={n} (sampled): core={tree_stats['core_nonisomorphic']}, "
            f"path_heart_ok={tree_stats['path_heart_H1_satisfied']}, "
            f"L0_escaping_trees={split_stats['trees_escaping_base_vertex_split']}, "
            f"L0_surviving_pairs={split_stats['surviving_D_score_pairs_L0_base_vertex_split']}, "
            f"after_base_arc_score={split_stats['surviving_pairs_after_L2_base_arc_split_score_only']}, "
            f"after_rec_arc_digraph={split_stats['surviving_pairs_after_L3_rec_arc_split_digraph']}, "
            f"after_all_combined={split_stats['surviving_pairs_escaping_ALL_combined']}, "
            f"adv_tested={adv_stats['total_D_G_pairs_verified']} (counterexamples={adv_stats['counterexamples_found']})"
        )

    summary["total_runtime_sec"] = round(time.time() - t_start, 2)
    with open(results_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"\n[4/4] Saved complete JSON report to {results_path} in {summary['total_runtime_sec']}s.")


if __name__ == "__main__":
    main()
