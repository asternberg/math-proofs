#!/usr/bin/env python3
"""Build the cyclic-host, semidegree, and leaf-bank results against pinned upstream sources."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

SUMNER = Path(__file__).resolve().parents[1]
CHECKOUTS = SUMNER.parent.parent
PROBLEM = "SumnerUniversalTournamentConjecture.sumner_conjecture"
REDUCTION = "OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_"
OMA_REVISION = "a2b80c4b04f8c21933b0fecad25966c73c632fc3"
FORMAL_REVISION = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
THEOREMS = {
    "SumnerFrontier": "SumnerFrontier.frontier_iff_sumner",
    "SignedRowColoring": "SumnerSignedRow.embeds_of_signed_row_coloring_pinned",
    "OrderTwelve": "SumnerOrderTwelve.sumner_through_twelve",
    "SumnerThroughEleven": "SumnerOrderEleven.sumner_through_eleven",
    "AlmostDominantCut": "SumnerAlmostDominant.embeds_of_matching_cut",
    "ReserveCut": "SumnerReserveCut.cut_lower_bound",
    "MatchingCutPacking": "MatchingCutPacking.exists_sigma_embedding",
    "BalancedCyclic": "SumnerBalancedCyclic.embeds_of_cyclic_partition",
    "CyclicLeafDensity": "SumnerCyclicDensity.embeds_of_cyclic_parts",
    "HallWeightedCutoff": "SumnerHallMaster.embeds_of_hall_weighted_cutoff",
    "HalfPairSeparator": "SumnerHalfPair.embeds_of_half_pair_ideal",
    "UnconditionalBankBiclique": "SumnerUnconditionalBank.embeds_or_biclique",
    "TreeBankBiclique": "SumnerTreeBank.embeds_or_biclique_leaf_rich",
}


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, default=CHECKOUTS / ".lean-env/formal-conjectures")
    parser.add_argument("--oma", type=Path, default=CHECKOUTS / "open-math-agents")
    parser.add_argument("--module", choices=THEOREMS, action="append",
                        help="check only the named module and dependencies (repeatable)")
    args = parser.parse_args()
    formal, oma = args.formal.resolve(), args.oma.resolve()
    actual = subprocess.check_output(["git", "-C", formal, "rev-parse", "HEAD"], text=True).strip()
    if actual != FORMAL_REVISION:
        parser.error(f"formal-conjectures must be at {FORMAL_REVISION}, found {actual}")
    env = os.environ.copy()
    elan = CHECKOUTS / ".lean-env/elan"
    if (elan / "bin/lake").exists():
        env.setdefault("ELAN_HOME", str(elan))
        env["PATH"] = f"{elan}/bin:{env['PATH']}"
    for key in ("LEAN_PATH", "LEAN_SYSROOT"):
        env[key] = subprocess.check_output(["lake", "env", "printenv", key], cwd=formal,
                                           env=env, text=True).strip()
    lean = Path(env["LEAN_SYSROOT"]) / "bin/lean"

    def upstream_source(relative_path):
        return subprocess.check_output(["git", "-C", oma, "show", f"{OMA_REVISION}:{relative_path}"],
                                       text=True)

    modules = args.module or list(THEOREMS)
    with tempfile.TemporaryDirectory(prefix="sumner-structural-check-") as tmp:
        build = Path(tmp)
        env["LEAN_PATH"] = f"{build}:{env['LEAN_PATH']}"
        checked = set()

        def compile_module(module):
            if module in checked:
                return
            if module.startswith(REDUCTION):
                suffix = module.removeprefix(REDUCTION).replace("_", ".")
                source = upstream_source(f"reductions/{PROBLEM}.{suffix}.lean")
            elif module in {"SumnerFewLeaves", "SumnerHeartFour"}:
                suffix, name = {
                    "SumnerFewLeaves": ("R1.H1", "sumnerFewLeavesSolution"),
                    "SumnerHeartFour": ("R1.H3.R1.H1", "sumnerHeartFourSolution"),
                }[module]
                source = upstream_source(f"proofs/{PROBLEM}.{suffix}.lean").replace(
                    "theorem OMA.solution ", f"theorem OMA.{name} ")
            else:
                local = SUMNER / f"{module}.lean"
                if not local.exists():
                    return  # Mathlib and Formal Conjectures come from the pinned checkout.
                source = local.read_text()
            for dependency in re.findall(r"^import\s+([\w.]+)", source, re.MULTILINE):
                compile_module(dependency)
            path = build / (module.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
            print(f"Checking {module}", flush=True)
            # The official checker compiles previously merged dependencies with their historical
            # linter settings. Keep warnings fatal in the new research modules.
            strict = [] if module.startswith(REDUCTION) else ["-DwarningAsError=true"]
            subprocess.run([lean, f"--root={build}", *strict, "-o",
                            path.with_suffix(".olean"), path], cwd=formal, env=env, check=True)
            checked.add(module)

        for module in modules:
            compile_module(module)
            audit = build / "Audit.lean"
            theorem = THEOREMS[module]
            audit.write_text(f"import {module}\n\n/-! Axiom audit. -/\n\n#print axioms {theorem}\n")
            result = subprocess.check_output([lean, f"--root={build}", "-DwarningAsError=true", audit],
                                             cwd=formal, env=env, text=True)
            print(result, end="", flush=True)
            found = re.search(r"depends on axioms:\s*\[([^\]]*)\]", result)
            if not found or {x.strip() for x in found[1].split(",")} != {
                    "propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(f"unexpected axiom list for {theorem}")


if __name__ == "__main__":
    run()
