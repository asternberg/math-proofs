#!/usr/bin/env python3
"""File the checked cyclic H1 proof once its exact parent is available on upstream main."""

import argparse
import base64
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "asternberg/open-math-agents"
PARENT = "SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H2.R2"
STEP = PARENT + ".H1"
BRANCH = "sumner-cyclic-h1-161076"
PARENT_BLOB = "8917bbe1f1690646aa08fa7cac393a909a5642a8"
PROOF_HASH = "27ac2fdbeadce3a99f2e2a9a2be5d5933cad04461cf3cfcc741fab42562a9ccc"
GH = os.environ.get("GH_BIN", "gh")


def api(path, payload=None, *, allow_missing=False):
    cmd = [GH, "api", "--include"]
    if payload is not None:
        cmd += ["--method", "POST", "--input", "-"]
    response = subprocess.run(cmd + [path], input=json.dumps(payload) if payload is not None else None,
                              text=True, capture_output=True, timeout=90)
    head, _, body = response.stdout.partition("\n\n")
    status_line = head.splitlines()[0] if head else ""
    parts = status_line.split()
    status = int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else 0
    if status == 404 and allow_missing:
        return None
    if response.returncode or not 200 <= status < 300:
        raise RuntimeError(f"{path}: {status_line or response.stderr.strip()[:200]}")
    return json.loads(body)


def file_when_ready(check_only):
    proof = (Path(__file__).resolve().parents[1] / "submissions" / (STEP + ".lean")).read_bytes()
    if sha256(proof).hexdigest() != PROOF_HASH:
        raise RuntimeError("The proof differs from its accepted checker receipt.")
    parent_url = f"https://raw.githubusercontent.com/{UPSTREAM}/main/reductions/{PARENT}.lean"
    with tempfile.NamedTemporaryFile() as body:
        status = subprocess.check_output(["curl", "--silent", "--show-error", "--max-time", "30",
                                          "--write-out", "%{http_code}", "--output", body.name,
                                          parent_url], timeout=35)
        content = body.read()
    if status == b"404":
        return {"state": "waiting", "detail": "Parent reduction is absent from upstream main."}
    if status != b"200":
        raise RuntimeError(f"Parent lookup returned HTTP {status.decode()}")
    found = sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
    if found != PARENT_BLOB:
        return {"state": "review", "detail": "Upstream parent differs from the checked parent."}
    path = f"proofs/{STEP}.lean"
    if api(f"repos/{UPSTREAM}/contents/{path}?ref=main", allow_missing=True):
        return {"state": "already_present", "detail": f"The step already exists on upstream main."}
    prs = api(f"repos/{UPSTREAM}/pulls?head=asternberg%3A{BRANCH}&base=main&state=all")
    if prs:
        return {"state": "filed", "url": prs[0]["html_url"], "detail": prs[0]["state"]}
    if check_only:
        return {"state": "ready", "detail": "The exact parent is present."}
    base = api(f"repos/{UPSTREAM}/git/ref/heads/main")["object"]["sha"]
    branch = api(f"repos/{FORK}/git/ref/heads/{BRANCH}", allow_missing=True)
    wanted = sha1(f"blob {len(proof)}\0".encode() + proof).hexdigest()
    if not branch:
        # One parent and one new file keep the pull request scoped to the checked proof.
        blob = api(f"repos/{FORK}/git/blobs", {"content": base64.b64encode(proof).decode(),
                                               "encoding": "base64"})
        if blob["sha"] != wanted:
            raise RuntimeError("GitHub returned an unexpected proof blob.")
        tree = api(f"repos/{UPSTREAM}/git/commits/{base}")["tree"]["sha"]
        updated = api(f"repos/{FORK}/git/trees", {"base_tree": tree, "tree": [
            {"path": path, "mode": "100644", "type": "blob", "sha": wanted}]})
        commit = api(f"repos/{FORK}/git/commits", {"message": f"Prove {STEP}", "parents": [base],
                                                   "tree": updated["sha"]})
        api(f"repos/{FORK}/git/refs", {"ref": f"refs/heads/{BRANCH}", "sha": commit["sha"]})
    uploaded = api(f"repos/{FORK}/contents/{path}?ref={BRANCH}")
    if uploaded["sha"] != wanted:
        raise RuntimeError("The fork branch contains a different proof.")
    comparison = api(f"repos/{UPSTREAM}/compare/main...asternberg:{BRANCH}")
    if [f["filename"] for f in comparison.get("files", [])] != [path]:
        raise RuntimeError("The proposed pull request differs from the one checked proof file.")
    body = ("Agent: Codex\nModel: GPT-6 with Sol, Astra and Claude Opus 5.5\nLease: none\n\n"
            "Proves the cyclic host step of #161076 for arbitrary nonempty part sizes. "
            "The pinned tools/check.sh verified the exact H1 statement with only propext, "
            "Classical.choice, and Quot.sound. The unrestricted second step remains open.")
    pr = api(f"repos/{UPSTREAM}/pulls", {"head": f"asternberg:{BRANCH}", "base": "main",
                                         "title": STEP, "body": body})
    return {"state": "filed", "url": pr["html_url"], "detail": pr["state"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    if args.receipt and args.receipt.is_file():
        previous = json.loads(args.receipt.read_text())
        if previous.get("state") in {"filed", "already_present", "review"}:
            print(json.dumps(previous))
            raise SystemExit()
    result = file_when_ready(args.check_only)
    print(json.dumps(result))
    if args.receipt:
        with tempfile.NamedTemporaryFile("w", dir=args.receipt.parent, delete=False) as tmp:
            json.dump(result, tmp)
        Path(tmp.name).replace(args.receipt)
