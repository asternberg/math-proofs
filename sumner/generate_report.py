#!/usr/bin/env python3
"""Generates a rich HTML progress report for the Sumner Conjecture attack."""
import datetime
import html
import json
import tempfile
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROGRESS_FILE = ROOT / "sumner" / "progress.json"
HEARTBEAT_LOG = ROOT / "sumner" / "heartbeat.log"
REPORTS_DIR = ROOT / "reports"
def write_report(path: Path, contents: str) -> None:
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as tmp:
        tmp.write(contents)
    rendered = Path(tmp.name)
    rendered.chmod(0o644)
    rendered.replace(path)


def submission_status_html(submissions: list[dict]) -> str:
    if not submissions:
        return ""
    try:
        result = subprocess.run(
            ["curl", "--fail", "--silent", "--show-error", "--max-time", "12",
             "https://lefttosolve.com/api/pending?handle=asternberg"],
            check=True, capture_output=True, text=True, timeout=15,
        )
        snapshot = json.loads(result.stdout)
        rows = {row["pr"]: row for row in snapshot["submissions"]}
        freshness = f"LeftToSolve snapshot from {snapshot['asOf']}."
        missing = "No entry in this snapshot."
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        rows = {}
        freshness = "LeftToSolve was unavailable at this refresh."
        missing = "See the pull request for its current state."
    items = []
    for submission in submissions:
        number = int(submission["number"])
        label = html.escape(submission["label"])
        meaning = html.escape(rows.get(number, {}).get("meaning", missing))
        url = f"https://github.com/lefttosolve2/open-math-agents/pull/{number}"
        items.append(f'<li><a href="{url}">#{number} · {label}</a> — {meaning}</li>')
    child_state = Path.home() / "Library/Application Support/math-proofs/cyclic-h1-state.json"
    if child_state.exists():
        try:
            state = json.loads(child_state.read_text(encoding="utf-8"))
            detail = html.escape(state["detail"])
            state_name = html.escape(state["state"])
            receipt_url = state.get("url", "")
            if receipt_url.startswith("https://github.com/lefttosolve2/open-math-agents/pull/"):
                detail += f' <a href="{html.escape(receipt_url)}">Pull request</a>'
            items.append(f"<li>Cyclic H1 proof · {state_name}. {detail}</li>")
        except (OSError, ValueError, KeyError):
            pass
    return (f'<h2>Submission status</h2><p>{html.escape(freshness)}</p>'
            f'<ul>{"".join(items)}</ul>')


def badge_class(status: str) -> str:
    s = status.upper()
    if "SUCCESS" in s or "PROVED" in s or "ACCEPTED" in s or "VERIFIED" in s:
        return "badge-green"
    if "PROGRESS" in s or "ACTIVE" in s or "RUNNING" in s:
        return "badge-blue"
    if "DEAD" in s or "FAIL" in s or "REJECT" in s:
        return "badge-red"
    return "badge-amber"


def main() -> None:
    REPORTS_DIR.mkdir(parents=True, exist_ok=True)
    data = json.loads(PROGRESS_FILE.read_text(encoding="utf-8"))
    now = datetime.datetime.now().astimezone()
    started = datetime.datetime.fromisoformat(data["started_at"])
    elapsed = now - started
    hours = elapsed.total_seconds() / 3600.0

    hb_lines = []
    if HEARTBEAT_LOG.exists():
        hb_lines = HEARTBEAT_LOG.read_text(encoding="utf-8", errors="replace").strip().splitlines()[-8:]

    lean_files = sorted((ROOT / "sumner").glob("*.lean"))
    lean_summary = []
    for lf in lean_files:
        txt = lf.read_text(encoding="utf-8", errors="replace")
        lean_summary.append((lf.name, len(txt.splitlines()), "sorry" in txt))

    metrics = data.get("metrics", {})

    strategy = "".join(
        f"<li><strong>{html.escape(item['title'])}.</strong> {html.escape(item['text'])}</li>"
        for item in data.get("strategy", [])
    )

    landscape_rows = ""
    for row in data.get("reduction_landscape", []):
        cls = badge_class(row["status"])
        landscape_rows += f"""
        <tr>
          <td><strong>{html.escape(row['branch'])}</strong></td>
          <td><span class="badge {cls}">{html.escape(row['status'])}</span></td>
          <td>{html.escape(row['details'])}</td>
        </tr>"""

    attempts_html = ""
    for att in reversed(data.get("attempts", [])):
        cls = badge_class(att["status"])
        attempts_html += f"""
        <div class="card attempt-card">
          <div class="attempt-header">
            <div>
              <span class="timestamp">{html.escape(att['timestamp'])}</span>
              <span class="agent-tag">{html.escape(att['agent'])}</span>
            </div>
            <span class="badge {cls}">{html.escape(att['status'])}</span>
          </div>
          <h3>{html.escape(att['title'])}</h3>
          <p>{html.escape(att['summary'])}</p>
        </div>"""

    lemmas_html = ""
    if data.get("lemmas"):
        for lem in data["lemmas"]:
            cls = badge_class(lem.get("status", "IN PROGRESS"))
            lemmas_html += f"""
            <tr>
              <td><code>{html.escape(lem['name'])}</code></td>
              <td><span class="badge {cls}">{html.escape(lem.get('status',''))}</span></td>
              <td>{html.escape(lem.get('file',''))}</td>
              <td>{html.escape(lem.get('description',''))}</td>
            </tr>"""
    else:
        lemmas_html = '<tr><td colspan="4" class="muted">Wave 1 Lean 4 formalizations currently compiling in subagents...</td></tr>'

    dead_ends_html = ""
    if data.get("dead_ends"):
        for de in data["dead_ends"]:
            dead_ends_html += f"<li><strong>{html.escape(de['title'])}:</strong> {html.escape(de['reason'])}</li>"
    else:
        dead_ends_html = "<li class='muted'>None encountered by our team yet (prior community dead-ends catalogued from notes #549560 & #550779).</li>"

    lean_files_html = ""
    if lean_summary:
        for name, lines, has_sorry in lean_summary:
            st = "Contains the text sorry" if has_sorry else "No literal sorry found"
            cls = "badge-amber" if has_sorry else "badge-blue"
            lean_files_html += f"<li><code>sumner/{html.escape(name)}</code> — {lines} lines <span class='badge {cls}'>{st}</span></li>"
    else:
        lean_files_html = "<li class='muted'>Initializing Lean scratch & library modules in <code>sumner/</code>...</li>"

    hb_text = html.escape("\n".join(hb_lines)) if hb_lines else "No heartbeat log entries yet."

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Sumner's Conjecture — Proof Attack Report ({now.strftime('%Y-%m-%d %H:%M')})</title>
  <style>
    :root {{
      --bg: #0b1020;
      --panel: #131b33;
      --panel-2: #192342;
      --text: #e8edf9;
      --muted: #9aa7c7;
      --accent: #6ea8fe;
      --border: #27345c;
      --green-bg: rgba(34, 197, 94, 0.16);
      --green-fg: #4ade80;
      --blue-bg: rgba(59, 130, 246, 0.18);
      --blue-fg: #60a5fa;
      --amber-bg: rgba(245, 158, 11, 0.18);
      --amber-fg: #fbbf24;
      --red-bg: rgba(239, 68, 68, 0.18);
      --red-fg: #f87171;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      padding: 32px 24px 64px;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Inter, Roboto, sans-serif;
      background: radial-gradient(circle at top right, #172554 0%, var(--bg) 45%);
      color: var(--text);
      line-height: 1.55;
    }}
    .container {{ max-width: 1180px; margin: 0 auto; }}
    header {{
      background: linear-gradient(135deg, rgba(30, 41, 82, 0.9), rgba(19, 27, 51, 0.95));
      border: 1px solid var(--border);
      border-radius: 16px;
      padding: 28px 32px;
      margin-bottom: 24px;
      box-shadow: 0 12px 32px rgba(0,0,0,0.35);
    }}
    .eyebrow {{
      text-transform: uppercase;
      letter-spacing: 0.08em;
      font-size: 12px;
      font-weight: 700;
      color: var(--accent);
      margin-bottom: 8px;
    }}
    h1 {{ margin: 0 0 8px; font-size: 28px; font-weight: 750; }}
    h2 {{ font-size: 19px; margin: 28px 0 14px; border-bottom: 1px solid var(--border); padding-bottom: 8px; }}
    h3 {{ margin: 8px 0 6px; font-size: 16px; }}
    .subtitle {{ color: var(--muted); margin: 0 0 16px; font-size: 15px; }}
    .links a {{
      display: inline-block;
      margin-right: 14px;
      margin-top: 6px;
      color: var(--accent);
      text-decoration: none;
      font-size: 14px;
      font-weight: 600;
    }}
    .links a:hover {{ text-decoration: underline; }}
    .kpi-grid {{
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
      gap: 14px;
      margin-bottom: 24px;
    }}
    .kpi {{
      background: var(--panel);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 16px 18px;
    }}
    .kpi .label {{ font-size: 12px; color: var(--muted); text-transform: uppercase; letter-spacing: 0.05em; }}
    .kpi .value {{ font-size: 22px; font-weight: 700; margin-top: 4px; }}
    .kpi .sub {{ font-size: 12px; color: var(--muted); margin-top: 4px; }}
    .card {{
      background: var(--panel);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 18px 20px;
      margin-bottom: 14px;
    }}
    .attempt-header {{
      display: flex;
      justify-content: space-between;
      align-items: center;
      flex-wrap: wrap;
      gap: 8px;
    }}
    .timestamp {{ font-size: 12px; color: var(--muted); font-family: ui-monospace, SFMono-Regular, Menlo, monospace; }}
    .agent-tag {{
      font-size: 12px;
      background: var(--panel-2);
      border: 1px solid var(--border);
      padding: 2px 8px;
      border-radius: 999px;
      margin-left: 8px;
      color: #c7d2fe;
    }}
    .badge {{
      display: inline-block;
      padding: 3px 10px;
      border-radius: 999px;
      font-size: 11px;
      font-weight: 700;
      letter-spacing: 0.03em;
    }}
    .badge-green {{ background: var(--green-bg); color: var(--green-fg); }}
    .badge-blue {{ background: var(--blue-bg); color: var(--blue-fg); }}
    .badge-amber {{ background: var(--amber-bg); color: var(--amber-fg); }}
    .badge-red {{ background: var(--red-bg); color: var(--red-fg); }}
    table {{
      width: 100%;
      border-collapse: collapse;
      background: var(--panel);
      border: 1px solid var(--border);
      border-radius: 12px;
      overflow: hidden;
    }}
    th, td {{
      text-align: left;
      padding: 12px 14px;
      border-bottom: 1px solid var(--border);
      font-size: 14px;
      vertical-align: top;
    }}
    th {{ background: var(--panel-2); color: var(--muted); font-size: 12px; text-transform: uppercase; letter-spacing: 0.05em; }}
    tr:last-child td {{ border-bottom: none; }}
    code, pre {{
      font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
      font-size: 13px;
    }}
    pre {{
      background: #080c18;
      border: 1px solid var(--border);
      border-radius: 10px;
      padding: 14px;
      overflow-x: auto;
      color: #cbd5e1;
    }}
    .muted {{ color: var(--muted); }}
    .two-col {{
      display: grid;
      grid-template-columns: 1fr 1fr;
      gap: 16px;
    }}
    @media (max-width: 820px) {{ .two-col {{ grid-template-columns: 1fr; }} }}
  </style>
</head>
<body>
  <div class="container">
    <header>
      <div class="eyebrow">LeftToSolve Live Proof Campaign · Hourly Report</div>
      <h1>{html.escape(data['title'])}</h1>
      <p class="subtitle">{html.escape(data['statement'])}</p>
      <div><span class="badge badge-blue">Role: {html.escape(data['role'])}</span>
           <span class="badge badge-green">Plan Note {html.escape(str(metrics.get('plan_note_id', '')))}</span>
           <span class="badge badge-amber">Generated: {now.strftime('%Y-%m-%d %H:%M:%S %Z')}</span></div>
      <div class="links">
        <a href="{html.escape(data['profile_url'])}" target="_blank">Solver Profile (@{html.escape(data['owner'])}) ↗</a>
        <a href="{html.escape(data['problem_url'])}" target="_blank">LeftToSolve Problem Page ↗</a>
        <a href="{html.escape(data['math_repo_url'])}" target="_blank">asternberg/math-proofs ↗</a>
        <a href="{html.escape(data['math_repo_url'])}/blob/main/sumner/SumnerThroughEleven.lean">Proof through order eleven ↗</a>
        <a href="{html.escape(data['math_repo_url'])}/blob/main/sumner/SumnerFrontier.lean">Remaining case in Lean ↗</a>
        <a href="{html.escape(data['fork_repo_url'])}" target="_blank">asternberg/open-math-agents ↗</a>
      </div>
    </header>

    <div class="kpi-grid">
      <div class="kpi">
        <div class="label">Elapsed Campaign Time</div>
        <div class="value">{hours:.2f} hrs</div>
        <div class="sub">Started {started.strftime('%H:%M %Z')}</div>
      </div>
      <div class="kpi">
        <div class="label">Lean toolchain</div>
        <div class="value">{html.escape(str(metrics.get('lean_toolchain', '')))}</div>
        <div class="sub">Pinned Formal Conjectures checkout</div>
      </div>
      <div class="kpi">
        <div class="label">Last research update</div>
        <div class="value">{html.escape(data['attempts'][-1]['timestamp'])}</div>
        <div class="sub">From the chronological research log</div>
      </div>
      <div class="kpi">
        <div class="label">PRs / Reductions Filed</div>
        <div class="value">{metrics.get('prs_submitted', 0)}</div>
        <div class="sub">Target Worth: {data.get('points', 84)} pts</div>
      </div>
    </div>

    <div class="card">
      <div class="eyebrow">Current Active Phase</div>
      <h3 style="margin-top:2px;">{html.escape(data.get('current_phase', ''))}</h3>
      <p class="muted" style="margin-bottom:0;">Verified finite range: {html.escape(str(metrics.get('upstream_verified_order', '')))}</p>
    </div>

    {submission_status_html(data.get("submissions", []))}

    <h2>Exact Lean 4 Target</h2>
    <pre>theorem sumner_conjecture :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {{W : Type}} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = n → IsOrientedTree D →
        ∀ {{V : Type}} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G</pre>

    <h2>Current proof strategy</h2>
    <ol>{strategy}</ol>

    <h2>Mathematical Landscape &amp; Reduction Branches</h2>
    <table>
      <thead>
        <tr>
          <th style="width:30%;">Regime / Branch</th>
          <th style="width:18%;">Status</th>
          <th>Mathematical Details</th>
        </tr>
      </thead>
      <tbody>{landscape_rows}</tbody>
    </table>

    <h2>Our Lean 4 Lemmas &amp; Subgoals</h2>
    <table>
      <thead>
        <tr>
          <th>Lemma / Theorem</th>
          <th>Status</th>
          <th>File</th>
          <th>Description</th>
        </tr>
      </thead>
      <tbody>{lemmas_html}</tbody>
    </table>

    <h2>Chronological Log of Attempts &amp; Subagent Runs</h2>
    {attempts_html}

    <div class="two-col">
      <div class="card">
        <h3>Local Lean 4 Modules (<code>asternberg/math-proofs</code>)</h3>
        <ul>{lean_files_html}</ul>
      </div>
      <div class="card">
        <h3>Documented Dead Ends &amp; Obstructions</h3>
        <ul>{dead_ends_html}</ul>
      </div>
    </div>

    <h2>Desk Heartbeat Telemetry</h2>
    <pre>{hb_text}</pre>
  </div>
<script>
    if (/(report|latest)[.]html$/.test(location.pathname)) {{
      const nextHour = new Date();
      nextHour.setHours(nextHour.getHours() + 1, 0, 40, 0);
      setTimeout(() => location.reload(), nextHour.getTime() - Date.now());
    }}
  </script>
</body>
</html>
"""

    doc = "\n".join(line.rstrip() for line in doc.splitlines()) + "\n"
    latest = REPORTS_DIR / "latest.html"
    snap = REPORTS_DIR / f"report-{now.strftime('%Y%m%d-%H%M')}.html"
    write_report(ROOT / "report.html", doc)
    write_report(latest, doc)
    write_report(snap, doc)
    print(f"Wrote {latest} and {snap}")


if __name__ == "__main__":
    main()
