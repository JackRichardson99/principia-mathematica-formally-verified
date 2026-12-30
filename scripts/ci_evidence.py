#!/usr/bin/env python3
"""CC-190: writes handover/cc-190/CI-EVIDENCE.csv, the GitHub runs on the commits of the round, as GitHub gives them.

It needs `gh` and network access, and the answer changes while a run is going on. So CI does not check this file.
Every line can be checked at https://github.com/<repository>/actions/runs/<run>.
"""
import csv, json, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from round_inventory import ROUNDS          # noqa: E402

REPO = "jackrichardson99/principia-mathematica-formally-verified"


def main():
    rows = []
    for pr, head, *_ in ROUNDS["cc-190"]:
        got = json.loads(subprocess.run(["gh", "api", f"repos/{REPO}/actions/runs?head_sha={head}&per_page=100"], check=True, capture_output=True).stdout)
        for r in sorted(got["workflow_runs"], key=lambda r: (r["name"], r["event"], r["id"])):
            jobs = json.loads(subprocess.run(["gh", "api", f"repos/{REPO}/actions/runs/{r['id']}/jobs"], check=True, capture_output=True).stdout)["jobs"]
            rows += [[f"#{pr}", head, r["name"], j["name"], r["event"], r["id"], j["conclusion"] or j["status"], j["completed_at"] or ""] for j in jobs]
    with open(ROOT / "handover/cc-190/CI-EVIDENCE.csv", "w", encoding="utf8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["pull_request", "commit", "workflow", "job", "event", "run", "result", "completed_at"])
        w.writerows(rows)
    bad = [r for r in rows if r[6] != "success"]
    print(f"{len(rows)} jobs, {len(bad)} without success")
    for r in bad:
        print(*r)


if __name__ == "__main__":
    main()
