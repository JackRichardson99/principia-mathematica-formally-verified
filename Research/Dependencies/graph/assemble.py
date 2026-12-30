#!/usr/bin/env python3
"""Put the pinned review checkpoints together in a scratch directory, compile, extract (CC-143).

    assemble.py TREE            the directory is made new; it must not exist

No single branch holds all the material: PRs are stacked side by side. This reads the commits
in sources.json with `git archive`, lays the files that each one changes over the base, compiles
every module, and runs ExtractDeps.lean. Nothing is merged and no branch is touched. It stops if
two commits change one Lean file or table in different ways, unless one contains the other.
Output: TREE, TREE/SOURCES.txt and TREE/raw.txt. Needs `lake` and `lean` 4.35.0.
"""
import io, json, os, re, subprocess, sys, tarfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
# The files that two checkpoints may both extend, and that the graph does not read.
SKIP = re.compile(r"^(\.github/|scripts/|CLAUDE-|STATUS|README|Research/Dependencies/graph/|.*SHA256SUMS$)")


def git(*a):
    return subprocess.run(["git", "-C", str(REPO), *a], check=True, capture_output=True).stdout


def lay(commit, tree, paths=()):
    with tarfile.open(fileobj=io.BytesIO(git("archive", commit, *paths))) as t:
        t.extractall(tree, filter="data")


def sources(tree):
    src = json.loads((HERE / "sources.json").read_text(encoding="utf8"))
    base = src["base"]["commit"]
    lay(base, tree)
    owner, lines = {}, [f"base `{base[:7]}`: {src['base']['what']}"]
    contains = lambda a, b: subprocess.run(["git", "-C", str(REPO), "merge-base", "--is-ancestor", b, a]).returncode == 0
    for o in src["overlays"]:
        c = o["commit"]
        if "external" in o and subprocess.run(["git", "-C", str(REPO), "cat-file", "-e", c + "^{commit}"], capture_output=True).returncode:
            sys.exit(f"{c[:7]} ({o['what']}) is in no branch that is merged. Fetch it first: git fetch origin {o['external']}")
        if not contains(c, base):
            sys.exit(f"{c[:7]} ({o['what']}) is not built on the base")
        out = git("diff", "--name-status", "--no-renames", "-z", base, c).decode().split("\0")
        take = []
        for st, path in zip(out[::2], out[1::2]):
            if SKIP.match(path):
                continue
            if st == "D":
                sys.exit(f"{c[:7]} deletes {path}: not foreseen")
            new, old = git("rev-parse", f"{c}:{path}"), owner.get(path)
            if old and old[1] != new:
                if contains(old[0], c):
                    continue
                if not contains(c, old[0]):
                    sys.exit(f"{path}: changed differently in {old[0][:7]} and {c[:7]}")
            owner[path] = (c, new)
            take.append(path)
        if take:
            lay(c, tree, take)
        lines.append(f"`{c[:7]}`: {o['what']}")
    (tree / "SOURCES.txt").write_text("\n".join(lines) + "\n", encoding="utf8")


def compile_all(tree):
    subprocess.run(["lake", "build", "Solution", "Calculus"], cwd=tree, check=True, stdout=subprocess.DEVNULL)
    out = tree / ".lake" / "build" / "lib" / "lean"
    mods = {}
    for f in sorted((tree / "Research").rglob("*.lean")):
        rel = f.relative_to(tree)
        if rel.parts[1] == "Dependencies":
            continue
        code = re.sub(r"/-.*?-/", "", f.read_text(encoding="utf8"), flags=re.S)
        if re.search(r"^\s*axiom\b|\bsorry\b|\badmit\b|\bnative_decide\b", re.sub(r"--.*", "", code), re.M):
            sys.exit(f"{rel}: axiom, sorry, admit or native_decide in the source")
        mods[".".join(rel.with_suffix("").parts)] = re.findall(r"^import (Research\.\S+)", f.read_text(encoding="utf8"), re.M)
    env = dict(os.environ, LEAN_PATH=str(out))

    def one(m):
        rel = m.replace(".", "/")
        (out / rel).parent.mkdir(parents=True, exist_ok=True)
        r = subprocess.run(["lean", "-o", str(out / (rel + ".olean")), rel + ".lean"], cwd=tree, env=env, capture_output=True, text=True)
        if r.returncode or "declaration uses" in r.stdout:
            sys.exit(f"{m}:\n{(r.stdout + r.stderr)[-3000:]}")
        return m

    done, jobs = set(), {}
    with ThreadPoolExecutor(os.cpu_count() or 2) as pool:
        while len(done) < len(mods):
            for m, needs in mods.items():
                if m not in jobs and done.issuperset(needs):
                    jobs[m] = pool.submit(one, m)
            busy = [f for m, f in jobs.items() if m not in done]
            if not busy:
                sys.exit("circular imports")
            for f in wait(busy, return_when=FIRST_COMPLETED)[0]:
                try:
                    done.add(f.result())
                except SystemExit as e:
                    print(e, file=sys.stderr)
                    os._exit(1)
    raw = subprocess.run(["lean", "--run", str(HERE / "ExtractDeps.lean"), str(out), "Calculus", "Solution", *sorted(mods)],
                         cwd=tree, env=env, capture_output=True, text=True)
    if raw.returncode:
        sys.exit(raw.stderr[-3000:])
    (tree / "raw.txt").write_text(raw.stdout, encoding="utf8")
    print(f"{len(mods) + 2} modules compiled; {raw.stdout.count(chr(10) + 'C' + chr(9))} constants")


def main():
    tree = Path(sys.argv[1]).resolve()
    tree.mkdir(parents=True)
    sources(tree)
    compile_all(tree)


if __name__ == "__main__":
    main()
