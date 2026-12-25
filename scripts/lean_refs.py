#!/usr/bin/env python3
"""List the numbered propositions each Lean proof in Solution.lean refers to.

Usage: python3 scripts/lean_refs.py [--check] [CHAPTER-N.md ...]

A reference is a PM_x_y theorem named in the proof term, a primitive constructor of
Derives (Taut ∗1·2, Add ∗1·3, Perm ∗1·4, Assoc ∗1·5, Sum ∗1·6), or, for each derived
rule of namespace Principia.Rule that the proof uses, the references of that rule,
followed recursively. The definitions ∗1·01, ∗2·33, ∗3·01, ∗3·02, ∗4·01, ∗4·02 and
∗4·34 and detachment (∗1·11) are left out, as in the chapter reports.

With --check, compare the "Lean references" column of each chapter report given with
this computation and exit non-zero on any difference.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFINITIONS = {"3_01", "3_02", "4_01", "4_02", "4_34", "2_33"}
PRIMITIVES = {"taut": "∗1·2", "add": "∗1·3", "perm": "∗1·4", "assoc": "∗1·5", "sum": "∗1·6"}


def load(path=ROOT / "Solution.lean"):
    src = path.read_text(encoding="utf-8")
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"^#print.*$", "", src, flags=re.M)
    rules = set()
    for block in re.findall(r"^namespace Principia\.Rule\n(.*?)^end Principia\.Rule", src, re.S | re.M):
        rules |= set(re.findall(r"^theorem (\w+)", block, re.M))
    bodies = {}
    for chunk in re.split(r"\n(?=theorem |example |def |namespace |end |open )", src):
        m = re.match(r"theorem (?:Principia\.)?(\S+)", chunk)
        if m and ":=" in chunk:
            bodies[m.group(1)] = chunk.split(":=", 1)[1]
    return bodies, rules


def rule_uses(body, rules):
    """Track simple layout-style have/let bindings in the project proofs.

    A binding is visible after its initializer, until a dedent. Explicit
    qualification still reaches the rule. This scanner is not a Lean parser.
    """
    uses = set()
    bindings = []  # indentation, name, initializer still open
    for raw in body.splitlines():
        code = raw.partition("--")[0].rstrip()
        if not code:
            continue
        line = code.lstrip()
        indent = len(code) - len(line)
        bindings = [(level, name, pending and indent > level)
                    for level, name, pending in bindings if level <= indent]
        local = {name for _, name, pending in bindings if not pending}
        decl = re.match(r"(?:have|let)\s+(\w+)\b", line)
        if decl:
            line = line[decl.end():]
        for token in re.findall(r"[\w.']+", line):
            if token in rules and token not in local:
                uses.add(token)
            elif token.startswith(("Principia.Rule.", "Rule.")):
                name = token.split(".")[-1]
                if name in rules:
                    uses.add(name)
        if decl and decl[1] in rules:
            bindings.append((indent, decl[1], True))
    return uses


def references(name, bodies, rules, memo=None):
    memo = {} if memo is None else memo
    if name in memo:
        return memo[name]
    body = bodies[name]
    out = {f"∗{a}·{b}" for a, b in re.findall(r"\bPM_(\d+)_(\d+)\b", body) if f"{a}_{b}" not in DEFINITIONS}
    out |= {v for k, v in PRIMITIVES.items() if re.search(rf"\bDerives\.{k}\b", body)}
    for rule in rule_uses(body, rules) - {name}:
        out |= references(rule, bodies, rules, memo)
    memo[name] = out
    return out


def direct_references(name, bodies):
    """Direct references in the convention of the ∗2 report: ·N for ∗2·N, lowercase primitives."""
    body = bodies[name]
    out = {("·" + b if a == "2" else f"∗{a}·{b}") for a, b in re.findall(r"\bPM_(\d+)_(\d+)\b", body)
           if f"{a}_{b}" not in DEFINITIONS}
    out |= {k for k in PRIMITIVES if re.search(rf"\bDerives\.{k}\b", body)}
    return out


def check_direct(path, bodies):
    """Compare the "Direct references" column of the ∗2 report, as sets, with the proofs."""
    bad = 0
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\| \[∗2·(\d+)\]", line)
        if not m:
            continue
        name = "PM_2_" + m.group(1)
        if name not in bodies:
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        report = {x.strip() for x in cells[3].split(",") if x.strip()}
        proof = direct_references(name, bodies)
        if report != proof:
            bad += 1
            print(f"{path}: ∗2·{m.group(1)}: report has {sorted(report)}, proof has {sorted(proof)}")
    return bad


def order(ref):
    chapter, number = ref[1:].split("·")
    return int(chapter), float("0." + number)


def fmt(refs):
    return ", ".join(sorted(refs, key=order))


def check(paths, bodies, rules):
    bad = 0
    for path in paths:
        for line in Path(path).read_text(encoding="utf-8").splitlines():
            m = re.match(r"^\| (∗\d+·\d+) \|", line)
            if not m:
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            name = "PM_" + m.group(1)[1:].replace("·", "_")
            if name not in bodies:
                continue
            want = fmt(references(name, bodies, rules))
            if cells[4] != want:
                bad += 1
                print(f"{path}: {m.group(1)}: report has [{cells[4]}], proof has [{want}]")
    return bad


def main(argv):
    bodies, rules = load()
    if argv and argv[0] == "--check":
        bad = check(argv[1:], bodies, rules)
        print(f"{bad} mismatch(es)")
        return 1 if bad else 0
    for name in argv or sorted(n for n in bodies if n.startswith("PM_")):
        print(name, "|", fmt(references(name, bodies, rules)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
