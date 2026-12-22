"""CL-018 · Implementation ledger for Section B (∗9 onward) in SectionB.lean.

Reads Research/M2/SectionB.lean and, optionally, the output of
`lake env lean Research/M2/SectionB.lean` (its `#print axioms` lines).
Writes one CSV row per top-level declaration and per Trace constructor, with
the PM numbers and pages cited by the comment directly above it or by its
`pmNNN` name. It records citations only; it does not check them against the
printed text.

Usage: python3 Research/M2/section_b_ledger.py [axioms.log] > ledger.csv
       python3 Research/M2/section_b_ledger.py --by-number > numbers.csv
The second form lists every PM number cited anywhere in the file, with the
lines that cite it and the namespace each line stands in.
"""
import csv
import re
import sys

SRC = "Research/M2/SectionB.lean"
PM = re.compile(r"∗(\d+)·(\d+)")
PAGE = re.compile(r"\bpp?\. ?(\d+(?:[–-]\d+)?)")
DECL = re.compile(r"^(theorem|def|abbrev|structure|inductive)\s+([^\s:({\[]+)")
CTOR = re.compile(r"^  \| (\w+)")


def name_number(name):
    """pm913 -> ∗9·13; pm101 -> ∗10·1; pm21 -> ∗2·1; others -> none."""
    m = re.match(r"^pm(\d+)$", name) or re.match(r"^pm(\d+)_", name)
    if not m or len(m.group(1)) < 2:
        return []
    d = m.group(1)
    if d.startswith("10") and len(d) > 2:
        return ["∗10·" + d[2:]]
    return ["∗" + d[0] + "·" + d[1:]]


def namespace_number(ns):
    """Scope921 -> ∗9·21, Scope93 -> ∗9·3 (the file's naming convention)."""
    for n in reversed(ns):
        m = re.match(r"^Scope9(\d+)$", n)
        if m:
            return "∗9·" + m.group(1)
    return ""


def read_axioms(path):
    out = {}
    for line in open(path, encoding="utf-8"):
        m = re.match(r"'([^']+)' (does not depend on any axioms|depends on axioms: (.*))", line.strip())
        if m:
            out[m.group(1)] = "none" if m.group(3) is None else m.group(3)
    return out


def by_number():
    ns, found = [], {}
    for i, line in enumerate(open(SRC, encoding="utf-8").read().splitlines(), 1):
        s = line.strip()
        if s.startswith("namespace "):
            ns.append(s.split()[1])
        elif s.startswith("end ") and ns and s.split()[1] == ns[-1]:
            ns.pop()
        for x in PM.findall(line):
            found.setdefault("∗%s·%s" % x, []).append((i, ".".join(ns)))
    key = lambda n: [int(p) for p in n[1:].split("·")]
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["pm_number", "citing_lines", "namespaces"])
    for n in sorted(found, key=key):
        w.writerow([n, " ".join(str(i) for i, _ in found[n]),
                    " ".join(dict.fromkeys(s for _, s in found[n]))])


def main():
    if sys.argv[1:] == ["--by-number"]:
        return by_number()
    axioms = read_axioms(sys.argv[1]) if len(sys.argv) > 1 else {}
    ns, comment, rows = [], [], []
    open_block, in_trace = False, False
    for i, line in enumerate(open(SRC, encoding="utf-8").read().splitlines(), 1):
        s = line.strip()
        if open_block:
            comment.append(s)
            open_block = "-/" not in s
            continue
        if s.startswith("/-"):
            comment = [s]
            open_block = "-/" not in s
            continue
        if s.startswith("--"):
            comment.append(s)
            continue
        if s.startswith("namespace "):
            ns.append(s.split()[1]); comment = []; continue
        if s.startswith("end ") and ns and s.split()[1] == ns[-1]:
            ns.pop(); comment = []; continue
        m = DECL.match(line)
        c = CTOR.match(line) if in_trace else None
        if m or c:
            kind, name = (m.group(1), m.group(2)) if m else ("Trace constructor", c.group(1))
            text = " ".join(comment)
            nums = list(dict.fromkeys(["∗%s·%s" % x for x in PM.findall(text)] + name_number(name)))
            full = ".".join(ns + ([name] if m else ["Trace", name]))
            clean = re.sub(r"/--|/-|-/|--", " ", text)
            rows.append({
                "line": i, "kind": kind, "declaration": full,
                "pm_references": " ".join(nums),
                "namespace_number": namespace_number(ns),
                "pages_cited": " ".join(dict.fromkeys(PAGE.findall(text))),
                "axioms": axioms.get(full, "not printed"),
                "comment": re.sub(r"\s+", " ", clean).strip()[:200],
            })
            comment = []
            if m:
                in_trace = name == "Trace"
            continue
        if s and not line.startswith(" "):
            in_trace = False
        if s and not s.startswith("|"):
            comment = []
    w = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)


if __name__ == "__main__":
    main()
