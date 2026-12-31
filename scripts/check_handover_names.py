#!/usr/bin/env python3
"""Check that every Lean name cited in handover/cc-065, cc-090, cc-120, cc-116, cc-142, cc-142-rest, cc-142-audit, cc-167, star24, star25, star30, star31, star32, star33, star34, star35, star36, star37, cc-126, audit-186, fidelity-standard, omissions, cc-124, cc-135, cc-137-prefix, cc-135-2, cc-151, cc-155, cc-152-2, cc-177, cc-189 exists in the sources.

A citation is a word in backquotes in a Markdown file there, or a word with an
underscore in a column of a CSV table there whose name begins with `lean`. File names, commit hashes and WORDS are left out. Says nothing about whether the prose describes the theorem rightly.
"""
import csv, glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIRS = [os.path.join(ROOT, "handover", d) for d in ("cc-065", "cc-090", "cc-120", "cc-116", "cc-142", "cc-142-rest", "cc-142-audit", "cc-167", "star24", "star25", "star30", "star31", "star32", "star33", "star34", "star35", "star36", "star37", "cc-126", "audit-186", "fidelity-standard", "omissions", "cc-124", "cc-135", "cc-137-prefix", "cc-135-2", "cc-151", "cc-155", "cc-152-2", "cc-177", "cc-189")]
NAME = re.compile(r"[A-Za-z][\w'.]*")
# keywords, Lean's own axioms, a file, the variable for a set of axioms, values of
# `CompMode` and `RedMode`, a column of a table, words of Lean and Coq
WORDS = {"off", "strict", "order", "letters", "expressions", "evidence_class", "Prop", "Admitted", "native_decide", "sorry", "admit", "axiom", "propext", "Classical.choice", "Quot.sound", "SHA256SUMS", "Ax"}


def declared():
    out = set()
    for f in glob.glob(os.path.join(ROOT, "Research", "**", "*.lean"), recursive=True):
        with open(f, encoding="utf8") as h:
            text = h.read()
        out |= {n.split(".")[-1] for n in re.findall(
            r"^\s*(?:noncomputable )?(?:theorem|def|abbrev|structure|inductive|instance) ([\w'.]+)", text, re.M)}
        out.add(os.path.basename(f)[:-5])
    return out


def cited():
    for d in DIRS:
        for f in sorted(glob.glob(os.path.join(d, "*.md"))):
            with open(f, encoding="utf8") as h:
                text = re.sub(r"```.*?```", "", h.read(), flags=re.S)
            for w in re.findall(r"`([^`\n]+)`", text):
                if NAME.fullmatch(w) and w not in WORDS and not w.endswith((".md", ".csv", ".py", ".lean", ".sh")) and not re.fullmatch(r"[0-9a-f]{7,64}", w):
                    yield os.path.relpath(f, ROOT), w
        for f in sorted(glob.glob(os.path.join(d, "*.csv"))):
            with open(f, encoding="utf8", newline="") as h:
                for r in csv.DictReader(h):
                    for k in r:
                        if k.startswith("lean"):
                            for w in NAME.findall(r[k]):
                                if "_" in w:
                                    yield os.path.relpath(f, ROOT), w


def main():
    have, seen = declared(), list(cited())
    bad = sorted({(f, w) for f, w in seen if w.split(".")[-1] not in have})
    for f, w in bad:
        print(f"{f}: no declaration named {w}")
    if bad or not seen:
        return 1
    print(f"{len(set(w for _, w in seen))} cited names, all declared")
    return 0


if __name__ == "__main__":
    sys.exit(main())
