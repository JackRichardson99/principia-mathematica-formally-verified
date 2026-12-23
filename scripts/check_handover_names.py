#!/usr/bin/env python3
"""Check that every Lean name cited in handover/cc-065 exists in the sources.

A citation is a word in backquotes in a Markdown file there, or a word with an
underscore in the columns `lean_positive` and `lean_negative` of
STAR-13-STRENGTH.csv. File names, commit hashes and WORDS are left out. Says nothing about whether the prose describes the theorem rightly.
"""
import csv, glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(ROOT, "handover", "cc-065")
NAME = re.compile(r"[A-Za-z][\w'.]*")
WORDS = {"sorry", "admit", "Ax"}  # keywords, and the variable for a set of axioms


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
    for f in glob.glob(os.path.join(DIR, "*.md")):
        with open(f, encoding="utf8") as h:
            text = re.sub(r"```.*?```", "", h.read(), flags=re.S)
        for w in re.findall(r"`([^`\n]+)`", text):
            if NAME.fullmatch(w) and w not in WORDS and not w.endswith((".md", ".csv", ".py", ".lean", ".sh")) and not re.fullmatch(r"[0-9a-f]{7,40}", w):
                yield os.path.basename(f), w
    with open(os.path.join(DIR, "STAR-13-STRENGTH.csv"), encoding="utf8", newline="") as h:
        for r in csv.DictReader(h):
            for w in NAME.findall(r["lean_positive"] + " " + r["lean_negative"]):
                if "_" in w:
                    yield "STAR-13-STRENGTH.csv", w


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
