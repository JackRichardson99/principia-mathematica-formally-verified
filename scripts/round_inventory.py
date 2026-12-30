#!/usr/bin/env python3
"""CC-145: inventories of the draft pull requests of CC-125 to CC-143, read from their commits.

Writes, in handover/cc-145 (#191 to #196), handover/cc-145-2 (#197 to #200),
handover/cc-145-3 (#201 to #204), handover/cc-145-4 (#205 and #206), handover/cc-170 (#207 to #214),
handover/cc-170-2 (#216 to #219)
and handover/cc-190 (#184, #185 and #220 on):
  CHANGED-FILES.csv       every file that each pull request changes against the one below it
  THEOREMS.csv            every theorem that is new in these pull requests, with its axioms as recorded
  HISTORICAL-CLASSES.csv  every route that has a class of CC-126; from cc-145-3 on with its local and its inherited class
Nothing is judged here: the records of each pull request are copied, with the commit they come from.
`EVIDENCE.csv` in the last three is written by hand; only its references are checked.
`--check` writes nothing and fails if a file differs. The commits must have been fetched.
"""
import csv, io, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# pull request, head, the commit below it, its record of theorems, its table of classes
ROUNDS = {"cc-145": [
    (191, "0a7ae8afaef1cad0b0c681e264337bbbff8962fd", "4218bf56", None, None),
    (192, "ad5fc30f52b0f3c40cc0beac605fefbc499ed37e", "dac647e7", "cc-137", None),
    (193, "af09d9c079e39c804a50840a14bc42c939bdb2fd", "63ee72f0", "cc-126", "ROUTE-CLASSES.csv"),
    (194, "8e4cf743887f933276c394516aa63b1be15f7676", "803c2970", None, None),        # the graph; the handover is a later commit
    (195, "a74fe8680866942cef2ad82b946590a359e08d3b", "63ee72f0", "cc-142", "STAR-22-ROUTES.csv"),
    (196, "da0372d9faa7e0805d0a9147eb4dad05983b2f09", "dac647e7", "cc-135", None)],
    "cc-145-2": [
    (197, "0bbd9a595cff8cbcc830683e25d4d1621246bbe6", "da0372d9", "cc-137-prefix", None),
    (198, "7678bde8c97e9cd4073fac6930cef4fd688227b9", "a74fe868", "cc-142-rest", "STAR-22-REST-ROUTES.csv"),
    (199, "19e32d3e3b9d2b46dfac028ae3ada6e13b6c15b5", "cef4f106", None, None),              # the graph; the handover is a later commit
    (200, "86469d50fbc70d8a8f6d922d61746a3a6a29baf8", "af09d9c0", "audit-186", "ROUTE-CLASSES.csv")],
    "cc-145-3": [
    (201, "e1eb9dbf213c855eb74cf9f994c8a47ba8ea55a7", "7678bde8", "cc-142-audit", "ROUTE-CLASSES.csv"),
    (202, "798a3e95b4d92c30f830ce37fe2e4b626686b7eb", "86469d50", "fidelity-standard", "ROUTE-CLASSES.csv"),
    (203, "1b249399c0e97e869f4813cf8c73e15bf3acd91c", "0bbd9a59", "cc-135-2", None),
    (204, "4e64a11ad6218386e4b126b6491fcfa0e23c8148", "495498ba", None, None)],
    "cc-145-4": [
    (205, "61191f01ba4ec88942cdf3877099a3a9d3261cdb", "1f8a2b94", None, None),              # the graph; the handover is a later commit
    (206, "99a9534704ccb6ef4423f97b80d3e35f2b6326e6", "798a3e95", "fidelity-standard", "ROUTE-CLASSES.csv")],
    "cc-170": [
    (207, "a652dd441290f25adbc9370b61f254c2d1c9f6e6", "2fe3d284", None, None),
    (208, "63a141554c67f495f862aa6883f674b733018dee", "a863a248", None, None),
    (209, "d6012248aa24ddb9a735143e2b234966c0a5c12a", "97022f7f", "cc-155", None),
    (210, "21f1a1851a777c85102fc8dcb9fda6e3f5067a5a", "99a95347", None, None),
    (211, "a9a6f42d5e5de82d39f75ecd644665fe8976c4bc", "e1eb9dbf", "cc-167", "ROUTE-CLASSES.csv"),
    (212, "97022f7fbcbc4082595095a3ac5c29df3bf1574c", "1b249399", "cc-151", None),
    (213, "bdb10a116bc2872bf55a4d68183bf46175e4051e", "21f1a185", "fidelity-standard", "ROUTE-CLASSES.csv"),
    (214, "dcacd51119032404832bfcfa64ca83dfa698a144", "a652dd44", None, None)],
    "cc-170-2": [
    (216, "b9bb758ad915089ed637a001f8998570425a8bf4", "bdb10a11", "fidelity-standard", "ROUTE-CLASSES.csv"),
    (217, "5f7c0d7fd99e0e4de2b454d637bec4073458fe12", "97022f7f", "cc-152-2", None),
    (218, "82052fb269d724a470529acdd0958349de5ba3de", "a9a6f42d", "star24", "ROUTE-CLASSES.csv"),
    (219, "a276db9c4368be762678f9daf9acf24bc07f68b2", "c45241aa", None, None)],       # the graph; the handover is a later commit
    "cc-190": [
    (184, "838ead7e07cd17f0f067fa31135f29cc88d5083e", "a863a248", None, None),
    (185, "932faa5883868a4c4ce70a64ff3d83aa6ee4f7b9", "5f04b2aa", None, None),        # moved on 29 December, texts and comments
    (220, "a07f556c97d086a610937402981327d5e886c699", "02d57f88", None, None),
    (221, "712434ce6881fb9857e06428dd14b47819405980", "5f7c0d7f", "cc-177", None),
    (222, "6e788d8f09004f6b43d2175b2066bfade28d2bd9", "b9bb758a", "fidelity-standard", "ROUTE-CLASSES.csv"),
    (223, "5a57990390dc6cd92a85d88170b1300958117874", "82052fb2", "cc-167", "ROUTE-CLASSES.csv"),
    (224, "ee3bb33cdbb2ac2485d9f9bad0d61bea8fd1ee60", "5a57990", "star25", "ROUTE-CLASSES.csv"),
    (225, "b52f9008c870b6f672f569f06923c4642a8db4ba", "0a7ae8af", None, None),
    (226, "c28a21d7998eee73a4b74bcdf0be04e2cd97ce92", "8242a2ad", "cc-189", None)]}       # below it: #209 and #221 joined
# Pull requests that a checkpoint cites and that are not in its round or an earlier one: where they stood then.
STOOD_AT = {"cc-170": [(185, "5f04b2aaac34a12d5c60a25c6f19969a03bf2f36")]}
# The columns of the approved standard, version 2.1. The last two are only in the table of ∗22; elsewhere the figures would be the same.
APPROVED = ["number", "page", "basis", "local_class", "inherited_class", "inherits", "class_before", "standard", "tacit_steps", "exchanges",
            "discharged_by_definition", "emendations", "uncited", "lean_route", "lean_other_proof", "reason", "inherited_class_with_omitted", "inherits_with_omitted"]


def git(*a):
    return subprocess.run(["git", "-C", str(ROOT), *a], check=True, capture_output=True, encoding="utf8").stdout


def read(commit, path):
    return list(csv.DictReader(io.StringIO(git("show", f"{commit}:{path}").lstrip("\ufeff"))))


def inventory(out, prs):
    files, theorems, classes = [], [], []
    for pr, head, below, record, table in prs:
        c = head[:7]
        kind = dict(x.split("\t")[::-1] for x in git("-c", "core.quotepath=off", "diff", "--name-status", "--no-renames", below, head).splitlines())
        for line in git("-c", "core.quotepath=off", "diff", "--numstat", "--no-renames", below, head).splitlines():
            more, less, path = line.split("\t")
            files.append([f"#{pr}", c, below[:7], {"A": "new", "M": "changed", "D": "deleted"}[kind[path]], more, less, path])
        if record:
            path = f"handover/{record}/VERIFIED-DECLARATIONS.csv"
            old = {r["declaration"] for r in read(below, path)} if git("ls-tree", below, path) else set()
            for r in read(head, path):
                if r["declaration"] in old:         # recorded already by the pull request below
                    continue
                theorems.append([f"#{pr}", c, r.get("assignment") or record.upper(), r["declaration"], r["file"], r["axioms"]])
        if table:
            for r in read(head, f"handover/{record}/{table}"):
                if "local_class" in r:
                    r.setdefault("inherited_class_with_omitted", r["inherited_class"])
                    r.setdefault("inherits_with_omitted", r["inherits"])
                    classes.append([r[k] for k in APPROVED] + [f"#{pr}", c])
                    continue
                classes.append([r["number"], r["page"], r["class"], r["basis"], r["class_before"], r["emendations"], r["uncited"], r["inherits"],
                                r["lean_route"], r.get("lean_other_proof", r.get("lean_older_route")), r["reason"], f"#{pr}", c])
    tables = {
        "CHANGED-FILES.csv": (["pull_request", "commit", "against", "change", "added", "removed", "path"], files),
        "THEOREMS.csv": (["pull_request", "commit", "assignment", "declaration", "file", "axioms"], theorems),
        "HISTORICAL-CLASSES.csv": ([*APPROVED, "pull_request", "commit"] if out.name >= "cc-145-3" else ["number", "page", "class", "basis", "class_before", "emendations", "uncited", "inherits", "lean_route",
                                    "lean_other_proof", "reason", "pull_request", "commit"], classes)}
    bad = []
    for name, (head, rows) in tables.items():
        b = io.StringIO()
        w = csv.writer(b, lineterminator="\n")
        w.writerows([head, *rows])
        if "--check" not in sys.argv:
            (out / name).write_text(b.getvalue(), encoding="utf8")
        elif not (out / name).exists() or (out / name).read_text(encoding="utf8") != b.getvalue():
            bad.append(f"{out.name}/{name}")
        print(f"{out.name}/{name}: {len(rows)} rows")
    return bad


def heads_at(checkpoint):
    """#pull request -> its head as that checkpoint has it: the head of its own round, or of the last round before it.
    A later round may move a pull request. The evidence of the earlier one keeps the commit that it was written for."""
    out = {}
    for d, prs in ROUNDS.items():
        out |= {f"#{pr}": head for pr, head in STOOD_AT.get(d, ())} | {f"#{pr}": head for pr, head, *_ in prs}
        if d == checkpoint:
            return out
    raise KeyError(checkpoint)


def evidence(path):
    """The register of evidence is written by hand. Its commits, its files and the theorems that it names must exist."""
    bad, seen = [], {}
    heads = heads_at(path.parent.name)
    rows = list(csv.DictReader(io.StringIO(path.read_text(encoding="utf8"))))
    for r in rows:
        head = heads[r["pull_request"]]
        if not head.startswith(r["commit"]):
            bad.append(f"{r['id']}: {r['commit']} is not the commit of {r['pull_request']}")
        if not git("ls-tree", head, r["record"]):
            bad.append(f"{r['id']}: no {r['record']} at {head[:7]}")
        if head not in seen:
            seen[head] = set(re.findall(r"theorem ([^\s({:]+)", git("grep", "-hE", "theorem ", head, "--", "Research/*.lean")))
        bad += [f"{r['id']}: no theorem {n} at {head[:7]}" for n in r["lean"].split() if n not in seen[head]]
        if "Lean theorem" in r["kind"] and not r["lean"] and "each entry" not in r["kind"]:
            bad.append(f"{r['id']}: names no theorem")
    print(f"{path.parent.name}/{path.name}: {len(rows)} rows")
    return bad


def main():
    bad = [b for d, prs in ROUNDS.items() for b in inventory(ROOT / "handover" / d, prs)]
    for d in ("cc-170", "cc-170-2", "cc-190"):
        bad += evidence(ROOT / "handover" / d / "EVIDENCE.csv")
    if bad:
        sys.exit(f"differs from the commits: {'; '.join(bad)}")


if __name__ == "__main__":
    main()
