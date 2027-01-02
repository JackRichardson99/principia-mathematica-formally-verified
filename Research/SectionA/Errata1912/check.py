#!/usr/bin/env python3
"""Run the pinned Section A comparisons in a new temporary directory."""
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_refs import load, references

PINS = {
    "Original": "fcd7e4ee2174e80e49f100cb4547348c05144bea",
    "Integrated": "69a599fb63e106de142b079a6bdfcdb12646347a",
}
if not __debug__:
    sys.exit("Run Python without -O so the checks are active.")
lean = sys.argv[1] if len(sys.argv) == 2 else "lean"
version = subprocess.check_output([lean, "--version"], text=True)
print(version.strip())
if "version 4.35.0," not in version:
    sys.exit("These diagnostics and source snapshots are pinned to Lean 4.35.0.")
out = Path(tempfile.mkdtemp(prefix="section-a-"))
print("Scratch files, logs and comparison.csv:", out)
for name, blob in PINS.items():
    obj = subprocess.run(["git", "cat-file", "blob", blob], cwd=ROOT, capture_output=True)
    if obj.returncode:
        sys.exit(f"Missing {name} blob {blob}. Use a full clone with main history.")
    (out / (name + ".lean")).write_bytes(obj.stdout)


def run(name, source=None, reject_at=None):
    path = out / (name + ".lean")
    if source is not None:
        path.write_text(source, encoding="utf-8")
    result = subprocess.run([lean, str(path)], cwd=ROOT, capture_output=True, text=True)
    log = result.stdout + result.stderr
    path.with_suffix(".log").write_text(log, encoding="utf-8")
    if reject_at:
        assert result.returncode != 0 and log.count("error:") == 1, path
        error = log.split("error:")[1][:500]
        assert "Application type mismatch" in error, error
        assert "PM_2_52 p q" in error and reject_at in error, error
        print(name, "EXPECTED REJECTION at", reject_at)
    else:
        assert result.returncode == 0 and "sorryAx" not in log, path
        print(name, "PASS")
    return set(re.findall(r"'([^']+)' does not depend on any axioms", log))


def clean(body):
    return " ".join(re.sub(r"--[^\n]*", "", body).split())


def theorem(source, name):
    return re.search(r"theorem Principia\.PM_" + name + r" .*?\n\n", source, re.S)[0]


def old_citation(prefix):
    start = prefix.index("theorem Principia.PM_5_12 ")
    proof = prefix[start:]
    assert proof.count("(PM_2_51 p q)") == 1
    return prefix[:start] + proof.replace("(PM_2_51 p q)", "(PM_2_52 p q)")


a, b = [load(out / (k + ".lean")) for k in PINS]
names = [k for k in a[0] if re.fullmatch(r"PM_[2345]_[0-9]+", k)]
assert len(names) == 189
targets = {"Principia." + k for k in names}
for k in PINS:
    assert targets <= run(k), k

changed = refs_changed = 0
with (out / "comparison.csv").open("w", encoding="utf-8", newline="") as g:
    w = csv.writer(g)
    w.writerow(["declaration", "body_changed", "numbered_set_changed", "earlier", "integrated"])
    for k in names:
        x, y = references(k, *a), references(k, *b)
        diff = clean(a[0][k]) != clean(b[0][k])
        changed += diff
        refs_changed += x != y
        assert diff or x == y, k
        w.writerow([k, diff, x != y, " ".join(sorted(x)), " ".join(sorted(y))])
print("Numbered entries, changed bodies, changed reference sets:", len(names), changed, refs_changed)
assert (changed, refs_changed) == (67, 30)
assert len(references("PM_5_74", *a)) == 7
assert references("PM_5_74", *a) == references("PM_5_74", *b)
for n, expected in [("∗3·24", []), ("∗2·52", ["PM_2_521"]), ("∗2·521", ["PM_5_13"])]:
    users = [k for k in names if n in references(k, *b)]
    print("Direct users of", n, users)
    assert users == expected

old = (out / "Original.lean").read_text(encoding="utf-8")
s = (out / "Integrated.lean").read_text(encoding="utf-8")
assert theorem(old, "3_24") != theorem(s, "3_24")
assert targets <= run("Only324", old.replace(theorem(old, "3_24"), theorem(s, "3_24")))

# Change the local declaration and preserve the following applications.
short = """theorem Principia.PM_2_52 (p q : Formula) :
    Derives (imp (neg (imp p q)) (imp p (neg q))) :=
  PM_2_51 p q
#print axioms Principia.PM_2_52

"""
t = s[:s.index("theorem Principia.PM_2_52 ")] + short + s[s.index("-- Semantic audit of the isolated link"):]
pre = t[:t.index("/-- ∗2·521. The two negative")]
assert "Principia.PM_2_52" in run("ShortAlone", pre)
run("UnchangedContinuation", t, reject_at="PM_2_05")

# Isolate the later application so the earlier failure cannot mask its result.
fixed = s[:s.index("/-- Vol. I, ∗5·13,")].rstrip()
early = old_citation(fixed)
short_512 = pre + theorem(s, "2_54") + early[early.index("theorem Principia.PM_5_12 "):] + "\n"
run("ShortAt512", short_512)
run("LongAt512", early + "\n", reject_at="PM_2_54")

controls = s + "\n" + (HERE / "Controls.inc").read_text(encoding="utf-8")
checked = run("Controls", controls)
assert len([k for k in checked if k.startswith("SectionAReview.")]) == 6
c = load(out / "Controls.lean")
inside = references("reverse44Inside", *c)
assert inside == references("reverse44Outside", *c) and len(inside) == 8
print("Same eight references in the two constructed controls:", sorted(inside))
print("PASS. Both expected failures were rejected at the specified applications.")

# Separate the displayed citations from the reconstruction of tacit steps.
editorial = controls + "\n" + (HERE / "EditorialChecks.inc").read_text(encoding="utf-8")
reports = run("Editorial", editorial)
expected = {"conditional314", "conclusion324", "witnesses44", "transcribed511",
            "corrected511", "outputs511", "reverse44AllInside"}
assert {k.split(".")[-1] for k in reports if k.startswith("EditorialAudit.")} == expected
print("Seven editorial checks without extra Lean axioms:", sorted(expected))

data = load(out / "Editorial.lean")
printed = references("reverse44Printed", *data)
alternative = references("reverse44AllInside", *data)
displayed = {"∗3·26", "∗3·27", "∗3·44", "∗3·48", "∗3·43"}  # Comp = ∗3·43
assert printed == displayed | {"∗3·03"}  # pair the premises
assert alternative == printed | {"∗1·3", "∗2·05", "∗2·2"}
assert "∗3·48" not in inside and alternative == inside | {"∗3·48"}
assert alternative < references("PM_4_4", *data)
assert references("transcribed511", *data) == {"∗2·51", "∗2·54"}
assert references("corrected511", *data) == {"∗2·5", "∗2·54"}
for name in ("reverse44Printed", "reverse44AllInside", "PM_4_4"):
    print(name, sorted(references(name, *data)))
print("PASS. Citation coverage and equal-set controls checked separately.")
