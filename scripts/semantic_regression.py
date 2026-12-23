#!/usr/bin/env python3
"""CL-088 semantic regression check (experimental, AI-drafted, pending review).

CL-131: the guard file is whichever of GUARD_FILES exists, so the same script
runs on the quantified chain (QuantifiedRegressionGuards.lean) and on the
experimental chain (RegressionGuards.lean).

Fails if a declaration in Research/M2 would bring back the soundness defect of
#143 unnoticed. Specifically:
  1. every declaration whose signature takes a known impossible hypothesis
     (StepsHold, XStepsHold) is registered, and registered as vacuous or as a
     control, and every vacuous one is classified vacuous in the audit CSV;
  2. every soundness-style declaration (name sound, soundS, xsound, ...) is
     registered;
  3. every "certified" entry names an evidence theorem that exists;
  4. every registered declaration still exists.
Run with --self-test to check that an injected violation is caught.
Limits: this reads Lean source text, not elaborated terms. It recognises only
the impossible hypotheses listed below and only soundness theorems whose names
follow the pattern; it does not decide satisfiability of new hypotheses.
"""
import csv, os, re, sys, tempfile, shutil

IMPOSSIBLE = ["StepsHold", "XStepsHold"]
GUARD_FILES = ["RegressionGuards.lean", "QuantifiedRegressionGuards.lean"]
SOUND_NAME = re.compile(r"^t?[gx]?sound(S|_given_steps)?$")  # CL-120: t-prefixed typed soundness included
DECL = re.compile(r"^(?:private )?(?:theorem|lemma) (\S+)", re.M)

def decls(root):
    out = {}
    for f in sorted(os.listdir(root)):
        if not f.endswith(".lean"):
            continue
        src = open(os.path.join(root, f)).read()
        ns = []
        lines = src.split("\n")
        for i, line in enumerate(lines):
            m = re.match(r"^(?:-/)?namespace (\S+)", line)
            if m: ns.append(m.group(1)); continue
            m = re.match(r"^end (\S+)", line)
            if m and ns and ns[-1] == m.group(1): ns.pop(); continue
            m = re.match(r"^(?:private )?(?:theorem|lemma) (\S+)", line)
            if m:
                sig = []
                for l in lines[i:i + 12]:
                    sig.append(l)
                    if ":=" in l: break
                sig = "\n".join(sig).split(":=")[0]
                name = ".".join(ns + [m.group(1)])
                out[name] = (f, sig)
    return out

def check(root, registry, audit):
    errs = []
    reg = {r["declaration"]: r for r in csv.DictReader(open(registry))}
    vac = set()
    for r in csv.DictReader(open(audit)):
        if r["classification"].startswith("vacuous"):
            for part in r["declaration_or_document"].split(" / "):
                vac.add(part.strip())
    ds = decls(root)
    short = {}
    for n in ds: short.setdefault(n.split(".")[-1], []).append(n)
    for n, (f, sig) in ds.items():
        # a hypothesis is a binder (h : StepsHold ...) or an antecedent StepsHold ... →
        hyps = [h for h in IMPOSSIBLE if re.search(r"\(\s*\w+\s*:\s*" + h + r"\b", sig)
                or re.search(r"(?<![¬\w])" + h + r"\b[^→↔:=]*→", sig)]
        if hyps:
            r = reg.get(n)
            if r is None and n not in vac:
                errs.append(f"{f}: {n} takes {hyps} (known impossible) and is not registered")
            elif r is not None and r["status"] not in ("vacuous", "control"):
                errs.append(f"{f}: {n} takes {hyps} but is registered as {r['status']}")
            elif r is not None and r["status"] == "vacuous" and n not in vac:
                errs.append(f"{f}: {n} is registered vacuous but the audit does not classify it vacuous")
        if SOUND_NAME.match(n.split(".")[-1]) and n not in reg:
            errs.append(f"{f}: soundness theorem {n} has no non-vacuity registry entry")
    for n, r in reg.items():
        if n not in ds:
            errs.append(f"registry: {n} no longer exists")
        if r["status"] == "certified" and r["evidence"] not in ds:
            errs.append(f"registry: evidence {r['evidence']} for {n} does not exist")
    return errs

def main():
    root = "Research/M2"
    reg = os.path.join(root, "NONVACUITY-REGISTRY.csv")
    aud = os.path.join(root, "SOUNDNESS-DEPENDENCY-AUDIT.csv")
    if "--self-test" in sys.argv:
        tmp = tempfile.mkdtemp()
        try:
            for f in os.listdir(root):
                if f.endswith(".lean"): shutil.copy(os.path.join(root, f), tmp)
            base = check(tmp, reg, aud)
            assert base == [], base
            open(os.path.join(tmp, "Injected.lean"), "w").write(
                "namespace Inj\ntheorem new_result (hs : StepsHold G Nat) : False := sorry\n"
                "theorem sound {G : Ctx} (d : D G) : True := trivial\nend Inj\n")
            caught = check(tmp, reg, aud)
            assert any("Inj.new_result" in e for e in caught), caught
            assert any("Inj.sound" in e for e in caught), caught
            os.remove(os.path.join(tmp, "Injected.lean"))
            for g in GUARD_FILES:
                if os.path.exists(os.path.join(tmp, g)):
                    os.remove(os.path.join(tmp, g))
            caught = check(tmp, reg, aud)
            assert any("guard_" in e for e in caught), caught
            print("self-test passed: injected impossible hypothesis, unregistered soundness theorem and missing certificate all caught")
        finally:
            shutil.rmtree(tmp)
    errs = check(root, reg, aud)
    for e in errs: print("FAIL:", e)
    if errs: sys.exit(1)
    print(f"semantic regression check passed ({len(decls(root))} declarations scanned)")

if __name__ == "__main__":
    main()
