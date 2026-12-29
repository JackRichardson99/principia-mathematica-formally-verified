#!/usr/bin/env python3
"""Check the tables of handover/fidelity-standard against STANDARD.md, version 2.3, as far as that can be done by reading text.

It checks that every uncited quantifier step names a rule of T3-RULES.csv, a rule of PM and a Lean lemma of that rule which
occurs in the named Lean theorem; that the local classes keep the rules of the standard; and that the inherited classes are those
that follow from the printed citations. It does not judge whether a class is right."""
import csv, glob, os, re, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIR = os.path.join(ROOT, "handover", "fidelity-standard")
ORDER = ["EXACT", "EXACT-ANALOGUE", "RECONSTRUCTED", "PARTIAL", "ALTERNATIVE", "UNRESOLVED"]
VERSIONS = {"2.0", "2.1", "2.2", "2.3"}


def table(*path):
    with open(os.path.join(ROOT, "handover", *path), encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def bodies():
    """The text of each declaration of Research/M3, without comments."""
    out = {}
    for path in glob.glob(os.path.join(ROOT, "Research", "M3", "*.lean")):
        text = open(path, encoding="utf8").read()
        text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
        text = re.sub(r"--[^\n]*|#print axioms[^\n]*", " ", text)
        starts = [(m.start(), m[1]) for m in re.finditer(r"^(?:theorem|abbrev|def|structure) ([\w'.]+)", text, re.M)]
        for i, (at, name) in enumerate(starts):
            end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
            out[name] = out.get(name, "") + text[at + len(name) + 8:end]
    return out


def numbers(text):
    return ["∗%s·%s" % (a, k) for a, b in re.findall(r"∗(\d+)((?:·\d+)+)", text) for k in b.split("·")[1:]]


def main():
    bad = []
    rules = {r["rule"]: r for r in table("fidelity-standard", "T3-RULES.csv")}
    lemma_rule = {l.split(".")[-1]: k for k, r in rules.items() for l in r["lean_lemmas"].split()}
    routes = {r["number"]: r for r in table("fidelity-standard", "ROUTE-CLASSES.csv")}
    lines = {(r["number"], r["step"]) for r in table("fidelity-standard", "CONCORDANCE.csv")}
    code = bodies()
    steps = table("fidelity-standard", "TACIT-STEPS.csv")
    for s in steps:
        at = "%s, step %s" % (s["number"], s["step"])
        if s["number"] not in routes:
            bad.append(at + ": no such route")
        elif (s["number"], s["step"]) not in lines and (s["number"], "(1) to (3)") not in lines:
            bad.append(at + ": no such line in the concordance")
        named, used = s["rules"].split("; "), s["rules_in_lean"].split("; ")
        pm = s["pm_rule"].split("; ")
        bad += [at + ": unknown rule " + r for r in named + used if r not in rules]
        if len(pm) != len(named) or any(r in rules and p not in (rules[r]["pm_rule"], rules[r]["pm_rule_two_variables"]) for r, p in zip(named, pm)):
            bad.append(at + ": the rules of PM do not match the list")
        if any(not s[c].strip() for c in ("printed_before", "printed_after", "determined_by", "side_conditions", "existence", "further_premiss")) or s["conditions_1_to_5"] != "met":
            bad.append(at + ": a condition is not recorded")
        text = ""
        for t in s["lean_theorem"].split():
            if t not in code:
                bad.append(at + ": no Lean theorem " + t)
            text += code.get(t, "")
        found = set()
        for l in s["lean_lemma"].split():
            rule = {"exI": "T3-05", "inst": "T3-03"}.get(l) or lemma_rule.get(l)
            if rule is None:
                bad.append(at + ": %s is not a lemma of the list" % l)
            if not re.search(r"(?<![\w'])%s(?![\w'])" % re.escape(l), text):
                bad.append(at + ": %s does not occur in %s" % (l, s["lean_theorem"]))
            found.add(rule)
        if found != set(used):
            bad.append(at + ": the lemmas and the rules used in Lean differ")
    with_steps = {s["number"] for s in steps}
    forced = {r["number"] for r in table("fidelity-standard", "EXCHANGES.csv")}
    cited = {n: numbers(r["printed_citations"] + " " + r["discharged_by_definition"]) for n, r in routes.items()}
    for f in ("STAR-14-ROUTES", "STAR-20-INVENTORY", "STAR-21-INVENTORY"):
        for r in table("cc-120", f + ".csv"):
            cited.setdefault(r["number"], numbers(r["printed_citations"]))
    for r in table("fidelity-standard", "CONCORDANCE.csv"):
        route = routes.get(r["number"])
        if route and route["basis"] != "as in":
            printed = numbers(re.sub(r"\([^()]*∗[^()]*\)", " ", r["printed_citation"]))
            for m in printed:
                if m not in cited[r["number"]]:
                    bad.append(r["number"] + ": %s is cited on a printed line and not in ROUTE-CLASSES.csv" % m)
    for n, r in routes.items():
        c = r["local_class"]
        if c not in ORDER or r["standard"] not in VERSIONS:
            bad.append(n + ": class or version")
        if c in ("EXACT", "EXACT-ANALOGUE") and (r["emendations"] or r["uncited"]):
            bad.append(n + ": %s with an emendation or an uncited need" % c)
        if c == "PARTIAL" and not r["uncited"]:
            bad.append(n + ": PARTIAL, and no ground in the column uncited")
        if c == "EXACT" and r["exchanges"] or bool(r["exchanges"]) != (n in forced):
            bad.append(n + ": exchanges")
        if c != "PARTIAL" and ("T3" in r["tacit_steps"]) != (n in with_steps):
            bad.append(n + ": T3 without a row in TACIT-STEPS.csv, or a row without T3")
        seen, todo = set(), [n]
        while todo:
            for m in cited.get(todo.pop(), []):
                if m.split("·")[0] in ("∗14", "∗20", "∗21") and m not in seen:
                    seen.add(m)
                    todo.append(m)
        seen.discard(n)
        classes = [routes[m]["local_class"] for m in seen if m in routes]
        worst = max(classes, key=ORDER.index) if classes else "none"
        if r["inherited_class"] != worst:
            bad.append("%s: inherited class %s, and the citations give %s" % (n, r["inherited_class"], worst))
        open_ = {m for m in seen if m not in routes and not m.split("·")[1].startswith("0")}
        listed = r["inherits"].split("unaudited: ")
        if set(numbers(listed[1]) if len(listed) > 1 else []) != open_:
            bad.append(n + ": the unaudited numbers")
    for r in table("fidelity-standard", "ALTERNATIVE-READINGS.csv"):
        stands = r["status"] in ("accepted", "the class given stands on this")
        route = routes.get(r["number"], {})
        if stands and (r["local_class_on_this_reading"], r["inherited_class_on_this_reading"]) != (route.get("local_class"), route.get("inherited_class")):
            bad.append("%s: the class on the accepted reading is not that of ROUTE-CLASSES.csv" % r["number"])
        if not stands and "kept apart" not in r["status"]:
            bad.append("%s: a reading is neither accepted nor kept apart" % r["number"])
    for r in table("fidelity-standard", "DEFINITIONS-BY-EQUIVALENCE.csv"):
        bad += ["%s: %s is not in the table of routes" % (r["definition"], n) for n in numbers(r["used_in"]) if n not in routes]
        if not all(v.strip() for v in r.values()) or r["lean_theorem"] not in code:
            bad.append(r["definition"] + ": a field is empty, or the Lean theorem is not there")
    unnumbered = {r["number"]: r for r in table("fidelity-standard", "UNNUMBERED-ANALOGUES.csv")}
    for n, r in unnumbered.items():
        conditions = [r[c] for c in r if c.startswith("condition_")]
        if n not in routes or not all(v.strip() for v in r.values()) or r["lean_lemma"] not in code or r["lean_one_variable"] not in code:
            bad.append(n + ": an unnumbered analogue with an empty field, or without its route or Lean theorem")
        if len(conditions) != 6 or not r["condition_3_at_this_use"] or not all(c.startswith("met") for c in conditions) or not r["analogue_of"].startswith("∗10·"):
            bad.append(n + ": an unnumbered analogue that does not meet the five conditions of T5")
        if "p. 161" not in r["authority"] or "(use)" not in r["authority"]:
            bad.append(n + ": an unnumbered analogue without both passages")
    if {n for n, r in routes.items() if "T5" in r["tacit_steps"]} != set(unnumbered):
        bad.append("T5: the routes and UNNUMBERED-ANALOGUES.csv differ")
    for b in bad:
        print(b)
    print("%d routes, %d uncited quantifier steps in %d of them: %s" % (len(routes), len(steps), len(with_steps), "%d faults" % len(bad) if bad else "in order"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
