#!/usr/bin/env python3
"""Check the tables of handover/omissions: the two registers for order, for agreement with ROUTE-CLASSES.csv, and with the figures in
REPORT.md; the list of notices for order and with the figures in CONVENTIONS.md.

A row marked "cited" must have its rule among the printed citations, and a row marked "uncited" must not. A route that has a class and an
uncited row must be PARTIAL, and that class must name the same rule. Whether the print was read rightly is not checked: that needs the book."""
import collections, csv, os, re, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PARTS = [(180, "∗13"), (195, "∗14"), (216, "∗20, ∗21"), (344, "∗22 to ∗43"), (403, "∗50 to ∗56"), (666, "∗60 to ∗97")]


def table(*path):
    with open(os.path.join(ROOT, "handover", *path), encoding="utf8", newline="") as f:
        return list(csv.DictReader(f))


def numbers(text):
    return set(re.findall(r"∗\d+·\d+", text))


def part(row):
    return next(name for last, name in PARTS if int(row["page"]) <= last)


def figures(rows, key):
    """Lines of a Markdown table: what is counted, cited, uncited."""
    out = []
    for name, keep in key:
        c = collections.Counter(r["status"] for r in rows if keep(r))
        out.append("| %s | %d | %d |" % (name, c["cited"], c["uncited"]))
    return out


def main():
    bad = []
    routes = {r["number"]: r for r in table("fidelity-standard", "ROUTE-CLASSES.csv")}
    symmetry, steps = table("omissions", "IDENTITY-SYMMETRY.csv"), table("omissions", "QUANTIFIER-STEPS.csv")
    for rows, letter, rule in ((symmetry, "S", "rule_of_symmetry"), (steps, "Q", "rule")):
        if [r["id"] for r in rows] != ["%s%03d" % (letter, i + 1) for i in range(len(rows))]:
            bad.append(letter + ": the rows are not numbered in order")
        if [int(r["page"]) for r in rows] != sorted(int(r["page"]) for r in rows):
            bad.append(letter + ": the pages are not in order")
        for r in rows:
            at = "%s, %s" % (r["id"], r["number"])
            if r["status"] not in ("cited", "uncited") or not all(r[c].strip() for c in (rule, "citation_printed", "printed_before", "printed_after", "page_image_read")):
                bad.append(at + ": a field is wrong or empty")
            if (r["status"] == "cited") != (r[rule] in numbers(r["citation_printed"])):
                bad.append(at + ": the status does not agree with the printed citations")
            route = routes.get(r["number"])
            if r["local_class"] != (route["local_class"] if route else "not in the table"):
                bad.append(at + ": the class is not that of ROUTE-CLASSES.csv")
            if route and r["status"] == "uncited" and (route["local_class"] != "PARTIAL" or r[rule] not in numbers(route["uncited"])):
                bad.append(at + ": the route's class does not name this omission")
    kinds = list(dict.fromkeys(["a factor passes an inner (∃)", "the order of (∃)", "a factor and the order", "two independent factors", "a factor passes an inner (x)"]))
    if {r["transformation"] for r in steps} != set(kinds):
        bad.append("Q: unknown transformation")
    by_part = [(name, lambda r, n=name: part(r) == n) for _, name in PARTS]
    want = figures(symmetry, by_part + [("all", lambda r: True)])
    want += figures(steps, [(k, lambda r, k=k: r["transformation"] == k) for k in kinds] + [("all steps", lambda r: True)])
    want += figures(steps, [("(∃), " + n, lambda r, n=n: part(r) == n and r["transformation"] in kinds[:3]) for _, n in PARTS])
    with open(os.path.join(ROOT, "handover", "omissions", "REPORT.md"), encoding="utf8") as f:
        report = f.read()
    bad += ["REPORT.md does not have the line " + line for line in want if line not in report]
    notices = table("omissions", "NOTICES.csv")
    if [r["id"] for r in notices] != ["N%02d" % (i + 1) for i in range(len(notices))] or [int(r["page"]) for r in notices] != sorted(int(r["page"]) for r in notices):
        bad.append("N: the rows are not in order")
    bad += [r["id"] + ": a field is wrong or empty" for r in notices if not all(v.strip() for v in r.values()) or r["page_image_read"] not in ("yes", "no")]
    with open(os.path.join(ROOT, "handover", "omissions", "CONVENTIONS.md"), encoding="utf8") as f:
        conventions = f.read()
    for kind in dict.fromkeys(r["kind"] for r in notices):
        pages = [int(r["page"]) for r in notices if r["kind"] == kind]
        line = "| %s | %d | %d | %d |" % (kind, sum(p < 200 for p in pages), sum(200 <= p < 300 for p in pages), sum(p >= 300 for p in pages))
        if line not in conventions:
            bad.append("CONVENTIONS.md does not have the line " + line)
    for line in bad:
        print(line)
    if bad:
        return 1
    print("%d rows on identity, %d on quantifiers and %d notices, in order" % (len(symmetry), len(steps), len(notices)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
