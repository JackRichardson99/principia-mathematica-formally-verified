"""The two figures for inherited PARTIAL, each with its scope (CC-171). Used by build_graph.py.

Jack and Codex, 28 December 2026: both figures are to be given, with explicitly defined scope.
Nothing is judged here. The classes are those of the audits; only what is followed differs.
"""
from collections import Counter

# "References to ∗22·33·34·35 and to ∗20·43 will in future often be omitted" (p. 221, after ∗22·52)
P221 = {"20.43", "22.33", "22.34", "22.35"}
# The same four carried over to relations, by the general analogies of p. 226 (∗23) and p. 241 (∗25)
P221_REL = {"21.43", "23.33", "23.34", "23.35"}

# Where PM announce that a reference will be left out, how far each notice reaches, and on whose authority (`omissions/NOTICES.csv`, ids as there).
# (id, pages that the record must name, section of the route or None for every later one but ∗23 and ∗25, the place after which it holds, what it lets go, applied)
# A notice holds from its place on and never before it. ∗23 and ∗25 have those of their models by pp. 226 and 241; no other section has that.
# N22 and N24 are registered with their range. Nobody has decided yet how they are applied, so for now they permit nothing.
NOTICES = [
    ("N18", ("221",), None, "22.52", P221.__contains__, True),
    ("N19", ("222",), "22", "22.621", lambda k: k.startswith("10.") or k in P221 - {"20.43"}, True),
    ("N18 by p. 226", ("221", "226"), "23", "23.52", P221_REL.__contains__, True),
    ("N19 by p. 226", ("222", "226"), "23", "23.621", lambda k: k.startswith(("10.", "11.")) or k in P221_REL - {"21.43"}, True),
    ("N18 by p. 241", ("221", "241"), "25", "25", P221_REL.__contains__, True),
    ("N22", ("257",), None, "32.133", {"20.57"}.__contains__, False),
    ("N24", ("272",), None, "34.29999", {"11.11", "11.3", "21.43", "10.11", "20.43"}.__contains__, False)]


def place(n):
    """∗22·551 stands between ∗22·55 and ∗22·56."""
    a, _, b = n.partition(".")
    return int(a), b


def permits(source, target, record=None, applied=True):
    """The notices under which `source` may leave out `target`. `record`: the text of the authority, which must name the pages."""
    sec = source.split(".")[0]
    return [i for i, pages, only, after, what, now in NOTICES
            if (sec == only if only else sec not in ("23", "25")) and place(source) > place(after) and what(target)
            and (now or not applied) and (record is None or all(p in record for p in pages))]


def inherits(judged, follow, more=None):
    """The EXACT routes with a PARTIAL route anywhere behind them. `more`: number -> further numbers to follow."""
    more, out = more or {}, set()
    for n in judged:
        if judged[n]["local"] != "EXACT":
            continue
        seen, todo = {n}, [n]
        while todo:
            m = todo.pop()
            new = (set(follow.get(m, ())) | set(more.get(m, ()))) - seen
            seen |= new
            todo += new
        if any(m in judged and judged[m]["local"] == "PARTIAL" for m in seen - {n}):
            out.add(n)
    return out


def apart_table(rows, inherits, row):
    """The section of the page on the readings that the graph keeps apart. `inherits`: see `apart` in build_graph.py."""
    names = ("printed", "with_omitted", "substituted", "substituted_with_omitted", "combined")
    what = {"printed": "what PM cite. A route of ∗23 or ∗25, where PM cite nothing, goes to its model in ∗22 or ∗24 and to nothing else",
            "with_omitted": "the same, and what PM announce they leave out. A route of ∗23 or ∗25 still goes to its model only, so the omissions are those of the model",
            "substituted": "what PM cite. A route of ∗23 or ∗25 goes to the counterpart of each citation of its model",
            "substituted_with_omitted": "the same, and what PM announce they leave out, which for ∗23 and ∗25 is carried over with the citations",
            "combined": "`with_omitted`, and for ∗23 and ∗25 also the omissions carried over to them. So a route there follows its model and its own relation proof at once"}
    field = {"printed": "`inherited_class`", "with_omitted": "`inherited_class_with_omitted`", "substituted": "`inherited_class_substituted`",
             "substituted_with_omitted": "`inherited_class_substituted_with_omitted`", "combined": "none: it is for impact analysis only"}
    out = ["## Five readings, kept apart by name", "",
           "The two figures above are about EXACT routes, and none of those is in ∗23 or ∗25 or goes back to them. For the routes of ∗23 and ∗25, and for later ones that cite them, \"what stands behind it\" can be read in more than one way.",
           "`inheritance-readings.csv` has for each route and each reading the inherited class, the routes that decide it and the PARTIAL routes behind it. All are made from the tables of the audits (`followed` in `build_graph.py`).", "",
           row(["Reading", "What is followed", "Field of the audits"]), "|---|---|---|"]
    out += [row([f"`{k}`", what[k], field[k]]) for k in names]
    out += ["", "The first four are the audits' own, where they have the field. `build_graph.py` works each of them out again, class and deciding sources, and stops at any difference. The fifth is not the inherited class of any route and must not be quoted as one:",
            "`impact-*.csv` and `sensitivity-*.csv` use it, under the name `combined`.", "",
            "Routes that inherit PARTIAL, of any local class:", "",
            row(["", "Routes", *(f"`{k}`" for k in names), "`combined` has further PARTIAL sources than `with_omitted`"]), "|---" * 8 + "|"]
    more = lambda n: inherits[n]["with_omitted"][2] != inherits[n]["combined"][2]
    secs = sorted({n.split(".")[0] for n in rows}, key=int)
    for s in [*secs, None]:
        ns = [n for n in rows if s is None or n.split(".")[0] == s]
        out.append(row([f"∗{s}" if s else "**all**", len(ns), *(sum(inherits[n][k][0] == "PARTIAL" for n in ns) for k in names), sum(map(more, ns)) or ""]))
    if any(inherits[n]["with_omitted"][0] != inherits[n]["combined"][0] for n in rows):
        raise SystemExit("`combined` and `with_omitted` give a different class: say so on the page")
    out += ["", "`with_omitted` and `combined` give the same class at every route, but not the same sources. Until 29 December 2026 the graph gave out the second under the name of the first; Codex found it.", ""]
    return out


def page(judged, follow, omitted, read, order, star, rows, apart):
    """`read`: number -> what our tables say a proof uses without citing it, where PM announce no omission."""
    exact = {n for n in judged if judged[n]["local"] == "EXACT"}
    row = lambda xs: "| " + " | ".join(str(x) for x in xs) + " |"
    a = inherits(judged, follow)
    b = inherits(judged, follow, omitted)
    named = inherits(judged, follow, {n: ks & (P221 | P221_REL) for n, ks in omitted.items()})
    wide = inherits(judged, follow, {n: set(omitted.get(n, ())) | set(read.get(n, ())) for n in {*omitted, *read}})
    if not a <= b <= wide:
        raise SystemExit("a route is freed by following more references")
    say = lambda s: f"{len(s)} of {len(exact)}"
    out = ["# Inherited PARTIAL: the two figures and their scope", "",
           "Generated by `build_graph.py` (`inherited.py`); do not edit. Provisional. **Nothing here has been independently verified.**", "",
           "Give both figures, each with its scope. (Decision of Jack and Codex, 28 December 2026, CC-171.)", "",
           row(["", "Printed citations", "Expanded graph"]), "|---|---|---|",
           row(["**EXACT routes that inherit PARTIAL**", f"**{say(a)}**", f"**{say(b)}**"]),
           row(["What is followed", "the numbers that PM cite in the first demonstration or the definition, all the way back; also \"proof as in\", and for ∗23 the proposition of ∗22 with the same number (p. 226), for ∗25 that of ∗24 (p. 241)",
                "the same, and the references that PM announce they will leave out, where an audit found one left out"]),
           row(["What it says", "a chain of references that PM print leads from the route to one that is PARTIAL", "a chain of references that PM print, or that they announce they will omit, does so"]),
           row(["Column of `fidelity.csv`", "`inherited_class`", "`inherited_class_with_omitted`"]), "",
           "**To quote:** " + f"\"Of the {len(exact)} routes with local class EXACT, {len(a)} inherit PARTIAL through the printed citations, and {len(b)} through the expanded graph, which adds the references PM say they omit.\"", "",
           "## What both have in common", "",
           "- They count routes whose *local* class is EXACT. Inheriting PARTIAL does not change that class.",
           "- They are about fidelity to the printed text, and not about derivability. Every proposition counted has a Lean proof, under the premisses that its statement gives.",
           "- The expanded graph is **not** the graph of what the Lean proofs use. That is the layer `lean`, and neither figure follows it.",
           f"- ∗1 to ∗13 have no classes and count for nothing. So the other {len(exact - a)} and {len(exact - b)} routes are not cleared: only nothing PARTIAL from ∗14 on is known behind them.",
           "- UNRESOLVED does not count as PARTIAL. No classed route goes back to an UNRESOLVED one.", "",
           "## By section", "",
           row(["", "EXACT", "Printed citations", "Expanded graph", "Difference"]), "|---|---|---|---|---|"]
    count = lambda s: Counter(n.split(".")[0] for n in s)
    ce, ca, cb = count(exact), count(a), count(b)
    secs = sorted({n.split(".")[0] for n in judged}, key=int)
    out += [row(["∗" + s, ce[s], ca[s], cb[s], cb[s] - ca[s] or ""]) for s in secs]
    out += [row(["**all**", len(exact), len(a), len(b), len(b - a)]), "",
            row(["Compared on", "EXACT", "Printed citations", "Expanded graph"]), "|---|---|---|---|"]
    out += [row([w, *(sum(judged[n]["basis"] == k for n in s) for s in (exact, a, b))]) for w, k in (("printed lines", "lines"), ("references alone", "references"))]
    old = {n for n in exact if order(n)[0] <= 25}
    if old != exact:
        out += ["", f"The figures quoted before ∗30 was taken in are those through ∗25: {len(a & old)} and {len(b & old)} of {len(old)}. Say which range is meant."]
    if any(apart[n]["with_omitted"] != apart[n]["combined"] for n in exact):
        raise SystemExit("for an EXACT route the readings `with_omitted` and `combined` differ")
    out += ["", f"## The {len(b - a)} routes that make the difference", "", " ".join(star(n) for n in sorted(b - a, key=order)), "",
            "The references that PM announce they will omit are of two kinds: the four that p. 221 names (∗22·33 ·34 ·35 and ∗20·43; for ∗23 and ∗25 their counterparts), and propositions of ∗10 under the notices of ∗22.",
            f"The four alone give {say(named)}." + (" The rest change nothing, since ∗10 has no classes." if named == b else ""), "",
            "## What neither figure counts", "",
            "Steps that PM neither cite nor announce as omitted: the tacit steps of the approved standard (T3), and references that an audit found missing. They are in the layer `reading`.",
            f"If they were followed as well, " + (f"the figure would be the same as for the expanded graph." if wide == b else f"{say(wide)} would inherit PARTIAL. This is a check on the scope and not a third figure to quote."), ""]
    out += apart_table(rows, apart, row)
    return "\n".join(out)
