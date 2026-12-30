"""Which PARTIAL routes matter most to the others (CC-143, priorities of 26 December 2026).

Called by build_graph.py. Nothing is judged here: the classes are those of the audits, and the
printed citations are followed as in `fidelity.csv`. To "repair" a route means here only to suppose
that its local class were no longer PARTIAL. It does not say that this can be done.

A route goes back to PARTIAL as long as one PARTIAL route is left behind it. So it is freed by a set of
repairs exactly if that set contains every PARTIAL route behind it. All counts rest on that. This is not
the inherited class, which is the weakest one behind the route and may be UNRESOLVED (`inherited.py`).
"""
import re
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations


def behind(g, n):
    """Every number that n goes back to. n itself is left out, even if it lies on a circle."""
    seen, todo = set(), [n]
    while todo:
        for m in g.get(todo.pop(), ()):
            if m not in seen:
                seen.add(m)
                todo.append(m)
    return seen - {n}


def needs(g, local):
    """route -> the PARTIAL routes behind it, for the routes that have any."""
    out = {n: frozenset(m for m in behind(g, n) if local.get(m) == "PARTIAL") for n in local}
    return {n: s for n, s in out.items() if s}


def freed(need, repaired):
    return {n for n, s in need.items() if s <= repaired}


def shares(need, count):
    """Each route in `count` is one point, shared equally by the PARTIAL routes that must all be repaired
    to free it. That is the Shapley value, so the shares add up to the number of routes."""
    out = defaultdict(Fraction)
    for n in count:
        for m in need.get(n, ()):
            out[m] += Fraction(1, len(need[n]))
    return out


def best_sets(need, count, most):
    """For k = 1 … most: the largest number of routes that k repairs can free, and every set that does it.
    What a set frees is decided by its core, the union of the needs that lie in it. So the cores are tried, and not every set: that gives the same answer
    (a test compares the two), and here it is much faster. It can still be slow in the worst case: there may be as many cores as there are sets, as when each route needs
    one repair, and all the sets that do equally well are returned (Codex, review of ∗34, 6.3)."""
    groups = Counter(need[n] for n in count if n in need)
    names = sorted({m for s in groups for m in s})
    most = min(most, len(names))
    cores = {frozenset()}
    for s in groups:
        if len(s) <= most:
            cores |= {c | s for c in cores if len(c | s) <= most}
    worth = {c: sum(v for s, v in groups.items() if s <= c) for c in cores}
    out = []
    for k in range(1, most + 1):
        top = max(v for c, v in worth.items() if len(c) <= k)
        sets = [tuple(sorted([*c, *more])) for c, v in worth.items() if v == top and len(c) <= k
                for more in combinations([m for m in names if m not in c], k - len(c))]
        out.append((k, top, sorted(sets)))
    return out


def standing(route, need, unaudited, unsettled=()):
    """What may be said of a route's dependencies. An unaudited number never counts as cleared, and an UNRESOLVED one neither."""
    if unsettled:
        return "PARTIAL and UNRESOLVED behind it" if route in need else "UNRESOLVED behind it, and nothing PARTIAL"
    if route in need:
        return "PARTIAL and unaudited behind it" if unaudited else "PARTIAL behind it"
    return "nothing PARTIAL known, unaudited behind it" if unaudited else "nothing PARTIAL and nothing unaudited from ∗14 on"


def grounds(numbers, rest, text):
    """What is wanting in a PARTIAL route, one item for each omission: the numbers that its audit says are used and not cited, and `rest`, what has no number.
    A citation that is not used, or another ground in words, is "other": no allowance for a reference mends it. For a change of scope the item is the change,
    and not the reference by which it is made. Only that is read from the words of the audit."""
    by = {k for part in text.split(";") if "scope" in part for k in re.findall(r"∗\d+·\d+", part.split("by ")[-1])}
    out = set(numbers) - by | ({"a change of scope"} if "scope" in text else set()) | ({rest} if rest else set())
    return frozenset(out or {"other"})


def scopes(uncited, partial, names):
    """The sentence on changes of scope: which routes have one, and by which reference, as their audits say."""
    by = defaultdict(set)
    for n in partial:
        for part in uncited.get(n, ("", "", ""))[2].split(";"):
            if "scope" in part:
                by[" and ".join(re.findall(r"∗\d+·\d+", part.split("by ")[-1])) or "no reference"].add(n)
    return ('"A change of scope" is a step from one formula to another, where a class or a description has another scope, or is eliminated twice and not once. PM do not mention it at the place. '
            "It is kept apart from the reference that proves it: to allow that reference uncited would not allow the change. By " + "; by ".join(f"{k} at {names(v)}" for k, v in sorted(by.items())) + ".")


def unresolved(g, local):
    """(the routes whose class is UNRESOLVED, route -> those of them that it goes back to). They are neither PARTIAL nor cleared."""
    out = {n for n, c in local.items() if c == "UNRESOLVED"}
    return out, {n: frozenset(s) for n in local if (s := behind(g, n) & out)}


FIRST = 14          # sections before this one have no classes at all


def assessment(judged, g, more, kinds, pages, why, uncited, older, order, star):
    """-> the three tables and the text of IMPACT.md. `g`: number -> what it cites. `more`: number ->
    references that PM say they leave out."""
    local = {n: c["local"] for n, c in judged.items()}
    wide = {n: set(g.get(n, ())) | set(more.get(n, ())) for n in {*g, *more}}
    need, need2 = needs(g, local), needs(wide, local)
    exact = [n for n in local if local[n] == "EXACT"]
    lines, refs = ([n for n in exact if (judged[n]["basis"] == "references") == b] for b in (False, True))
    names = lambda ms: " ".join(star(m) for m in sorted(ms, key=order))
    row = lambda xs: "| " + " | ".join(str(x) for x in xs) + " |"
    unclassed = lambda graph, n: {m for m in behind(graph, n) if m not in local and kinds.get(m) == "proposition" and order(m)[0] >= FIRST}
    blind, blind2 = ({n: unclassed(h, n) for n in local} for h in (g, wide))
    partial = [n for n in local if local[n] == "PARTIAL"]
    (unsettled, open_), (_, open2) = unresolved(g, local), unresolved(wide, local)
    share, share2 = shares(need, exact), shares(need2, exact)
    holds = lambda nd, m, ns: sum(m in nd.get(n, ()) for n in ns)
    alone = lambda nd, m, ns: sum(nd.get(n) == {m} for n in ns)
    rank = sorted(partial, key=lambda m: (-share[m], -share2[m], -holds(need, m, local), -holds(need2, m, local), order(m)))
    num = lambda f: f"{float(f):.2f}"
    ranked = [[i, star(m), pages.get(m, ""), judged[m]["basis"], why.get(m, ""), names(need.get(m, ())),
               sum(m in g.get(n, ()) for n in local), holds(need, m, exact), holds(need, m, lines), holds(need, m, refs), holds(need, m, local), alone(need, m, exact), alone(need, m, local), num(share[m]),
               holds(need2, m, exact), alone(need2, m, exact), num(share2[m])] for i, m in enumerate(rank, 1)]
    routes = [[star(n), local[n], judged[n]["basis"], names(need.get(n, ())), names(blind[n]), standing(n, need, blind[n], open_.get(n)),
               names(need2.get(n, ())), names(blind2[n]), standing(n, need2, blind2[n], open2.get(n))] for n in sorted(local, key=order)]
    every = {m for n in local for m in blind2[n]} | {m for m in older if m not in local and kinds.get(m) == "proposition"}
    unaudited = sorted(([star(m), older.get(m, ""), sum(m in blind[n] for n in exact), sum(m in blind[n] for n in local), sum(m in blind[n] and n not in need for n in exact),
                         sum(m in blind2[n] for n in exact), names(x for x in behind(g, m) if local.get(x) == "PARTIAL")] for m in every), key=lambda r: (-r[2], -r[5], order(r[0][1:].replace("·", "."))))
    out = ["# What stands on the PARTIAL routes", "",
           "Generated by `build_graph.py` (`impact.py`); do not edit. Provisional. **Nothing here has been independently verified;** `README.md` says what Codex has reviewed.", "",
           "This page counts the EXACT routes that go back to a PARTIAL one, whatever else stands behind them. The inherited class is another thing: it is the weakest class behind the route, and UNRESOLVED is weaker than PARTIAL (`INHERITED-FIGURES.md` has both counts). \"Repair\" only supposes that a route were no longer PARTIAL. It does not say that this is possible:",
           "most of them are PARTIAL for an omission in the print, and what can be done about it is for the audits to say. A route is freed only when *every* PARTIAL route behind it is repaired. What it then inherits may still be",
           "RECONSTRUCTED or UNRESOLVED, and an unaudited number behind it stays unaudited.", "",
           "Two readings are kept apart. *Printed*: the citations that PM print. *Combined*: also the references that PM say they leave out, from ∗22·52 on. For a route of ∗23 or ∗25 that follows the printed model and the relation proof at once, and so names more sources than the audits do; it is not the inherited class of the route. `INHERITED-FIGURES.md` defines the readings. For EXACT routes, which are all that the tables below count unless they say otherwise, it is the same as `with_omitted`.", "",
           f"## The {len(partial)} PARTIAL routes, ranked", "",
           "\"Behind\" counts the routes that go back to it; these counts overlap. \"Freed alone\": by this one repair. \"Share\": each EXACT route that goes back to PARTIAL is one point, divided equally among the",
           "PARTIAL routes behind it. So the shares do not overlap, and add up to the number of these routes. The ranking goes by the share.", "",
           row(["", "Route", "Why it is PARTIAL", "Behind EXACT", "… on lines", "… on references", "Behind any route", "Freed alone, EXACT", "… any", "Share", "Combined: behind EXACT", "freed alone", "share"]), "|---" * 13 + "|"]
    for r in ranked:
        if r[10] or r[14]:
            out.append(row([r[0], r[1], r[4].replace("|", "/"), r[7], r[8], r[9], r[10], r[11], r[12], r[13], r[14], r[15], r[16]]))
    idle = [r[1] for r in ranked if not (r[10] or r[14])]
    out += [row(["", "**all**", "", sum(n in need for n in exact), sum(n in need for n in lines), sum(n in need for n in refs), len(need), "", "", num(sum(share.values())), sum(n in need2 for n in exact), "", num(sum(share2.values()))]), "",
            f"Nothing that has a class goes back to the other {len(idle)}: {', '.join(idle)}. Repairing one of them changes that route alone.", "",
            "## The best repairs together", "",
            "For each number of repairs, the most EXACT routes that can be freed, found by an exact search. The last column but one leaves out those with an unaudited number of ∗14 or later behind them.", ""]
    for title, nd, bl in (("Printed", need, blind), ("Combined", need2, blind2)):
        out += [row([title, "Repair", "EXACT routes freed", "… on lines", "… on references", "… with nothing unaudited behind", f"Freed among all {len(nd)} that go back to PARTIAL"]), "|---" * 7 + "|"]
        for k, top, sets in best_sets(nd, exact, 6):
            f = freed(nd, set(sets[0]))
            out.append(row([k, ", ".join(star(m) for m in sorted(sets[0], key=order)) + (f" (or one of {len(sets) - 1} other sets)" if len(sets) > 1 else ""), top,
                            sum(n in f for n in lines), sum(n in f for n in refs), sum(n in f and not bl[n] for n in exact), len(f)]))
        out.append("")
    lacks = {m: grounds(*uncited.get(m, ((), "", ""))) for m in partial}
    wants, wants2 = ({n: frozenset().union(*(lacks[m] for m in s)) for n, s in nd.items()} for nd in (need, need2))
    part, part2 = shares(wants, exact), shares(wants2, exact)
    found = sorted({x for s in lacks.values() for x in s}, key=lambda x: (-part[x], -sum(x in s for s in lacks.values()), x))
    out += ["## The omissions behind it", "",
            "The same count, by what is wanting and not by route. \"Allowed\" supposes that this one reference might be left out everywhere without making a route PARTIAL. It is a calculation and",
            "not a proposal: the approved standard allows none of these. The share is reckoned as above, among the omissions.", "",
            row(["Not cited", "PARTIAL routes that want it", "… and nothing else", "Behind EXACT", "If it alone were allowed: EXACT freed", "Share", "Combined: behind EXACT", "freed", "share"]), "|---" * 9 + "|"]
    out += [row([x, sum(x in s for s in lacks.values()), names(m for m in partial if lacks[m] == {x}) or "none", holds(wants, x, exact), alone(wants, x, exact), num(part[x]),
                 holds(wants2, x, exact), alone(wants2, x, exact), num(part2[x])]) for x in found]
    out += ["", row(["Allowed together", "EXACT routes freed, printed", "… and combined"]), "|---|---|---|"]
    for k, top, sets in best_sets(wants, exact, 4)[1:]:
        for x in sets[:3]:
            out.append(row([", ".join(sorted(x)), top, sum(n in freed(wants2, set(x)) for n in exact)]))
    out += ["", "\"other\": a citation that the reconstruction does not use, or another ground that is no reference. " + scopes(uncited, partial, names), "",
            "## EXACT routes, on lines and on references", "",
            "On lines: PM print a demonstration, and it was compared line by line. On references: PM print only a bracket of references, so there were no lines to compare.", "",
            "An unaudited number is never taken as cleared. ∗1 to ∗13 have no classes at all, and nearly every route goes back to them, so even the last row does not say that everything behind a route is sound.", ""]
    order_of = ["PARTIAL behind it", *(["PARTIAL and UNRESOLVED behind it", "UNRESOLVED behind it, and nothing PARTIAL"] if open2 else []), "PARTIAL and unaudited behind it", "nothing PARTIAL known, unaudited behind it", "nothing PARTIAL and nothing unaudited from ∗14 on"]
    for title, col in (("Printed", 5), ("Combined", 8)):
        k = Counter((r[2] == "references", r[col]) for r in routes if r[1] == "EXACT")
        out += [row([title, "On lines", "On references", "All"]), "|---|---|---|---|"]
        out += [row([w, k[False, w], k[True, w], k[False, w] + k[True, w]]) for w in order_of]
        out += [row(["**all**", len(lines), len(refs), len(exact)]), ""]
    out += ["## Unaudited and unresolved numbers", ""]
    if unaudited:
        out += [f"{len(unaudited)} numbers of ∗14 or later have no class. What they would get is not known: none counts as EXACT, and none as PARTIAL.", "",
                row(["Number", "Older word", "Behind EXACT, printed", "… that has nothing PARTIAL behind it", "Behind EXACT, combined", "PARTIAL behind the number itself"]), "|---|---|---|---|---|---|"]
        out += [row([r[0], r[1] or "none", r[2], r[4], r[5], r[6] or "none"]) for r in unaudited if r[2] or r[5]]
        rest = [r[0] for r in unaudited if not (r[2] or r[5])]
        out += ["", "No EXACT route goes back to: " + (", ".join(rest) or "none") + ".", ""]
    else:
        out += ["Every proposition of ∗14, ∗20 to ∗25 and ∗30 to ∗36 that has a Lean route, or stands behind one, has been audited. ∗1 to ∗13 have not been, and nothing here clears them.", ""]
    if unsettled:
        out += [f"UNRESOLVED: {', '.join(star(m) for m in sorted(unsettled, key=order))}. The text does not settle the class, so it counts neither as PARTIAL nor as cleared.",
                "Routes that go back to one: " + ("; ".join(f"{star(n)} ({local[n]}) to {names(open2[n])}" for n in sorted(open2, key=order)) or "none") + ". Such a route inherits UNRESOLVED, even if a PARTIAL one stands behind it too.", ""]
    heads = (["rank", "number", "page", "basis", "why_partial", "partial_behind_it", "cited_directly_by", "behind_exact", "behind_exact_on_lines", "behind_exact_on_references", "behind_any", "exact_freed_alone",
              "any_freed_alone", "share", "behind_exact_combined", "exact_freed_alone_combined", "share_combined"],
             ["number", "local_class", "basis", "partial_behind_it", "unaudited_behind_it", "standing", "partial_behind_it_combined", "unaudited_behind_it_combined", "standing_combined"],
             ["number", "older_word", "behind_exact", "behind_any", "behind_exact_with_nothing_partial", "behind_exact_combined", "partial_behind_the_number"])
    return {"impact-partial.csv": (heads[0], ranked), "impact-routes.csv": (heads[1], routes), "impact-unaudited.csv": (heads[2], unaudited)}, "\n".join(out)
