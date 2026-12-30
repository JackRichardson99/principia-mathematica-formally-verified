"""How the routes depend on the PARTIAL ones, and how far the figures turn on single items (CC-150).

Called by build_graph.py after impact.py, on the same citations and the same classes. No class is judged or
changed. Four words are used in one sense each:

  direct        the route's own printed references name the PARTIAL route
  transitive    the PARTIAL route is reached through another number that the route cites
  overlapping   two PARTIAL routes stand behind one and the same route
  jointly       every PARTIAL route behind a route must be repaired before it is free: the whole set
  necessary     is needed, and no part of it is enough

A pair may be both direct and transitive. "Necessary" is said of the inherited class and not of the
mathematics: whether some Lean proof does without the PARTIAL number is a column of its own.
"""
from collections import Counter, defaultdict

from impact import behind, needs


def relation(g, n, p):
    """How n goes back to p: "direct", "transitive", "direct and transitive", or None."""
    direct = p in g.get(n, ())
    further = any(p in behind(g, m) for m in g.get(n, ()) if m not in (n, p))
    return {(True, True): "direct and transitive", (True, False): "direct", (False, True): "transitive"}.get((direct, further))


def without(g, n, cut):
    """What n goes back to if the numbers in `cut` are not followed or reached."""
    return behind({a: [b for b in bs if b not in cut] for a, bs in g.items() if a not in cut}, n)


def gates(g, n, targets):
    """The numbers through which every path from n to any of `targets` goes, targets and n left out."""
    near = behind(g, n)
    on_a_path = [m for m in near if m not in targets and behind(g, m) & targets]
    return {m for m in on_a_path if not without(g, n, {m}) & targets}


def avoided(n, p, owned, uses, whole=None):
    """(a Lean proof of n that never meets a result for p, how many proofs n has). The proofs are followed
    through every numbered result that they use. That a proof does not meet p shows only that this proof does
    without the results listed for p; it may prove the same again in a lemma without a number.
    `whole`: the proofs of each number that are no step of another. A step that does without p is no proof of n that does."""
    mine, theirs = (whole or owned).get(n, ()), set(owned.get(p, ()))
    clear = [d for d in mine if d not in theirs and not behind(uses, d) & theirs]
    return (min(clear) if clear else "", len(mine))


def critical(g, need, local, count):
    """[(citing number, cited number, routes of `count` freed if this one citation were not followed)]: single
    citations on which an inherited PARTIAL hangs."""
    out = []
    reach = {n: behind(g, n) | {n} for n in count if n in need}
    bad = {m for m, c in local.items() if c == "PARTIAL"}
    live = {m for m in g if m in bad or behind(g, m) & bad}
    for a in live:
        for b in g[a]:
            if b not in bad and b not in live:
                continue
            h = dict(g)
            h[a] = set(g[a]) - {b}
            k = sum(a in r and not behind(h, n) & bad for n, r in reach.items())
            if k:
                out.append((a, b, k))
    return out


def exposure(g, need, local, count):
    """number -> routes of `count` that inherit nothing PARTIAL now and would if this number were PARTIAL."""
    out = Counter()
    for n in count:
        if n not in need:
            out.update(m for m in behind(g, n))
    return out


def tables(judged, g, more, kinds, owned, uses, order, star, whole=None):
    local = {n: c["local"] for n, c in judged.items()}
    wide = {n: set(g.get(n, ())) | set(more.get(n, ())) for n in {*g, *more}}
    need, need2 = needs(g, local), needs(wide, local)
    exact = [n for n in local if local[n] == "EXACT"]
    lines = {n for n in exact if judged[n]["basis"] != "references"}
    names = lambda ms: " ".join(star(m) for m in sorted(ms, key=order))
    row = lambda xs: "| " + " | ".join(str(x) for x in xs) + " |"

    pairs, how = [], defaultdict(Counter)
    for n in sorted({*need, *need2}, key=order):
        for p in sorted(need.get(n, frozenset()) | need2.get(n, frozenset()), key=order):
            r1, r2 = relation(g, n, p), relation(wide, n, p)
            clear, many = avoided(n, p, owned, uses, whole)
            lean = "no Lean proof" if not many else "a Lean proof does without it" if clear else "every Lean proof uses it"
            pairs.append([star(n), local[n], judged[n]["basis"], star(p), r1 or "only with the omitted references", r2,
                          len(need.get(n, ())), names(gates(g, n, {p})) if r1 else "", lean, clear])
            if local[n] == "EXACT" and r1:
                how[p][r1] += 1
                how[p][lean] += 1
    joint = defaultdict(list)
    for n in local:
        if n in need:
            joint[need[n]].append(n)
    joint = sorted(joint.items(), key=lambda x: (-sum(local[n] == "EXACT" for n in x[1]), -len(x[1]), len(x[0]), sorted(x[0], key=order)))
    sets = [[names(s), len(s), sum(local[n] == "EXACT" for n in ns), sum(n in lines for n in ns), sum(local[n] == "EXACT" and n not in lines for n in ns), len(ns), names(ns)] for s, ns in joint]
    behind_exact = [p for p in local if local[p] == "PARTIAL" and any(p in need.get(n, ()) for n in exact)]
    behind_exact.sort(key=lambda p: (-sum(p in need.get(n, ()) for n in exact), order(p)))
    cuts = sorted(critical(g, need, local, exact), key=lambda x: (-x[2], order(x[0]), order(x[1])))
    gate = Counter()
    for n in exact:
        if n in need:
            gate.update(gates(g, n, need[n]))
    risk, risk2 = exposure(g, need, local, exact), exposure(wide, need2, local, exact)
    props = [m for m in {*risk, *risk2} if kinds.get(m) == "proposition" and order(m)[0] >= 14]
    props.sort(key=lambda m: (-risk[m], -risk2[m], order(m)))

    out = ["# How the routes depend on the PARTIAL ones", "",
           "Generated by `build_graph.py` (`sensitivity.py`); do not edit. Provisional. **Nothing here has been independently verified;** `README.md` says what Codex has reviewed.", "",
           "This page changes no class and proposes no change. It says how the inherited classes of `IMPACT.md` come about, and which single items they turn on. It follows the citations that PM print;",
           "the tables beside it have the combined reading too, which adds the omitted references (`INHERITED-FIGURES.md`). *Direct*: the route's own references name the PARTIAL route. *Transitive*: it is reached through another number.",
           "*Overlapping*: two PARTIAL routes stand behind the same route. *Jointly necessary*: the whole set must be repaired before a route is free, and no part of the set is enough.", "",
           "## Direct and transitive", "",
           "For the EXACT routes that go back to a PARTIAL one. The first count is what repairing the route adds if it comes first, the second what it adds if it comes last; every other order lies between.", "",
           row(["PARTIAL route", "Freed if repaired first", "Freed if repaired last", "Direct only", "Direct and transitive", "Transitive only", "Some Lean proof does without it", "Every Lean proof uses it"]), "|---" * 8 + "|"]
    for p in behind_exact:
        ns = [n for n in exact if p in need.get(n, ())]
        out.append(row([star(p), sum(need[n] == {p} for n in ns), len(ns), how[p]["direct"], how[p]["direct and transitive"], how[p]["transitive"],
                        how[p]["a Lean proof does without it"], how[p]["every Lean proof uses it"]]))
    ex = [r for r in pairs if r[1] == "EXACT" and r[4] != "only with the omitted references"]
    k = Counter(r[4] for r in ex)
    lone = {r[0] for r in ex if r[4] != "transitive"}
    free = defaultdict(set)
    for r in ex:
        free[r[0]].add(r[8])
    allfree = sum(v == {"a Lean proof does without it"} for v in free.values())
    out += ["", f"{len(ex)} pairs in all: {k['direct']} direct only, {k['direct and transitive']} both, {k['transitive']} transitive only. {len(lone)} of the {len(free)} routes cite a PARTIAL route themselves; the other",
            f"{len(free) - len(lone)} inherit only through others.", "",
            "The last two columns are about Lean and not about the print. Where some Lean proof does without the number, the *proposition* does not need it, though the printed route goes back to it. The proof is named in",
            f"`sensitivity-pairs.csv`. For {allfree} of the {len(free)} routes this is so for each PARTIAL number behind it, taken singly. It does not make the route less PARTIAL in what it inherits, and it does not show that the",
            "proof found proves nothing equivalent in a lemma without a number.", "",
            "## Overlaps", "",
            "How many EXACT routes have both behind them. On the diagonal: how many have the one.", "",
            row([""] + [star(p) for p in behind_exact]), "|---" * (len(behind_exact) + 1) + "|"]
    both = lambda p, q: sum(p in need.get(n, ()) and q in need.get(n, ()) for n in exact)
    out += [row([f"**{star(p)}**"] + [both(p, q) or "" for q in behind_exact]) for p in behind_exact]
    always = [(p, q) for p in behind_exact for q in behind_exact if p != q and both(p, q) == both(p, p)]
    out += ["", "Never behind an EXACT route without the other: " + ("; ".join(f"{star(p)} without {star(q)}" for p, q in always) or "none") + ".", "",
            "## Jointly necessary sets", "",
            "Each route that goes back to PARTIAL belongs to exactly one set, so these counts do not overlap. A set of one is a route that a single repair would free.", "",
            row(["The set", "Size", "EXACT routes", "… on lines", "… on references", "Any routes"]), "|---" * 6 + "|"]
    out += [row([r[0], *r[1:6]]) for r in sets if r[2]]
    out += [row(["**all**", "", *[sum(r[i] for r in sets if r[2]) for i in (2, 3, 4, 5)]]), "",
            f"{sum(1 for r in sets if not r[2])} more sets stand behind routes of other classes only (`sensitivity-sets.csv`).", "",
            "## Gates", "",
            "A gate of a route is a number, itself not PARTIAL, through which *every* chain of citations to a PARTIAL route goes. It passes the class on and is not its cause.", "",
            row(["Gate", "Class", "EXACT routes for which it is a gate"]), "|---|---|---|"]
    top = sorted(gate, key=lambda m: (-gate[m], order(m)))
    out += [row([star(m), local.get(m, "none"), gate[m]]) for m in top[:12]]
    out += ["", "## Single citations", "",
            "If one printed citation had been misread, or were not needed for the route, how many EXACT routes would no longer go back to a PARTIAL one? These are the citations to check first against the page.", "",
            row(["The route", "cites", "EXACT routes that hang on it"]), "|---|---|---|"]
    out += [row([star(a), star(b), k]) for a, b, k in cuts[:12]]
    out += ["", f"{len(cuts)} citations have some route hanging on them; all are in `sensitivity-citations.csv`. To leave out any other single citation frees no EXACT route.", "",
            "## If another route proved PARTIAL", "",
            f"{sum(n not in need for n in exact)} EXACT routes go back to nothing PARTIAL now. The classes are provisional, so this says how many of them would, if the number named were PARTIAL. These are the classes to review first. In the last column a route",
            "that goes back to PARTIAL already by an omitted reference is not counted again.", "",
            row(["Number", "Class now", "EXACT routes that would then go back to PARTIAL", "Combined"]), "|---|---|---|---|"]
    out += [row([star(m), local.get(m, "none: unaudited"), risk[m], risk2[m]]) for m in props[:15]]
    out += ["", "## What this cannot show", "",
            "1. It follows references and not reasons. A route may cite a number for a part of it that is in order.",
            "2. The figures add nothing about ∗1 to ∗13, which have no classes.",
            "3. The classes behind it are provisional. An unaudited number is neither PARTIAL nor cleared.", ""]
    heads = (["number", "local_class", "basis", "partial_route", "relation", "relation_combined", "partial_routes_behind_it", "gates", "lean", "lean_proof_without_it"],
             ["jointly_necessary", "size", "exact", "exact_on_lines", "exact_on_references", "any", "routes"],
             ["number", "cites", "exact_routes_that_hang_on_it"],
             ["number", "class_now", "exact_that_would_inherit_partial", "exact_that_would_combined"])
    return {"sensitivity-pairs.csv": (heads[0], pairs), "sensitivity-sets.csv": (heads[1], sets), "sensitivity-citations.csv": (heads[2], [[star(a), star(b), k] for a, b, k in cuts]),
            "sensitivity-exposure.csv": (heads[3], [[star(m), local.get(m, "none"), risk[m], risk2[m]] for m in props])}, "\n".join(out)
