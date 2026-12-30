#!/usr/bin/env python3
"""Cross-section dependency graph of the formalized material (CC-143).

    build_graph.py --root TREE --raw RAW [--out DIR] [--check]

TREE  a checkout that holds the sources and the hand-made tables (see assemble.py)
RAW   the output of ExtractDeps.lean on the compiled modules of TREE
--check   write nothing; fail if a committed file differs

Five layers are kept apart. None is inferred from another.
  printed       what PM cites (printed-citations.csv, from the transcription)
  lean          what the elaborated Lean proof uses
  reading       what a printed proof uses without citing it, in our reading (hand-made tables)
  assumption    reconstruction assumptions and premisses that occur in a Lean statement
  extension     calculi and rules that go beyond the text, used by a Lean result
The rules are explained in README.md. The program stops, and guesses nothing, when a name in
a table has no declaration, when a calculus is not classified below, when a declaration is an
axiom, or when an axiom report differs from the record.
AI-drafted research tooling. What Codex has reviewed: README.md.
"""
import argparse, csv, glob, io, re, sys
from collections import Counter, defaultdict, deque
from pathlib import Path

from impact import assessment
from inherited import EVIDENCE, OTHER_GROUND, REVIEWED_291, REVIEWED_ENDINGS, evidence, not_carried, page as inherited_page, permits, with_evidence
from sensitivity import tables as sensitivity

HERE = Path(__file__).resolve().parent
SECTIONS = [1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 36, 37]

# Derivability predicates. (full name, class, what it is)
#   base   the propositional calculus of ∗1        recon  a reconstruction of PM's calculus
#   broad  allows more than the text of ∗9 states  ext    an experimental extension
CALCULI = {
    "Principia.Derives": ("base", "∗1, elementary propositions"),
    "M2.SectionB.Trace": ("broad", "∗9; allows ∗9·1 at a matrix with quantifiers (CC-129)"),
    "M2.SectionB.IndRecord.TraceI": ("broad", "Trace with individual witnesses recorded"),
    "M2.SectionB.XScope.XTrace": ("ext", "Trace with the scope definitions at every formula"),
    "M2.SectionB.Quant.Kit": ("ext", "any calculus with the rules of XTrace: XTrace, GTrace, TTrace"),
    "M2.SectionB.G911X.GTrace": ("ext", "XTrace with ∗9·11 at every matrix"),
    "M2.SectionB.TermSpec.TTrace": ("ext", "GTrace with ∗9·1 at compound terms"),
    "M2.SectionB.Hist.HTrace": ("hist", "∗9 with the matrices of ∗9·1 as a parameter: Hist (elementary only), Stage, HistX"),
    "M3.HTrace": ("recon", "ramified; apparent variables predicative (p. 173)"),
    "M3.QTrace": ("recon", "HTrace with the set of types of apparent variables as a parameter"),
    "M3.RTrace": ("ext", "ramified; apparent variables of every order (register A30)"),
}
# Theorems that give a derivation from truth in all models. A proof through one of them is
# not built from earlier propositions, so nothing behind it is counted as used.
COMPLETENESS = """M3.complete M3.fo_complete M3.InM2.complete""".split()
# Rules and axioms of the calculi that PM number. Several PM numbers may state one rule.
RULES = {
    "taut": "1.2", "add": "1.3", "perm": "1.4", "assoc": "1.5", "sum": "1.6",
    "pm12": "1.2", "pm13": "1.3", "pm14": "1.4", "pm15": "1.5", "pm16": "1.6", "pm21": "2.1",
    "pm91": "9.1", "pm911": "9.11", "g911": "9.11", "pm101": "10.1", "exT": "9.1",
    "mp": "1.1 1.11 9.12", "detach": "1.1 1.11 9.12", "generalize": "9.13 10.11", "gen": "9.13 10.11",
    "inst": "10.1", "exI": "9.1 10.24", "dist": "10.12", "exDef": "10.01"}
# A premiss that a theorem states instead of an axiom of reducibility, or a condition on names.
# When PM cite the number and the theorem states the premiss, the citation is not lost.
PREMISS_FOR = {"M3.RedAt": "12.1 12.11", "M3.comp": "12.1", "M3.compN": "12.1 12.11", "M3.HSymm": "13.16",
               "M3.RdC": "12.1", "M3.Cal": "12.1 13.101 13.15 20.3",
               "M3.HSubs": "13.101", "M3.Subs": "13.101", "M3.Leib": "13.101"}
PREMISSES = {
    "M3.RedAt": "∗12·1 (∗12·11) at one expression", "M3.HSymm": "∗13·16", "M3.HSubs": "∗13·101 at one expression",
    "M3.Subs": "∗13·101 at one expression", "M3.Leib": "∗13·101 for classes", "M3.Mem": "comprehension for membership",
    "M3.Has3": "∗20·3 one type up", "M3.BoolAt": "∗12·1 at the functions of ∗22·02 to ∗22·04",
    "M3.RdC": "∗12·1 at one class", "M3.Cal": "∗12·1 at x = x and at the functions of ∗22·02 to ∗22·04, with ∗13·101, ∗13·15 and ∗20·3 for classes",
    "M3.Closed": "the axioms are closed under change of names",
    "M3.Rich": "names enough of every type", "M3.WFC": "the context is well formed",
    "M2.SectionB.GenX.Supply": "a name of an individual not in a given formula",
    "M2.SectionB.RenameGen.Supply": "names enough of one type"}
# ∗13 has theorems that state several propositions together.
STAR13 = {
    "six": "13.1 13.15 13.17 13.18 13.19 13.3", "seven": "13.11 13.171 13.172 13.181 13.182 13.183",
    "strict_symm": "13.16", "expressions_subs": "13.101",
    "twelve": "13.12 13.13 13.14 13.191 13.192 13.193 13.194 13.195 13.196", "twelve_two": "13.21 13.22"}
STAR13_PRINTED = {"printed_192": "13.192", "printed_21": "13.21", "printed_22": "13.22"}
DERIVED = {"rec", "recOn", "casesOn", "brecOn", "below", "noConfusion", "noConfusionType", "injEq", "inj",
           "sizeOf_spec", "elim", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "ndrec", "ndrecOn", "ext", "ext_iff"}
KIND_ORDER = ["definition", "primitive", "proposition"]


def num(s):
    return s.strip().lstrip("*∗").replace("·", ".")


def star(n):
    return "∗" + n.replace(".", "·")


def order(n):
    a, _, b = n.partition(".")
    return (int(a), "." + b, n)


def table(root, path):
    with open(root / path, encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


# ---------------------------------------------------------------- Lean side

class Lean:
    def __init__(self, raw):
        self.imports, self.info, owners, self.core = {}, {}, defaultdict(list), {}
        for line in Path(raw).read_text(encoding="utf8").split("\n"):
            p = line.rstrip("\n").split("\t")
            if p[0] == "M":
                self.imports[p[1]] = p[2].split()
            elif p[0] == "C":
                _, mod, name, kind, parent, aux, ty, val = p
                owners[name].append(mod)
                self.info[name, mod] = dict(name=name, mod=mod, kind=kind, parent=parent, aux=aux == "aux", ty=ty, val=val)
            elif p[0] == "X":
                self.core[p[1]] = set() if p[2] == "-" else set(p[2].split())
        self.closure = {}
        for m in self.imports:
            self._close(m)
        self.owners = owners
        self.children = defaultdict(list)
        for k, c in self.info.items():
            if c["kind"] == "constructor":
                self.children[c["parent"], k[1]].append(k)
        for k, c in self.info.items():
            for f in ("ty", "val"):
                c[f] = [] if c[f] == "-" else [self.find(n, k[1]) for n in c[f].split()]
        bad = [k[0] for k, c in self.info.items() if c["kind"] == "axiom"]
        if bad:
            sys.exit(f"declared as axioms: {bad[:10]}")
        self.preds = {n: self.only(n) for n in CALCULI}
        self._memo = {}

    def _close(self, m):
        if m not in self.closure:
            self.closure[m] = {m}
            for i in self.imports[m]:
                if i in self.imports:
                    self.closure[m] |= self._close(i)
        return self.closure[m]

    def find(self, name, mod):
        """The declaration `name` that module `mod` sees; a library name stays a string."""
        have = [m for m in self.owners.get(name, ()) if m in self.closure[mod]]
        # Lean may make the same equation lemma in two modules; a source name must be unique
        if len(have) > 1 and not self.info[name, have[0]]["aux"] and not re.search(r"\.eq_(\d+|def)$", name):
            sys.exit(f"{name}: declared twice in the imports of {mod}")
        if have:
            return name, have[0]
        if name not in self.core:
            sys.exit(f"{name}: unknown in {mod}")
        return name

    def only(self, name):
        have = self.owners.get(name, [])
        have = [m for m in have if m != "Calculus"] if len(have) > 1 else have
        if len(have) != 1:
            sys.exit(f"{name}: expected one declaration, found {have}")
        return name, have[0]

    # Lean makes further constants for one source declaration. They are not nodes.
    def made(self, k):
        c = self.info[k]
        return c["aux"] or c["kind"] == "recursor" or self.derived(k)

    def derived(self, k):
        """Made for an inductive type (`T.casesOn`, `T.below.c`); `M3.elim` is a source name."""
        return bool(set(k[0].split(".")[1:]) & DERIVED) and self.inductive_of(k) is not None

    def inductive_of(self, k):
        parts = k[0].split(".")
        for i in range(len(parts) - 1, 0, -1):
            p = (".".join(parts[:i]), k[1])
            if p in self.info and self.info[p]["kind"] == "inductive":
                return p
        return None

    def fold(self, ks):
        """Replace constants made by Lean by the declarations they stand for."""
        out, seen, todo = set(), set(), list(ks)
        while todo:
            k = todo.pop()
            if isinstance(k, str) or k in seen:
                continue
            seen.add(k)
            if not self.made(k):
                out.add(k)
                continue
            last = k[0].split(".")
            if self.derived(k) or self.info[k]["kind"] == "recursor":
                i = self.inductive_of(k)
                if i:
                    out.add(i)
            elif any(s.startswith("match_") for s in last):
                # patterns name every constructor; naming one is not using it as a rule
                todo += [d for d in self.info[k]["val"] if not isinstance(d, str) and (self.derived(d) or self.info[d]["kind"] == "recursor")]
            elif re.fullmatch(r"eq_\w+|eq_def|_sunfold|_unsafe_rec", last[-1]):
                p = (".".join(last[:-1]), k[1])
                out.update([p] if p in self.info else [])
            else:
                todo += self.info[k]["val"] + self.info[k]["ty"]
        return out

    def uses(self, k, part):
        if (k, part) not in self._memo:
            self._memo[k, part] = self.fold(self.info[k][part]) - {k}
        return self._memo[k, part]

    def statement(self, k):
        """What the statement says once definitions are written out."""
        seen, todo = set(), list(self.uses(k, "ty"))
        while todo:
            d = todo.pop()
            if d not in seen:
                seen.add(d)
                if self.info[d]["kind"] == "def":
                    todo += self.uses(d, "val")
        return seen

    def transfers(self, k):
        """A theorem proved by induction on derivations: its proof names every rule of the
        calculus, once for each case. That is not a use of those rules."""
        if self.info[k]["kind"] != "theorem":
            return False
        todo, seen = list(self.info[k]["val"]), set()
        while todo:
            d = todo.pop()
            if isinstance(d, str) or d in seen or not self.made(d):
                continue
            seen.add(d)
            if self.derived(d) or self.info[d]["kind"] == "recursor":
                if self.is_calculus(self.inductive_of(d)):
                    return True
            else:
                todo += self.info[d]["val"]
        return False

    def is_calculus(self, k):
        """A family of propositions whose constructors include detachment."""
        if k is None or self.info[k]["kind"] != "inductive":
            return False
        return any((f"{k[0]}.{c}", k[1]) in self.info for c in ("mp", "detach", "cut")) or k in self.preds.values()

    def axioms(self):
        """Axioms of every constant, from the whole graph, nothing folded."""
        done = {k: set() for k in self.info}
        deps = {}
        for k, c in self.info.items():
            ds = set(c["ty"] + c["val"])
            if c["kind"] == "inductive":  # its constructors, as `#print axioms` does
                ds |= {j for j in self.children.get(k, ())}
            deps[k] = [d for d in ds if not isinstance(d, str)]
            for d in ds:
                if isinstance(d, str):
                    done[k] |= self.core[d]
        # a type and its constructors refer to one another, so repeat until nothing changes
        change = True
        while change:
            change = False
            for k, ds in deps.items():
                new = set().union(done[k], *(done[d] for d in ds))
                if new != done[k]:
                    done[k], change = new, True
        return done


# ---------------------------------------------------------------- PM numbers and their Lean results

class Entries:
    """PM number -> kind, page, and the Lean results a table gives for it, with a role."""

    def __init__(self, root, lean):
        self.lean, self.kind, self.page = lean, {}, {}
        self.results = defaultdict(dict)          # number -> {declaration: role}
        self.route, self.fidelity, self.missing = {}, {}, []
        self.by_last = defaultdict(list)
        for k in lean.info:
            if not lean.made(k):
                self.by_last[k[0].split(".")[-1]].append(k)
        self.section_a(root)
        self.star9(root)
        self.star10_11(root)
        self.star12_13(root)
        self.audited(root)
        self.star14(root)
        self.star20_21(root)
        self.star22(root)
        self.star23(root)
        self.star24(root)
        self.star25(root)
        self.own_proofs(root)
        if self.missing:
            sys.exit("named in a table, not declared in Lean:\n  " + "\n  ".join(self.missing))

    def entry(self, n, kind, page=""):
        self.kind.setdefault(n, kind)
        if page:
            self.page.setdefault(n, re.sub(r"^p\.\s*", "", page))

    def add(self, n, token, role, within):
        """`within`: prefix of the modules in which the table's names are to be looked up."""
        token = token.strip()
        have = [k for k in self.by_last.get(token.split(".")[-1], []) if k[1].startswith(within)
                and (k[0] == token or k[0].endswith("." + token))]
        if token in [k[0] for k in have]:
            have = [k for k in have if k[0] == token]
        if len(have) > 1:
            shallow = min(k[0].count(".") for k in have)
            have = [k for k in have if k[0].count(".") == shallow]
        if len(have) != 1:
            self.missing.append(f"{star(n)}: {token} ({within}…): {[k[0] for k in have] or 'none'}")
        else:
            self.results[n].setdefault(have[0], role)

    def section_a(self, root):
        for r in table(root, "ledger/ledger-m1.csv"):
            n = num(r["pm_id"])
            self.entry(n, {"theorem": "proposition"}.get(r["kind"], r["kind"]), r["page"])
            if r["kind"] == "theorem" or ("Principia." + r["lean_name"], "Solution") in self.lean.info:
                self.add(n, "Principia." + r["lean_name"], "definition" if r["kind"] == "definition" else "proof", "Solution")
        self.add("1.01", "Principia.imp", "definition", "Solution")
        for c in ("taut", "add", "perm", "assoc", "sum"):
            self.add(RULES[c], "Principia.Derives." + c, "rule", "Solution")

    def star9(self, root):
        kinds = {"Df": "definition", "Pp": "primitive", "verbal definition": "definition"}
        for r in table(root, "Research/M2/STAR-9-AUDIT.csv"):
            n = num(r["entry"])
            self.entry(n, kinds.get(r["historical_class"], "proposition"), r["page_1910"])
        for d in range(1, 9):
            self.add(f"9.0{d}", f"M2.SectionB.Expands.d0{d}", "definition", "Research.M2") if d <= 8 else None
        for c in ("pm91", "pm911", "detach", "generalize"):
            for n in RULES[c].split():
                if n in self.kind and n.startswith("9."):
                    self.add(n, "M2.SectionB.Trace." + c, "rule", "Research.M2")
        shapes = [("M2.SectionB.S9Q.pm9", ""), ("M2.SectionB.Compound9.pm9", ""), ("M2.SectionB.IndRecord.Subst9.pm9", "_subst"), ("trace_9", "")]
        for k in sorted(self.lean.info):
            if self.lean.made(k) or self.lean.info[k]["kind"] != "theorem" or not k[1].startswith("Research.M2"):
                continue
            for pre, suf in shapes:
                name = k[0] if "." in pre else k[0].split(".")[-1]
                m = re.fullmatch(re.escape(pre) + r"(\d+)(_plain)?" + suf, name)
                if m and "9." + m[1] in self.kind:
                    self.results["9." + m[1]].setdefault(k, "proof")
        self.add("9.2", "pm92_derived", "proof", "Research.M2.SectionB")

    def star10_11(self, root):
        for path, pg, kindcol in (("handover/cc-012/STAR-10-LEDGER.csv", "printed_page", None), ("handover/cc-027/STAR-11-LEDGER.csv", "printed_page", "kind")):
            for r in table(root, path):
                n, st = num(r["entry"]), r["printed_statement"]
                kind = r[kindcol] if kindcol else "definition" if re.search(r"\bDf\s*$", st) else "primitive" if n in ("10.121", "10.122") else "proposition"
                self.entry(n, {"theorem": "proposition", "primitive proposition": "primitive"}.get(kind, kind), r[pg])
                for t in r["lean_declaration"].split(";"):
                    t = t.strip()
                    if re.fullmatch(r"S1[01]E?\.\w+", t):
                        self.add(n, "M2.SectionB." + t, "printed route" if t.endswith("_printed") else "proof", "Research.M2")
                    elif kind == "definition" and "A2" in t:
                        self.add(n, "M2.SectionB.S11." + ("E2" if n in ("11.03", "11.04") else "A2"), "definition", "Research.M2")

    def star12_13(self, root):
        for n, a, b in (("12.1", "M3.Red", "M3.pm121_all"), ("12.11", "M3.Red2", "M3.pm1211_all")):
            self.entry(n, "primitive", "174")
            self.add(n, a, "rule", "Research.M3")
        self.add("12.1", "M3.HRed", "rule", "Research.M3")
        self.add("12.1", "M3.ERed", "rule", "Research.M3")
        self.add("12.11", "M3.HRed", "rule", "Research.M3")
        self.add("12.11", "M3.ERed", "rule", "Research.M3")
        self.entry("13.01", "definition", "176")
        self.entry("13.02", "definition", "176")
        self.entry("13.03", "definition", "176")
        self.add("13.01", "M3.identT", "definition", "Research.M3")
        for r in table(root, "handover/cc-065/STAR-13-STRENGTH.csv"):
            n = num(r["proposition"].split(",")[0])
            self.entry(n, "proposition")
            for t in r["lean_positive"].split(";"):
                self.add(n, "M3." + t.strip(), "proof", "Research.M3")
        for names, role in ((STAR13, "proof"), (STAR13_PRINTED, "printed route")):
            for t, ns in names.items():
                for n in ns.split():
                    self.add(n, "M3." + t, role, "Research.M3")

    def audited(self, root):
        """The audits, the approved standard first. Read before the older tables, so that a proof which an
        audit found not to be the printed one is no longer called a printed route."""
        self.fidelity = {n: c["local"] for n, c in class_rows(root).items()}
        for r in [r for d in AUDITED for r in table(root, d + "/ROUTE-CLASSES.csv")] + table(root, AUDIT):
            n = num(r["number"])
            for col, role in (("lean_route", "printed route"), ("lean_other_proof" if "lean_other_proof" in r else "lean_older_route", "proof")):
                for t in re.split(r"[;\s]+", r[col]):
                    if t:
                        self.add(n, "M3." + t, role, "Research.M3")

    def star14(self, root):
        self.entry("14.01", "definition", "184")
        for r in table(root, "handover/cc-090/STAR-14-INVENTORY.csv"):
            self.entry(num(r["number"]), r["kind"].split(" ")[0] if r["kind"].startswith("def") else "proposition", r["page"])
        for n in ("14.01", "14.02", "14.03", "14.04"):
            self.entry(n, "definition")
            self.add(n, "M3.elim", "definition", "Research.M3")
        for r in table(root, "handover/cc-120/STAR-14-ROUTES.csv"):
            n = num(r["number"])
            self.route[n] = r["route"]
            for col, role in (("lean_route", "printed route"), ("lean_other_proof", "proof")):
                for t in r[col].split():
                    self.add(n, "M3." + t.strip(";,"), role, "Research.M3")

    def star20_21(self, root):
        newer = ("handover/cc-116/STAR-20-21-ROUTES.csv", "handover/cc-126/ROUTE-CLASSES.csv")
        for path in ("handover/cc-120/STAR-20-INVENTORY.csv", "handover/cc-120/STAR-21-INVENTORY.csv", *newer):
            if not (root / path).exists():
                continue
            for r in table(root, path):
                n = num(r["number"])
                if path not in newer:
                    self.entry(n, r["kind"], r["page"])
                if "class" not in r:        # the older word is kept beside the class of CC-126
                    self.route[n] = r["route"]
                d = self.kind[n] == "definition"
                for col, role in (("lean_route", "printed route"), ("lean_proof", "proof"), ("lean_other_proof", "proof")):
                    for t in re.split(r"[;\s]+", r.get(col) or ""):
                        if t:
                            self.add(n, "M3." + t, "definition" if d else role, "Research.M3")

    def star22(self, root):
        """All of ∗22: the inventory and the pilot (PR #195), then the rest (PR #198)."""
        for r in table(root, "handover/cc-142/STAR-22-INVENTORY.csv"):
            n = num(r["number"])
            self.entry(n, r["kind"], r["page"])
            if r["kind"] == "definition":
                for t in r["lean"].split():
                    self.add(n, "M3." + t, "definition", "Research.M3")
        self.add("22.71", "M3.cup3", "definition", "Research.M3")     # the inventory is older than its definition
        for r in table(root, "handover/cc-142/STAR-22-ROUTES.csv") + table(root, REST22):
            n = num(r["number"])
            for col, role in (("lean_route", "printed route"), ("lean_other_proof", "proof")):
                for t in r[col].split():
                    self.add(n, "M3." + t, role, "Research.M3")


    def star23(self, root):
        """∗23 (PR #211). PM print no demonstration there and no reference: `model` is the proposition of ∗22 that
        the general analogy of p. 226 points to. The proofs come with the audit."""
        self.model = {}
        for r in table(root, STAR23 + "/STAR-23-INVENTORY.csv"):
            n = num(r["number"])
            self.entry(n, r["kind"], r["page"])
            self.model[n] = num(r["model"])
            if r["kind"] == "definition":
                for t in r["lean"].split():
                    self.add(n, "M3." + t, "definition", "Research.M3")

    def star25(self, root):
        """∗25 (PR #224). As ∗23: PM print neither demonstration nor reference, and p. 241 points to ∗24."""
        for r in table(root, STAR25 + "/STATEMENT-FIDELITY.csv"):
            n = num(r["number"])
            self.entry(n, r["kind"], r["page"])
            self.model[n] = num(r["model"])
            if r["kind"] == "definition":
                for t in r["lean"].split():
                    self.add(n, "M3." + t, "definition", "Research.M3")

    def own_proofs(self, root):
        """∗30 (PR #229), ∗31 (PR #232), ∗32 (PR #234), ∗33 (PR #237), ∗34 (PR #239), ∗35 (PR #241) and ∗36 (PR #243). There is no general analogy here, as for ∗23 and ∗25. PM print a demonstration or references, or direct to a model at the place, or print
        nothing (∗33·103, ∗35·101 ·102 ·103 ·472 ·473 ·474). The proofs come with the audits."""
        for d in OWN_PROOFS:
            for r in table(root, d + "/STATEMENT-FIDELITY.csv"):
                n = num(r["number"])
                self.entry(n, r["kind"], r["page"])
                if r["kind"] == "definition":
                    for t in r["lean"].split() if r["lean"].split(":")[0] != "none" else ():       # "none": a definition that only settles brackets, as ∗35·05
                        self.add(n, "M3." + t, "definition", "Research.M3")

    def star24(self, root):
        """∗24 (PR #218). The proofs come with the audit."""
        for r in table(root, STAR24 + "/STAR-24-INVENTORY.csv"):
            n = num(r["number"])
            self.entry(n, r["kind"], r["page"])
            if r["kind"] == "definition":
                for t in r["lean"].split():
                    self.add(n, "M3." + t, "definition", "Research.M3")


def cited_numbers(text):
    return [f"∗{m[1]}·{k}" for m in re.finditer(r"∗(\d+)((?:·\d+)+)", text) for k in re.findall(r"\d+", m[2])]


# A form for two or more variables that PM never state: authorized by p. 161 with p. 212 or p. 226, on five conditions
# (the standard, T5). The edge leads to the proposition of ∗10 whose analogue it is. It has no number in ∗11.
UNNUMBERED = "textually authorized, unnumbered analogue"


LEAN_ONLY = "in Lean only, not a step of PM"


def asked(r):
    """Whose the step is. "PM, in the model" is a step of PM: ∗25 has it as its model in ∗24 does."""
    who = r.get("asked_by") or "PM"
    if who == "PM" or who.startswith("PM,"):
        return "tacit (T3)"
    if who.startswith("ours"):
        return LEAN_ONLY
    sys.exit(f"{r['number']}: asked by {who!r}, which is neither PM nor ours")


CONJECTURED = "conjectured model, ours: PM do not direct to it, and it is not followed"
# What a printed proof uses and does not cite. From ∗33 on an audit has it in a column of its own, `uncited_numbers`. In an older one it stands in prose, and
# prose also names the place of a step, another way to take it, the reference that it replaces, or a model. Codex (review of ∗33, 6.2) found that such numbers
# had become dependencies at seven routes of ∗33, and that a field beginning "as in" had been skipped whole. So nothing is guessed any more: a field that is
# not a plain list (`PLAIN`) is entered here by hand, and the build stops at one that is missing.
# number -> (the numbers, what is wanting besides and has no number)
CONVERSE = "the converse of ∗23·45, which PM print with ⊃ only"
UNCITED = {
    "20.57": ("20.21 20.25 12.1", ""), "21.57": ("21.21 21.25 12.11", ""),                                   # "∗20·25 for ∗13·183": the second is cited
    **{n: ("", "other") for n in ("20.631", "20.632", "21.631", "21.632")},                                      # "citation not used"
    "22.32": ("20.3 20.15", ""), "23.32": ("21.3 21.15", ""), "31.34": ("21.57 21.21 21.22", ""),                # in brackets: another way (Codex, review of ∗32, 1)
    "22.6": ("20.17 12.1", ""), "22.94": ("20.17 12.1", ""), "23.6": ("21.17 12.11", ""), "23.94": ("21.17 12.11", ""),      # "for the printed ∗10·1"
    "23.74": ("", CONVERSE), "25.47": ("23.51", CONVERSE),                                                       # ∗23·45 itself is cited there
    "30.22": ("10.24", ""), "30.37": ("10.24", ""), "30.501": ("14.242", ""),
    **{n: ("21.57", "") for n in ("31.131", "31.16", "31.21", "31.22", "31.33")}, "31.132": ("21.57 12.11", ""), "31.14": ("21.57 21.2", ""), "31.15": ("21.57 21.2", ""),
    "31.41": ("21.57 21.18", ""), "31.51": ("21.57 21.18 21.17 12.11", ""),
    "32.132": ("20.59 12.1", ""), "32.133": ("20.59 12.1", ""), "32.18": ("20.59", ""), "32.181": ("20.59", ""),
    **{n: ("21.57 20.59 20.25", "") for n in ("32.24", "32.241")},                                               # "∗20·59 for a relation", which has no number in ∗21
    **{n: ("21.57 20.15 20.59", "") for n in ("32.3", "32.31", "32.32", "32.33", "32.34", "32.35")},
    "32.41": ("20.57 10.35 14.113", ""), "32.42": ("20.57", "")}
PLAIN = r"(∗\d+(·\d+)+(,? \(?twice\)?)?|(a )?change of scope,? by ∗12·11?)"
# Cited by PM at one step and wanting at another, so that the number is in both lists.
ALSO_CITED = {"24.4": "22.51 22.57", "24.431": "22.51", "24.432": "22.51 22.57", "25.4": "23.51 23.57", "25.431": "23.51", "25.432": "23.51 23.57"}


def uncited_in(r):
    """(the numbers, what else is wanting) of a row of ROUTE-CLASSES.csv. A number that the route also cites must be one of `ALSO_CITED`."""
    n = num(r["number"])
    if "uncited_numbers" in r:
        text = r["uncited_numbers"].strip()
        if text != "none" and not re.fullmatch(r"∗\d+(·\d+)+( ∗\d+(·\d+)+)*", text):
            sys.exit(f"{r['number']}: uncited_numbers has {text!r}, which is neither a list of numbers nor \"none\"")
        ks = [num(k) for k in cited_numbers(text)]
        rest = "other" if not ks and r["uncited"].strip() not in ("", "none") else ""
        if "uncited_other" in r:                            # from ∗35 on: what is wanting and has no number, whether or not something with a number is wanting too
            if not r["uncited_other"].strip():
                sys.exit(f"{r['number']}: uncited_other is empty; it must have words or \"none\"")
            rest = "" if r["uncited_other"].strip() == "none" else r["uncited_other"].strip()
        elif int(n.split(".")[0]) >= 35:
            sys.exit(f"{r['number']}: no column uncited_other. At ∗35·26 an omission without a number was lost beside two with one (Codex, review of ∗35, 6.5)")
    elif n in UNCITED:
        ks, rest = UNCITED[n][0].split(), UNCITED[n][1]
        if not set(ks) <= {num(k) for k in cited_numbers(r["uncited"])}:
            sys.exit(f"{r['number']}: UNCITED has a number that the audit does not name: {r['uncited']!r}")
    elif r["uncited"] and not re.fullmatch(PLAIN + r"([; ]+" + PLAIN + ")*", r["uncited"]):
        sys.exit(f"{r['number']}: enter by hand in UNCITED what is wanting: {r['uncited']!r}")
    else:
        ks, rest = [num(k) for k in cited_numbers(r["uncited"])], ""
    cited = {num(k) for k in cited_numbers(" ".join(r.get(c) or "" for c in ("printed_citations", "discharged_by_definition", "citations_substituted")))}
    if set(ks) & cited != set(ALSO_CITED.get(n, "").split()):
        sys.exit(f"{r['number']}: {sorted(set(ks) & cited)} is given as cited and as not cited")
    return ks, rest


def derived_from(r):
    """The numbers from which a left-out step is derived. A row without any is an error: no edge is lost in silence."""
    found = cited_numbers(r["derivation"])
    if not found:
        sys.exit(f"{r['number']}: no number in the derivation {r['derivation']!r}")
    return list(dict.fromkeys(found))


def readings(root, dirs=None):
    """What the hand-made tables say a printed proof uses without citing it: our reading.
    A number audited under the approved standard is read from its audit alone. For the others from
    ∗22·54 on, PR #198 has tested the forecasts of the inventory in Lean, and takes their place."""
    done, dirs, gaps, printed = set(), AUDITED if dirs is None else dirs, set(), {}
    like = set()
    for d in dirs:
        for r in table(root, f"{d}/ROUTE-CLASSES.csv"):
            done.add(r["number"])
            gaps |= {(r["number"], k) for k in uncited_in(r)[0] if k in PERMUTATIONS}
            printed[r["number"]] = set(cited_numbers(r.get("printed_citations") or ""))
            like |= {r["number"]} if r.get("basis") == "as in" else set()
            for k in uncited_in(r)[0]:
                yield ("reading", r["number"], star(k), d.split("/")[1], "", "", "used, not cited", r["uncited"])
            for k in cited_numbers(r.get("conjectured_model") or ""):
                yield ("reading", r["number"], k, d.split("/")[1], "", "", CONJECTURED, r["reason"])
        for r in table(root, f"{d}/TACIT-STEPS.csv"):
            how = asked(r)
            for k in cited_numbers(r.get("pm_rule") or r["pm_rule_two_variables"]):
                yield ("reading", r["number"], k, d.split("/")[1], r.get("where") or r.get("lean_theorem") or r["step"], r["lean_lemma"], how, f"{r['rules']}: {r.get('printed_before') or r['before']} | {r.get('printed_after') or r['after']}")
        if (root / d / "T4-STEPS.csv").exists():
            for r in table(root, f"{d}/T4-STEPS.csv"):
                how = "left out, as PM announce (T4.1)" if "T4.1" in (r.get("kind") or r["rule"]) else "left out, as PM announce (T4)"
                if "page" not in r:             # ∗23, ∗25: the authority is that of the model, carried over
                    sec = num(r["number"]).split(".")[0]
                    r["page"] = re.search(r"\(.*?p{1,2}\. (\d[\d–; ]*)", r["authority"])[1].strip() + ", " + ANALOGY[sec][0]
                    r["scope"] = f"∗{sec}, by the general analogy of p. {ANALOGY[sec][0]}"
                shown = {c: r[c] for c in EVIDENCE if r.get(c)}
                shown |= {"lemma": r["lean_lemma"]} if shown or r["page"] == "291" else {}
                if r["page"] == "291" and r["derivation"] != "∗36·11":
                    sys.exit(f"{r['number']}: the notice of p. 291 is about ∗36·11 and nothing else, and the record has {r['derivation']!r}")
                for k in derived_from(r):
                    yield ("reading", r["number"], k, d.split("/")[1], r.get("what_is_done") or "", r["lean_lemma"], how, with_evidence(f"p. {r['page']}: {r['authority']} | scope: {r['scope']}", shown))
        if (root / d / "UNNUMBERED-ANALOGUES.csv").exists():
            for r in table(root, f"{d}/UNNUMBERED-ANALOGUES.csv"):
                bad = [c for c in r if c.startswith("condition_") and not r[c].startswith("met")]
                if bad:
                    sys.exit(f"{r['number']}, analogue of {r['analogue_of']}: {bad} not met")
                yield ("reading", r["number"], r["analogue_of"], d.split("/")[1], "", r["lean_lemma"], UNNUMBERED,
                       f"for ({r['variables']}): not {r['analogue_of']} itself, and not printed in PM | {r['authority']} | {r['statement_for_two']}")
        rows = table(root, f"{d}/EXCHANGES.csv") if (root / d / "EXCHANGES.csv").exists() else []
        if any("uncited_other" in r for r in table(root, f"{d}/ROUTE-CLASSES.csv")):              # from ∗35 on: every gap has its occurrence, and no table is no excuse
            told = {(r["number"], num(r["exchanged_by"])) for r in rows if r["authority"] == "none"}
            if lost := {(r["number"], k) for r in table(root, f"{d}/ROUTE-CLASSES.csv") for k in uncited_in(r)[0] if k in PERMUTATIONS} - told:
                sys.exit(f"{d}: an exchange is among the uncited steps and has no row in EXCHANGES.csv: {sorted(lost)}")
        if rows:
            if len(set(named := [(r["number"], r["occurrence"]) for r in rows if "occurrence" in r])) != len(named):
                sys.exit(f"{d}/EXCHANGES.csv: an occurrence is given twice")
            for r in rows:
                kind, by = exchange(r, gaps, printed, rows, like)
                if not kind:
                    continue
                yield ("reading", r["number"], by, d.split("/")[1], "", r["lean"], kind,
                       f"p. {r['page']}: {r['direction_in_pm']} | {r['order_before']} to {r['order_after']}: {r['why_forced']}" + (f" | occurrence {r['occurrence']}" if "occurrence" in r else ""))
    yield from (e for e in older_readings(root) if e[1] not in done)


# What PM have for changing the order of quantifiers. A number of these that an audit gives as uncited is an exchange left without its reference.
PERMUTATIONS = {"11.2", "11.21", "11.22", "11.23", "11.24", "11.6"}
UNIVERSAL = {"11.2", "11.21"}           # these exchange (x) and (y), the others (∃x) and (∃y)
# The words of the older tables, ∗20 to ∗34, where PM direct to a model. Anything else stops the build: an empty field had passed as "forced" (Codex, review of ∗35, 6.4).
DIRECTED = r'"?(Similar proof|Proof as in|The proof proceeds as in)\b.*|the same'


def exchange(r, gaps, printed, rows=(), like=()):
    """(what a row of EXCHANGES.csv is, the proposition that makes the exchange). Nothing for the first if PM cite the proposition, there or in the model: the citation is in the layer `printed`.
    From ∗35 on each occurrence has a row, with `exchanged_by`, a number of `PERMUTATIONS`, and `authority`, each checked against the audit's own lists:
      "cited"                     the number is among the printed citations of the route;
      "cited in the model ∗n"     ∗n is the model of the route, and the number is among the printed citations of ∗n;
      "directed analogy to ∗n"    ∗n is the model of the route. If the number is among the uncited ones too, another occurrence must be the gap;
      "none"                      a gap: the number is among the uncited ones.
    ∗n is the model if the route is classed "as in" and names ∗n among its printed citations. Where it names more than one, this can't tell which of them gives the direction: that is for the audit.
    Before, a route with no model passed as "directed", and any number that cites the exchange as a
    model (Codex, review of ∗36, 6.5). `gaps`: (number, permutation) for each that the audit gives as uncited. `printed`: number -> its printed citations.
    `rows`: all rows of the table. `like`: the routes that are classed "as in".
    The older tables have neither column. There the exchange is ∗11·2, unless it is cited; and since a gap is known for the route only, a route with a gap may have one row and no more."""
    n, forced, gap = r["number"], "exchange, forced by the analogy that PM direct to", "exchange, used and not cited: a gap"
    mine = [x for x in rows if x["number"] == n] or [r]
    if "authority" in r:
        by, what = r["exchanged_by"], r["authority"]
        if num(by) not in PERMUTATIONS or not r["occurrence"].isdigit():
            sys.exit(f"{n}: an exchange by {by!r}, which exchanges nothing, or without its occurrence")
        if ("∃" in r.get("order_before", "")) != (num(by) not in UNIVERSAL) and "order_before" in r:
            sys.exit(f"{n}: {by} doesn't exchange the quantifiers of {r['order_before']}")
        m = re.fullmatch(r"(cited in the model|directed analogy to) (∗\d+·\d+)", what)
        model = m and n in like and m[2] in printed.get(n, ())
        listed = (n, num(by)) in gaps
        if what == "cited" and by in printed.get(n, ()) or model and m[1] == "cited in the model" and by in printed.get(m[2], ()):
            return None, by
        if model and m[1] == "directed analogy to" and (not listed or any(x["authority"] == "none" and x["exchanged_by"] == by for x in mine)):
            return forced, by
        if what == "none" and listed:
            return gap, by
        sys.exit(f"{n}: an exchange by {by} with the authority {what!r}, which the audit's lists do not bear out")
    if r["direction_in_pm"] == "a cited proposition":
        return None, ""
    here = {k for m, k in gaps if m == n}
    if here and (len(mine) > 1 or here != {"11.2"}):
        sys.exit(f"{n}: which exchange is the gap, and by which proposition, needs the columns `occurrence`, `exchanged_by` and `authority`")
    if here:
        return gap, "∗11·2"
    if not re.fullmatch(DIRECTED, r["direction_in_pm"]):
        sys.exit(f"{n}: an exchange that is neither cited, nor directed by PM, nor among the uncited steps: {r['direction_in_pm']!r}")
    return forced, "∗11·2"


def older_readings(root):
    for r in table(root, AUDIT):
        # "citation not used" and "as in ∗n" in this column are not uses
        if not re.match(r"citations? not used|as in ", r["uncited"]):
            for k in cited_numbers(r["uncited"]):
                yield ("reading", r["number"], k, "audit-186", "", "", "used, not cited", r["uncited"])
    rest = table(root, REST22)
    how = {"T3": "tacit: carried through a quantifier", "T4": "left out, as PM announce"}
    for r in rest:
        steps = [("used, not cited", re.sub(r"for the printed \S+", "", r["uncited"]), r["uncited"])]
        steps += [(how[s[:2]], s, s) for s in r["tacit_steps"].split("; ") if s[:2] in how]
        for word, text, note in steps:
            for k in cited_numbers(text):
                yield ("reading", r["number"], k, "cc-142-rest", "", "", word, note)
    later = {r["number"] for r in rest}
    for path, col, how in (("handover/cc-126/ROUTE-CLASSES.csv", "uncited", "used, not cited"),
                           ("handover/cc-142/STAR-22-INVENTORY.csv", "used_not_cited", "used, not cited"),
                           ("handover/cc-142/STAR-22-INVENTORY.csv", "omitted_but_announced", "left out, as PM announce")):
        for r in table(root, path):
            if r["number"] not in later:
                for k in cited_numbers(r[col]):
                    yield ("reading", r["number"], k, path.split("/")[1], "", "", how, r[col])


# What the restricted calculus of CC-129 does not prove. The table of CC-134 says it; the
# statement of the Lean theorem it names must say the same.
AUDIT = "handover/audit-186/ROUTE-CLASSES.csv"
REST22 = "handover/cc-142-rest/STAR-22-REST-ROUTES.csv"
# Under the approved standard (CC-126, version 2): directories with ROUTE-CLASSES.csv, TACIT-STEPS.csv, T4-STEPS.csv.
AUDITED = ["handover/fidelity-standard", "handover/cc-142-audit", "handover/cc-167", "handover/star24", "handover/star25", "handover/star30", "handover/star31", "handover/star32", "handover/star33", "handover/star34", "handover/star35", "handover/star36", "handover/star37"]
STAR23 = "handover/cc-167"
STAR24 = "handover/star24"
STAR25 = "handover/star25"
OWN_PROOFS = ["handover/star30", "handover/star31", "handover/star32", "handover/star33", "handover/star34", "handover/star35", "handover/star36", "handover/star37"]
# Where PM print no reference at all: the page that sends the reader to another number, and its words.
ANALOGY = {"23": ("226", "precisely analogous", "22"), "25": ("241", "precisely as in", "24")}
CLASS_TABLES = ["handover/cc-126/ROUTE-CLASSES.csv", AUDIT, "handover/cc-142/STAR-22-ROUTES.csv", REST22] + [d + "/ROUTE-CLASSES.csv" for d in AUDITED]
RESTRICTED = "handover/cc-135/STAR-9-10-11-DEPENDENCIES.csv"
PRACTICE = "handover/cc-151"                                  # PR #212: ∗9·1 as the printed proofs use it
CALCULI_9 = "handover/cc-135-2/STAR-9-10-11-CALCULI.csv"      # PR #203: the same propositions in four calculi
VERDICTS = {  # words of the table -> (verdict, what the statement must mention, what it must not)
    "no": ("in Hist", {"Hist"}, {"Not", "Stage", "HistX"}),
    "yes; at (∃y).elementary suffices": ("∗9·1 at (∃y).elementary", {"Not", "Hist", "Stage"}, {"HistX"}),
    "yes; at (∃y).elementary does not suffice": ("∗9·1 at further quantified matrices", {"Not", "Stage"}, {"Hist", "HistX"})}
OUTSIDE = ("9.21", "9.22", "9.3", "9.31")       # the propositions of ∗9 that are not in Hist


def says(L, d):
    """The calculi of CC-129, and negation, in the statement of d as written."""
    return {k if isinstance(k, str) else k[0].split(".")[-1] for k in L.info[d]["ty"]} & {"Not", "Hist", "Stage", "HistX", "Hist911", "Prac"}


def second_table(root, L):
    """entry -> its row in the table of PR #203. A theorem f… must be about HistX, a theorem g… must deny Hist911."""
    out = {}
    for r in table(root, CALCULI_9):
        if r["part"] != "whole":
            continue
        first, *names = r["lean_verdicts"].split("; ")
        L.only("M2.SectionB.Hist." + first)
        said = {x[0]: says(L, L.only("M2.SectionB.Hist." + x)) for x in names}
        if ("g" in said) != (r["in_Hist911"] == "no") or not {"Not", "Hist911"} <= said.get("g", {"Not", "Hist911"}) \
                or "HistX" not in said.get("f", {"HistX"}) or "Not" in said.get("f", ()):
            sys.exit(f"{r['entry']}: the second table and its Lean theorems disagree")
        out[r["entry"]] = r
    return out


# Slips of the transcription, by the page notes of PR #195 and #218: what the page of 1910 has, and what stands in its place there.
# The slip stays in printed-citations.csv and in the graph, under its own name. Nothing is reckoned from it: see `as_printed`.
ON_THE_PAGE = {("22.59", "10.22"): "", ("22.61", "22.44"): "44.58", ("22.61", "22.58"): "44.58", ("24.42", "24.41"): "24.411",
               ("33.263", "10.28"): "", ("33.263", "10.27"): "",      # p. 265 has "∗10·28·27"; the transcription "∗10∗28∗27"
               ("34.2", "31.11"): "34.11"}                               # p. 270, third line
SLIPS = {(n, wrong) for (n, _), wrong in ON_THE_PAGE.items() if wrong}
SLIP = "in the transcription only, not in PM"
# Citations that PM corrected themselves in the errata of 1912 (Vol. II, "Additional errata to Volume I"; PR #225 has the list):
# (number, as corrected) -> as printed in 1910. The transcription's note says that the errata of all three volumes are worked in.
CORRECTED = {("5.11", "2.5"): "2.51", ("5.12", "2.51"): "2.52", ("31.16", "23.35"): "21.35", ("32.35", "32.3"): "32.2",
             ("33.16", "22.34"): "20.34", ("33.26", "23.34"): "21.34"}
# Where it has worked in only a part: ∗31·16 has ∗21·35 in the 2nd and 4th lines (p. 253, page image), PM correct both, and the
# transcription only the 2nd. The printed number stays in the index and in the graph under its own name, and nothing is reckoned from it.
SUPERSEDED = {("31.16", "21.35")}
PUT_RIGHT = "as printed, corrected by PM in 1912"
# A printed citation of a number that is not in PM, which their errata do not mention (p. 263, page image). The edge says so; no emendation is made here.
NOT_IN_PM = {("33.125", "32.123")}
# Weakest first: the precedence of CC-126, which Jack and Codex approved.
PRECEDENCE = ["UNRESOLVED", "ALTERNATIVE", "PARTIAL", "RECONSTRUCTED", "EXACT-ANALOGUE", "EXACT"]


def class_rows(root):
    """number -> what the class tables say of its route. A later table replaces an earlier one.
    Tables older than the approved standard have one class, "class", which was local."""
    out = {}
    for path in CLASS_TABLES:
        for r in table(root, path):
            local = r.get("local_class") or r.get("class")
            if local not in PRECEDENCE or (r.get("inherited_class") or local) not in [*PRECEDENCE, "none"]:
                sys.exit(f"{path}: {r['number']} has no class of CC-126")
            out[num(r["number"])] = dict(
                local=local, inherited=r.get("inherited_class") or "", omitted=r.get("inherited_class_with_omitted") or r.get("inherited_class") or "",
                before=r.get("class_before") or "", discharge=r.get("discharged_by_definition") or "", basis=r["basis"], standard=r.get("standard") or "as proposed",
                discharged={num(x) for x in cited_numbers(r.get("discharged_by_definition") or "")})
    return out


def inheritance(rows, local, more=()):
    """number -> (weakest local class behind it, who has it, numbers behind it with no class).
    Follows the numbers cited in first demonstrations and definitions, all the way back. A number
    without a class is reported and never counts as one. `more`: further pairs to follow, such as the
    references that PM say they leave out."""
    g = cited_by(rows)
    for a, b in more:
        g[a].add(b)
    out = {}
    for n in local:
        behind = back(g, n) - {n}
        have = [m for m in behind if m in local]
        low = min((PRECEDENCE.index(local[m]) for m in have), default=None)
        out[n] = ("none" if low is None else PRECEDENCE[low], [m for m in have if PRECEDENCE.index(local[m]) == low], [m for m in behind if m not in local])
    return out


# PM's citation of ∗32·12 and ∗32·121 in running text, for the hypothesis E!! of ∗37·6 ff. at the propositions that follow and print neither: "It will be observed that the hypothesis
# E!! R⃗“β or E!! R⃖“β is always verified, in virtue of ∗32·12·121. Hence the following applications of ∗37·6 ff.:" (p. 308, before ∗37·7). The coordinator's provisional reading (standard §4.9), which Codex supports.
# The index has the sentence as the end of ∗37·69. Which of the two each needs is the audit's (`P308-CITATIONS.csv`), and is compared with it. ·7 ·701 ·704 ·705 ·79 ·791 print theirs.
IN_THE_TEXT = ({"32.12": ["37.702", "37.706", "37.708", "37.71", "37.712"], "32.121": ["37.703", "37.707", "37.709", "37.711", "37.713"]}, "308")
BY_TEXT = "running text, before the entry"
REVIEWED_TEXT = {n: ("accepted", "Codex, review of ∗37, 3") for ns in IN_THE_TEXT[0].values() for n in ns}            # or "refused"; a number that is not here waits


def text_citations(root, judged, d="handover/star37"):
    """[number, reference, local class, class without the text, whether the class rests on it, verdict] for each citation of `IN_THE_TEXT`; the audit's own table must agree."""
    said = {num(r["number"]): r for r in table(root, d + "/P308-CITATIONS.csv")}
    mine = {n: c for c, ns in IN_THE_TEXT[0].items() for n in ns}
    if said.keys() != mine.keys():
        sys.exit(f"{d}/P308-CITATIONS.csv and IN_THE_TEXT have different routes: {sorted(said.keys() ^ mine.keys())}")
    rows = []
    for n in sorted(mine, key=order):
        r, local = said[n], judged[n]["local"]
        rests = local != r["class_without_it"]
        verdict, where = REVIEWED_TEXT.get(n, ("", ""))
        if num(cited_numbers(r["what_the_sentence_gives"])[0]) != mine[n] or r["class_with_the_sentence"] != local or (r["class_rests_on_it"] == "yes") != rests:
            sys.exit(f"{star(n)}: P308-CITATIONS.csv has another reference or class than the graph")
        if verdict not in ("", "accepted", "refused") or verdict == "refused" and rests:
            sys.exit(f"{star(n)}: its class rests on the text of p. {IN_THE_TEXT[1]}, and that was {verdict or 'not judged'}")
        rows.append([star(n), IN_THE_TEXT[1], star(mine[n]), local, r["class_without_it"], "yes" if rests else "no", f"{verdict}: {where}" if verdict else "not reviewed yet"])
    return rows


def as_printed(rows):
    """The citations of the transcription with its known slips put right from the page, and without a number that PM themselves replaced."""
    page = {r["entry"]: r["page"] for r in rows}
    return [r for r in rows if (r["entry"], r["citation"]) not in SLIPS | SUPERSEDED] + \
        [dict(entry=n, page=page[n], citation=c, family="", place="demonstration") for n, c in ON_THE_PAGE if n in page] + \
        [dict(entry=n, page=IN_THE_TEXT[1], citation=c, family="", place=BY_TEXT) for c, ns in IN_THE_TEXT[0].items() for n in ns if n in page]


# The four readings of "inherited" that the audits have, and a fifth that only the graph has. They are kept apart by name.
# Codex, second look at CC-190, 4.1: the first and the last had been given out for the same record.
READINGS = {
    "printed": ("inherited_class", "inherits"),
    "with_omitted": ("inherited_class_with_omitted", "inherits_with_omitted"),
    "substituted": ("inherited_class_substituted", "inherits_substituted"),
    "substituted_with_omitted": ("inherited_class_substituted_with_omitted", "inherits_substituted_with_omitted"),
    "combined": (None, None)}


def followed(root, dirs=None):
    """reading -> number -> the numbers it follows, from the tables of the audits alone. A route "has a model" where PM print
    no reference and send the reader to another number (∗23, ∗25: the tables with a column `citations_substituted`).
      printed: what PM cite; for a route with a model, the model and nothing else;
      with_omitted: the same, and what PM announce they leave out, each at the route that leaves it out. Again nothing but the
        model for a route with a model, so the omissions are those of the model;
      substituted: what PM cite, and for a route with a model the counterpart of each citation of the model;
      substituted_with_omitted: the same, and what PM announce they leave out, for a route with a model as carried over to it;
      combined: with_omitted, and for a route with a model also the omissions carried over to it. For impact analysis only."""
    dirs = AUDITED if dirs is None else dirs
    rows = {num(r["number"]): r for d in dirs for r in table(root, d + "/ROUTE-CLASSES.csv")}
    left = defaultdict(set)
    for e in readings(root, dirs):
        if e[6].startswith("left out"):
            left[num(e[1])].add(num(e[2]))
    model = {n for n, r in rows.items() if "citations_substituted" in r}
    say = lambda *ts: {num(k) for t in ts for k in cited_numbers(t)}
    g = {"printed": {n: say(r["printed_citations"], "" if n in model else r["discharged_by_definition"]) for n, r in rows.items()},
         "substituted": {n: say(r["citations_substituted"] if n in model else r["printed_citations"], r["discharged_by_definition"]) for n, r in rows.items()}}
    g["with_omitted"] = {n: ks if n in model else ks | left[n] for n, ks in g["printed"].items()}
    g["substituted_with_omitted"] = {n: ks | left[n] for n, ks in g["substituted"].items()}
    g["combined"] = {n: ks | left[n] for n, ks in g["printed"].items()}
    return rows, g


def apart(root, dirs=None):
    """number -> reading -> (weakest class behind it, the routes that have it, the PARTIAL routes behind it)."""
    rows, g = followed(root, dirs)
    out = {}
    for n in rows:
        out[n] = {}
        for name in READINGS:
            have = [k for k in back(g[name], n) - {n} if k in rows]
            low = min((PRECEDENCE.index(rows[k]["local_class"]) for k in have), default=None)
            out[n][name] = ("none" if low is None else PRECEDENCE[low], {k for k in have if PRECEDENCE.index(rows[k]["local_class"]) == low},
                            {k for k in have if rows[k]["local_class"] == "PARTIAL"})
    return rows, out


def check_inherited(rows, out):
    """Every inherited class of the audits, and the routes named as deciding it, against the same reading worked out again.
    Returns (number, reading) wherever class or sources differ. A list may be missing only where the class is EXACT or none.
    The column names what decides the class, so it can hold EXACT routes."""
    bad = []
    for n, r in rows.items():
        for name, (cls, who) in READINGS.items():
            if cls is None or cls not in r:
                continue
            says, decide, _ = out[n][name]
            named = {num(k) for k in cited_numbers(r[who])}
            if says != r[cls] or named != decide and (named or says not in ("none", "EXACT")):
                bad.append((n, name))
    return bad


def stands_behind(L, lemma, results):
    """Whether `lemma`, a name in M3, is a theorem that one of the results uses, itself or through others. It says nothing about what the lemma proves."""
    return any(k[0] == "M3." + lemma and L.info[k]["kind"] == "theorem" for k in reached(L, results))


def reached(L, results):
    """The declarations of the graph that `results` use, themselves or through others, and `results`."""
    seen, todo = set(), list(results)
    while todo:
        k = todo.pop()
        if k in seen or k not in L.info:
            continue
        seen.add(k)
        todo += L.info[k]["val"]
    return seen


def whole_proofs(L, names):
    """Of the results listed for one number, those that no other of them uses. A table lists the steps of a proof beside the proof, and that a step does without a reference says nothing of the whole:
    ∗36·33 would seem to need none of what is behind it, since the lemma that joins its two equations doesn't.
    This goes by use alone. A complete proof that another complete proof uses is left out as well, so that "every Lean proof uses it" may be said too often; and a helper that no listed result uses is
    kept. The tables would have to name the complete proofs to settle it (Codex, second look at ∗36, 2.3)."""
    if len(names) < 2:
        return names
    used = lambda d: {k[0] for k in reached(L, {i for k in L.info if k[0] == d for i in L.info[k]["val"]})}
    return [d for d in names if not any(d in used(e) for e in names if e != d)] or names


def check_sources(rows, g, out):
    """Where the readings name different routes behind a number, each difference must come from a route with a model that the number goes back to, and from
    what that route is given in the one reading and not in the other: the omissions carried over to it (`with_omitted` and `combined`), or the counterparts in
    place of its model (the printed readings and the substituted ones). Returns (number, reading, reading) where a set is not what this accounts for.
    Codex, review of ∗31, 5. The deciding routes are compared too, and not only the PARTIAL ones."""
    bad = []
    for one, two in (("with_omitted", "combined"), ("printed", "substituted"), ("with_omitted", "substituted_with_omitted")):
        differ = {m for m in rows if g[one][m] != g[two][m]}
        if any("citations_substituted" not in rows[m] for m in differ):
            bad += [(m, one, two) for m in differ if "citations_substituted" not in rows[m]]
        for n in rows:
            # what is behind n without passing through such a route, and then what each of them brings in by either reading
            stop = {m: set() if m in differ else ks for m, ks in g[one].items()}
            plain = back(stop, n)
            sets = []
            for name in (one, two):
                have = {k for m in plain & differ for k in back(g[name], m)} | plain
                have = {k for k in have - {n} if k in rows}
                low = min((PRECEDENCE.index(rows[k]["local_class"]) for k in have), default=None)
                sets.append(("none" if low is None else PRECEDENCE[low], {k for k in have if PRECEDENCE.index(rows[k]["local_class"]) == low}, {k for k in have if rows[k]["local_class"] == "PARTIAL"}))
            if sets != [out[n][one], out[n][two]] or not plain & differ and out[n][one] != out[n][two]:
                bad.append((n, one, two))
    return bad


def check_columns(root, dirs=None):
    """The inherited fields that an audit must have, whether or not it has them. (directory, table, column) for each that is missing.
    All need the first pair; an audit with a table of left-out steps the pair with omitted references; ∗23 and ∗25, whose proofs
    PM leave to a model, all four pairs and the substituted citations. An audit that gives a substituted field in either table, and every
    audit from ∗30 on, has undertaken all four pairs. A separate table must repeat every field that the other has."""
    bad = []
    for d in AUDITED if dirs is None else dirs:
        rows = table(root, d + "/ROUTE-CLASSES.csv")
        model = any(num(r["number"]).split(".")[0] in ANALOGY for r in rows) or "citations_substituted" in rows[0]
        own = (root / d / "INHERITED-FIDELITY.csv").exists() and table(root, d + "/INHERITED-FIDELITY.csv")
        full = model or any(int(num(r["number"]).split(".")[0]) >= 30 for r in rows) or any("substituted" in c and "inherit" in c for c in {**rows[0], **(own[0] if own else {})})
        pairs = ["printed"] + ["with_omitted"] * (full or (root / d / "T4-STEPS.csv").exists()) + ["substituted", "substituted_with_omitted"] * full
        need = [c for p in pairs for c in READINGS[p]] + ["citations_substituted"] * model
        bad += [(d, "ROUTE-CLASSES.csv", c) for c in need if c not in rows[0]]
        if any(int(num(r["number"]).split(".")[0]) >= 30 for r in rows) and "citations_as_printed" not in rows[0]:
            bad.append((d, "ROUTE-CLASSES.csv", "citations_as_printed"))
        if any(int(num(r["number"]).split(".")[0]) >= 33 for r in rows):
            bad += [(d, "ROUTE-CLASSES.csv", "uncited_numbers")] * ("uncited_numbers" not in rows[0])
            bad += [(d, "CONCORDANCE.csv", "printed_here")] * ((root / d / "CONCORDANCE.csv").exists() and "printed_here" not in table(root, d + "/CONCORDANCE.csv")[0])
        if own:
            bad += [(d, "INHERITED-FIDELITY.csv", c) for c in {**dict.fromkeys(need), **dict.fromkeys(rows[0])} if "inherit" in c and c not in own[0]]
    return bad


def check_copies(root, rows):
    """An inherited class that a table of its own repeats (`INHERITED-FIDELITY.csv`) must be that of ROUTE-CLASSES.csv, field by field."""
    bad = []
    for d in AUDITED:
        if (root / d / "INHERITED-FIDELITY.csv").exists():
            copy = {num(r["number"]): r for r in table(root, d + "/INHERITED-FIDELITY.csv")}
            mine = {num(r["number"]) for r in table(root, d + "/ROUTE-CLASSES.csv")}
            bad += [(n, "in one table only") for n in mine ^ set(copy)]
            bad += [(n, c) for n in mine & set(copy) for c in copy[n] if "inherit" in c and copy[n][c] != rows[n][c]]
    return bad


def steps(root):
    """Every step that the audits record as tacit (T3) or left out (T4, T4.1), one item for each number that it rests on.
    Read from the tables without `readings`, so that the two can be compared."""
    out = []
    for d in AUDITED:
        for name in ("TACIT-STEPS", "T4-STEPS"):
            if not (root / d / (name + ".csv")).exists():
                continue
            for r in table(root, f"{d}/{name}.csv"):
                if name == "TACIT-STEPS":
                    text, rule = r["pm_rule"] if r.get("pm_rule") else r["pm_rule_two_variables"], r["rules"]
                    whose = "Lean only" if (r.get("asked_by") or "PM").startswith("ours") else "PM"
                else:
                    text, whose = r["derivation"], "PM"
                    rule = "T4.1" if "T4.1" in (r["kind"] if "kind" in r else r["rule"]) else "T4"
                section, seen = None, []
                for a, b in re.findall(r"∗(\d+)|·(\d+)", text):
                    section = a or section
                    if b and f"∗{section}·{b}" not in seen:
                        seen.append(f"∗{section}·{b}")
                out += [(r["number"], k, rule, whose, r["lean_lemma"]) for k in seen]
    return Counter(out)


def steps_in(edges):
    """The same count from the edges of the graph, as edges.csv has them."""
    out = Counter()
    for layer, source, target, _, _, through, how, note in edges:
        if layer == "reading" and (how in ("tacit (T3)", LEAN_ONLY) or how.startswith("left out, as PM announce (")):
            rule = note.split(": ", 1)[0] if not how.startswith("left out") else re.search(r"\((T4(?:\.1)?)\)$", how)[1]
            out[source, target, rule, "Lean only" if how == LEAN_ONLY else "PM", through] += 1
    return out


def cited_by(rows):
    """Second demonstrations are left out: in ∗10 they belong to the alternative method. So are names such as *Syll*."""
    g = defaultdict(set)
    for r in rows:
        if r["place"] in ("demonstration", "definition", BY_TEXT) and "." in r["citation"]:
            g[r["entry"]].add(r["citation"])
    return g


def back(g, n):
    seen, todo = {n}, [n]
    while todo:
        new = g.get(todo.pop(), set()) - seen
        seen |= new
        todo += new
    return seen


def printed_routes(rows):
    """number -> which of OUTSIDE its printed proof goes back to, itself included."""
    g = cited_by(rows)
    return {n: back(g, n) & set(OUTSIDE) for n in g}


def third_table(root, L):
    """entry -> its row in the table of PR #212, for `Prac`. A theorem p… must be about Prac, a theorem n… must deny it.
    A row without either is in HistX, which is contained in Prac."""
    out = {}
    for r in table(root, PRACTICE + "/STAR-9-10-11-RECONSTRUCTIONS.csv"):
        if r["part"] != "whole":
            continue
        said = {x[0]: says(L, L.only("M2.SectionB.Hist." + x)) for x in r["lean_verdicts"].split("; ")}
        good = {"yes": "Prac" in said["p"] and "Not" not in said["p"] if "p" in said else r["in_HistX"] == "yes",
                "no": {"Not", "Prac"} <= said.get("n", set())}[r["in_Prac"]]
        if not good or {"p", "n"} <= set(said):
            sys.exit(f"{r['entry']}: the table of PR #212 and its Lean theorem disagree")
        out[r["entry"]] = r
    return out


def instances(root):
    """Where the printed proofs apply ∗9·1 or ∗9·11, and to what kind of function (CC-153): a reading of the text."""
    for r in table(root, "handover/cc-177/STAR-9-1-USES-CORRECTED.csv"):      # PR #221; the table of PR #212 has no row for ∗11·53
        yield ("instance", r["proposition"], "∗9·11" if r["cited"] == "∗9·11" else "∗9·1", r["kind"], "", "" if r["cited"] in ("∗9·1", "∗9·11") else r["cited"], r["class"],
               f"p. {r['page']}, {r['line']}: {r['function']}" + (f" | {r['note']}" if r["note"] else ""))


def strength(root, L, reached):
    """One row for each proposition of the table of CC-134, checked against Lean."""
    out, second, third = [], second_table(root, L), third_table(root, L)
    for r in table(root, RESTRICTED):
        if r["needs_generalized_9_1"] == "—":
            continue
        verdict, must, never = VERDICTS[r["needs_generalized_9_1"]]
        names = re.split(r";\s*", r["lean_verdicts"])
        d = L.only("M2.SectionB.Hist." + names[0])
        if not must <= says(L, d) or never & says(L, d) or L.info[d]["kind"] != "theorem":
            sys.exit(f"{r['entry']}: the table says {verdict}, {d[0]} says {sorted(says(L, d))}")
        two = second.get(r["entry"])
        if not two or ((two["in_Hist"] == "yes"), (two["in_Stage"] == "yes")) != ((verdict == "in Hist"), "further" not in verdict):
            sys.exit(f"{r['entry']}: the tables of PR #196 and PR #203 disagree")
        prac = third.get(r["entry"])
        if not prac or any(prac[c] != two[c] for c in ("in_Hist", "in_HistX", "in_Stage")):
            sys.exit(f"{r['entry']}: the tables of PR #203 and PR #212 disagree")
        for x in names[1:]:                      # the other results named: they must exist
            L.only("M2.SectionB.Hist." + x)
        n = num(r["entry"])
        out.append([r["entry"], verdict, d[0], {"yes": "yes", "no": "no"}.get(r["scope_definitions_alone_suffice"], ""),
                    r["in_XTrace_at_quantified_letters"], " ".join(star(m) for m in sorted(reached.get(n.rstrip("ab"), ()), key=order)) or "none", r["printed_route_reaches"],
                    two["in_HistX"], two["in_Hist911"], two["repetitions_of_9_at_least"], prac["in_Prac"], prac["letters_of_the_Prac_verdict"]])
    return out


# ---------------------------------------------------------------- the graph

def build(root, raw):
    L = Lean(raw)
    E = Entries(root, L)
    ax = L.axioms()
    numbers_of = defaultdict(set)
    for n, ds in E.results.items():
        for d in ds:
            numbers_of[d].add(n)
    for pred in L.preds.values():
        for c, ns in RULES.items():
            k = (f"{pred[0]}.{c}", pred[1])
            if k in L.info:
                numbers_of[k] |= set(ns.split())
    complete = {L.only(n) for n in COMPLETENESS}
    premisses = {L.only(n): (n, t) for n, t in PREMISSES.items()}
    register = defaultdict(set)
    reg = {r["id"]: r for r in table(root, "handover/cc-120/ASSUMPTION-REGISTER.csv")}
    for i, r in reg.items():
        for t in re.split(r"[;,]\s*", r["lean_declarations"]):
            t = t.strip()
            if re.fullmatch(r"[A-Za-z][\w.']*", t):
                for k in ((f"M3.{t}", m) for m in L.owners.get("M3." + t, [])):
                    if i != "A36":
                        register[k].add(i)

    unknown = sorted(k[0] for k in L.info if L.info[k]["kind"] == "inductive" and not L.made(k) and L.is_calculus(k) and k[0] not in CALCULI)

    def walk(d, n):
        """Numbered results that the proof of d uses, and the shortest way to each."""
        found, stop, dist, todo = {}, set(), {d: 0}, deque([d])
        while todo:
            k = todo.popleft()
            for u in L.uses(k, "val"):
                if u in dist:
                    continue
                dist[u] = dist[k] + 1
                if u in complete:
                    stop.add("completeness")
                elif n not in numbers_of.get(u, ()) and numbers_of.get(u):
                    found[u] = dist[u]
                elif n in numbers_of.get(u, ()) and L.info[u]["kind"] == "theorem":
                    todo.append(u)          # another result for n itself: look behind it
                elif L.transfers(u):
                    stop.add("transfer")
                elif L.info[u]["kind"] in ("theorem", "def"):
                    todo.append(u)
        return found, stop

    decls, edges = [], []
    stated = defaultdict(set)                       # number -> numbers stated as premisses
    stands = {L.only(k): v.split() for k, v in PREMISS_FOR.items()}
    reach = defaultdict(lambda: defaultdict(set))   # number -> target -> roles
    for n in sorted(E.kind, key=order):
        for d, role in sorted(E.results[n].items()):
            c = L.info[d]
            st = L.statement(d)
            calc = sorted(p for p, k in L.preds.items() if k in st)
            for k in st:
                if k[0] in unknown:
                    sys.exit(f"{star(n)}: {d[0]} is stated for {k[0]}; put it in CALCULI")
            found, stop = ({}, set()) if c["kind"] != "theorem" else walk(d, n)
            targets = defaultdict(list)
            for u, far in found.items():
                ns = numbers_of[u] - {n}
                same = {m for m in ns if m.split(".")[0] == n.split(".")[0]}
                for m in same or ns:
                    targets[m].append((far, u[0], len(same or ns)))
            for m, ways in targets.items():
                far, via, shared = min(ways)
                reach[n][m].add(role)
                note = [] if shared == 1 else [f"one of {shared} numbers for this result"]
                if d[0].split(".")[-1] in STAR13:
                    note.append("this theorem states several numbers together")
                if E.kind.get(m) == "definition":
                    note.append("definition")
                elif via.rsplit(".", 1)[0] in {q for q, _ in L.preds.values()}:
                    note.append("rule of the calculus")
                if order(m) > order(n):
                    note.append("a later number")
                edges.append(("lean", star(n), star(m), role, d[0], via, "direct" if far == 1 else "through unnumbered lemmas", "; ".join(note)))
            for k in sorted(st & set(premisses)):
                nm, text = premisses[k]
                edges.append(("assumption", star(n), "premiss: " + text, role, d[0], nm, "in the statement", ""))
            if c["kind"] == "theorem":
                stated[n] |= {m for k in st & set(stands) for m in stands[k]}
            for i in sorted({i for k in st for i in register.get(k, ())}):
                edges.append(("assumption", star(n), i, role, d[0], reg[i]["assumption"], "in the statement", reg[i]["kind"]))
            if ax[d]:
                edges.append(("assumption", star(n), "A36", role, d[0], reg["A36"]["assumption"], ", ".join(sorted(ax[d])), reg["A36"]["kind"]))
            for p in calc:
                if CALCULI[p][0] in ("ext", "broad"):
                    edges.append(("extension", star(n), p, role, d[0], CALCULI[p][1], "in the statement", CALCULI[p][0]))
            for i in sorted({i for k in st for i in register.get(k, ())}):
                if reg[i]["kind"] == "Experimental extension":
                    edges.append(("extension", star(n), i, role, d[0], reg[i]["assumption"], "in the statement", "ext"))
            decls.append([star(n), d[0], d[1], role, c["kind"], " ".join(calc), " ".join(sorted(ax[d])) or "none", " ".join(sorted(stop)),
                          " ".join(star(m) for m in sorted(targets, key=order))])

    def world(d):  # M2 and M3 are separate object languages; a theorem of one is no premiss in the other
        return d[1].split(".")[1] if d[1].startswith("Research.") else "Section A"

    judged = class_rows(root)
    if wrong := check_columns(root):
        sys.exit("missing in the audits: " + ", ".join(" ".join(w) for w in wrong))
    rows, inherits = apart(root)
    if wrong := check_inherited(rows, inherits) + check_copies(root, rows):
        sys.exit("inherited classes or their sources are wrong at " + ", ".join(f"{star(n)} ({what})" for n, what in wrong))
    if wrong := check_sources(rows, followed(root)[1], inherits):
        sys.exit("the readings differ, and no route with a model accounts for it: " + ", ".join(f"{star(n)} ({a}, {b})" for n, a, b in wrong))
    transcribed, status = table(HERE, "printed-citations.csv"), []
    if missing := (SLIPS | SUPERSEDED) - {(r["entry"], r["citation"]) for r in transcribed}:
        sys.exit(f"not in the transcription: {missing}")
    edges += [("printed", star(r["entry"]), star(r["citation"]), SLIP, "", "", f"p. {r['page']}", "the page has " + " ".join(star(c) for (n, c), w in ON_THE_PAGE.items() if (n, w) == (r["entry"], r["citation"])))
              for r in transcribed if (r["entry"], r["citation"]) in SLIPS]
    edges += [("printed", star(r["entry"]), star(r["citation"]), PUT_RIGHT, "", "", f"p. {r['page']}", "PM's errata of 1912 have " + " ".join(star(c) for (n, c), w in CORRECTED.items() if (n, w) == (r["entry"], r["citation"])))
              for r in transcribed if (r["entry"], r["citation"]) in SUPERSEDED]
    if wrong := audited_citations(root, transcribed):
        sys.exit("printed citations of an audit and of the index differ: " + "; ".join(f"{star(n)} in {d}, only there {sorted(a)}, only in the index {sorted(b)}" for n, d, a, b in wrong))
    cites = as_printed(transcribed)
    for r in cites:
        n, c = r["entry"], r["citation"]
        if not c or n not in E.kind:
            continue
        edges.append(("printed", star(n), star(c) if "." in c else c, r["place"], "", "", f"p. {r['page']}", " ".join(star(x) for x in r["family"].split()) or (f"as corrected in PM's errata of 1912; {star(CORRECTED[n, c])} is printed" if (n, c) in CORRECTED else "") or ("read from the page; the transcription has " + (star(ON_THE_PAGE[n, c]) if ON_THE_PAGE[n, c] else "no such number") if (n, c) in ON_THE_PAGE else "") or (f"as printed; PM have no {star(c)}, and their errata do not mention it" if (n, c) in NOT_IN_PM else "")))
        members = r["family"].split() or [c]
        got = set().union(*(reach[n][m] for m in members))
        roles = set(E.results[n].values())
        mine = set(E.results[n])
        if E.kind[n] != "proposition":
            s = "nothing to prove: definition or primitive"
        elif not roles - {"definition", "rule"}:
            s = "no Lean proof"
        elif n in judged and judged[n]["discharged"] & set(members):
            s = "discharged by definition (T2)" + ("; a Lean proof names it all the same" if got else "")
        elif "printed route" in got:
            s = "used on the printed route"
        elif got:
            s = "used in a proof"
        elif stated[n] & set(members):
            s = "stated in the theorem, as a premiss"
        elif any(mine & set(E.results[m]) for m in members if m in E.results):
            s = "one Lean theorem serves both"
        elif all(E.kind.get(m) == "definition" for m in members):
            s = "definition: written out"
        elif all(int(m.split(".")[0]) <= 5 for m in members):
            s = "propositional step, not under its number"
        elif not any(E.results.get(m) for m in members):
            s = "cited entry has no Lean result"
        elif not {world(d) for m in members for d in E.results.get(m, ())} & {world(d) for d in mine}:
            s = "cited entry formalized only in the other calculus"
        else:
            s = "not used under its number"
        status.append([star(n), star(c) if "." in c else c, r["place"], s])

    edges += readings(root)
    edges += instances(root)
    for e in edges:
        if e[0] == "reading" and e[6].startswith("left out") and not permits(num(e[1]), num(e[2]), e[7]):
            sys.exit(f"{e[1]} leaves out {e[2]}, and no notice that is applied there permits it: {e[7]}")
        if e[0] == "reading" and evidence(e[7]).keys() - {"lemma"} and not stands_behind(L, evidence(e[7]).get("lemma", ""), E.results[num(e[1])]):
            sys.exit(f"{e[1]} leaves out {e[2]}: the lemma of the record is no theorem that a Lean proof of {e[1]} uses")
        if e[0] == "reading" and evidence(e[7]).keys() == {"lemma"} and not any(k[0] == "M3." + evidence(e[7])["lemma"] and x["kind"] == "theorem" for k, x in L.info.items()):     # p. 291: a witness, which the proof itself has no need of
            sys.exit(f"{e[1]} leaves out {e[2]}: no theorem has the name of the witness")
    if wrong := not_carried([(num(e[1]), num(e[2]), e[7]) for e in edges if e[0] == "reading" and e[6].startswith("left out")]):
        sys.exit("left out in ∗23 or ∗25 and not in the model: " + ", ".join(f"{star(n)} {star(k)}" for n, k in wrong))
    asks, has = steps(root), steps_in(set(edges))
    if asks != has:
        show = lambda c: "; ".join(" ".join(k) + f" ({m})" for k, m in list(c.items())[:10]) or "none"
        sys.exit(f"steps of the audits and edges differ. Without an edge: {show(asks - has)}. Without a step: {show(has - asks)}")
    reached = printed_routes(cites)
    strong = strength(root, L, reached)
    edges += [("strength", r[0].rstrip("ab"), r[1], "elementary letters", r[2], "", "not derivable in Hist: proved in Lean",
               "wider scope definitions suffice instead" if r[3] == "yes" else "") for r in strong if r[1] != "in Hist"]
    nodes = []
    for n in sorted(E.kind, key=order):
        ds = E.results[n]
        calc = set().union(*(set(x[5].split()) for x in decls if x[0] == star(n)))
        classes = {CALCULI[p][0] for p in calc}
        nodes.append([star(n), n.split(".")[0], E.kind[n], E.page.get(n, ""), E.route.get(n, ""), E.fidelity.get(n, ""), len(ds),
                      sum(v == "printed route" for v in ds.values()), " ".join(sorted(calc)), " ".join(sorted(classes))])
    local = {n: c["local"] for n, c in judged.items()}
    named = {num(r["number"]): {num(k) for k in cited_numbers(r["printed_citations"])} for d in AUDITED for r in table(root, d + "/ROUTE-CLASSES.csv")}
    also = models_in_the_text(cites, judged, named)
    text_refs, unclassified = prose_references(cites, judged, {num(r["number"]): {num(k) for k in cited_numbers(r["printed_citations"] + " " + r["discharged_by_definition"])}
                                                               for d in AUDITED for r in table(root, d + "/ROUTE-CLASSES.csv")})
    if unclassified:
        sys.exit("running text at " + "; ".join(f"{star(n)}: {star(k) if '.' in k else k}" for n, k in unclassified) + ": the audit does not name it and it is not in REMARKS, or the text no longer has it")
    edges += [("printed", star(n), star(m), "general analogy", "", "", "p. " + ANALOGY[n.split(".")[0]][0],
               'PM print no reference: the proofs are "{1}" {2}∗{3}'.format(*ANALOGY[n.split(".")[0]][:2], "to those of " if n.startswith("23.") else "", ANALOGY[n.split(".")[0]][2])) for n, m in E.model.items()]
    also += list(E.model.items())                # ∗23 and ∗25 have no reference of their own (pp. 226, 241)
    kin = inheritance(cites, local, also)
    # a route with a model has the omissions of its model here, and not those carried over to it: see `followed`
    left_out = inheritance(cites, local, also + [(num(e[1]), num(e[2])) for e in edges if e[0] == "reading" and e[6].startswith("left out") and num(e[1]) not in E.model])
    omitted = defaultdict(set)
    for e in edges:
        if e[0] == "reading" and e[6].startswith("left out"):
            omitted[num(e[1])].add(num(e[2]))
    follow = cited_by(cites)
    for a, b in also:
        follow[a].add(b)
    why, uncited = {}, {}
    for d in AUDITED:                            # what the audits name as printed, where the index has only running text
        for r in table(root, d + "/ROUTE-CLASSES.csv"):
            n = num(r["number"])
            follow[n] |= {num(k) for k in cited_numbers(r["printed_citations"] + " " + r["discharged_by_definition"])}
            ks, rest = uncited_in(r)
            uncited[n] = ({star(k) for k in ks}, rest, r["uncited"])
            why[n] = "; ".join(x for x in (r["uncited"] and (r["uncited"] if "not used" in r["uncited"] or r["uncited"].startswith("as in") else "not cited: " + r["uncited"]),
                                          r["exchanges"] and "exchange: " + r["exchanges"], r["emendations"]) if x) or r["reason"]
    impact = assessment(judged, follow, omitted, E.kind, E.page, why, uncited, E.route, order, star)
    read = defaultdict(set)
    for e in edges:
        if e[0] == "reading" and e[2].startswith("∗") and not e[6].startswith(("left out", "in Lean only", "conjectured")):
            read[num(e[1])].add(num(e[2]))
    figures = inherited_page(judged, follow, omitted, read, order, star, rows, inherits, {num(r[1]) for r in notice_routes(edges, judged) if r[5] == "not reviewed yet"} | {num(r[0]) for r in text_citations(root, judged) if r[5:] == ["yes", "not reviewed yet"]})
    owned, uses = defaultdict(list), defaultdict(set)      # the Lean proofs of each number, and what each uses
    for x in decls:
        if x[4] == "theorem":
            owned[num(x[0])].append(x[1])
    for e in edges:
        if e[0] == "lean":
            uses[e[4]].add(e[5])
    kept = [[star(n), rows[n]["local_class"]] + [x for name in READINGS for x in (
        inherits[n][name][0], " ".join(star(k) for k in sorted(inherits[n][name][1], key=order)) if inherits[n][name][0] not in ("none", "EXACT") else "",
        " ".join(star(k) for k in sorted(inherits[n][name][2], key=order)))] for n in sorted(rows, key=order)]
    asked_for = [[*k, c] for k, c in sorted(asks.items(), key=lambda x: (order(num(x[0][0])), order(num(x[0][1])), x[0][2:]))]
    turns = sensitivity(judged, follow, omitted, E.kind, owned, uses, order, star, {n: whole_proofs(L, ds) for n, ds in owned.items()})
    prop = lambda ms: [m for m in sorted(ms, key=order) if E.kind.get(m) == "proposition"]
    fidelity = [[star(n), c["local"], c["inherited"], c["omitted"], c["basis"], c["standard"], c["before"], c["discharge"], kin[n][0], left_out[n][0],
                 " ".join(star(m) for m in sorted(kin[n][1], key=order)) if kin[n][0] not in ("none", "EXACT") else "",
                 " ".join(star(m) for m in prop(kin[n][2]) if order(m)[0] >= 14), sum(order(m)[0] < 14 for m in prop(kin[n][2]))]
                for n, c in sorted(judged.items(), key=lambda x: order(x[0]))]
    return L, E, ax, nodes, decls, edges, status, unknown, strong, reached, fidelity, impact, turns, figures, kept, asked_for, text_refs, notice_routes(edges, judged), text_citations(root, judged)


# ---------------------------------------------------------------- checks

def check_axioms(root, L, ax):
    """Every record in handover/*/VERIFIED-DECLARATIONS.csv that names a file."""
    n, bad = 0, []
    for path in sorted(glob.glob(str(root / "handover" / "*" / "VERIFIED-DECLARATIONS.csv"))):
        rows = table(root, path)
        if "axioms" not in rows[0] or "file" not in rows[0] or "commit" in rows[0]:
            continue        # records of the CL programme, on commits of other branches
        for r in rows:
            k = (r["declaration"], r["file"][:-5].replace("/", "."))
            if k not in L.info:
                bad.append(f"{k}: recorded, not found")
                continue
            n += 1
            want = set() if r["axioms"] == "none" else set(r["axioms"].split(", "))
            if want != ax[k]:
                bad.append(f"{k[0]}: recorded {sorted(want)}, computed {sorted(ax[k])}")
    if bad:
        sys.exit("\n".join(bad[:20]))
    return n


def cross_check(root):
    """The hand-made citation columns against the index of the transcription."""
    mine = defaultdict(set)
    for r in table(HERE, "printed-citations.csv"):
        if r["citation"]:
            mine[r["entry"]].add(r["citation"])
    names = {r["citation"]: set(r["family"].split()) for r in table(HERE, "printed-citations.csv") if r["family"]}
    out = []
    for path, a, b in (("handover/cc-012/STAR-10-LEDGER.csv", "entry", "printed_citations"), ("handover/cc-027/STAR-11-LEDGER.csv", "entry", "printed_citations"),
                       ("handover/cc-120/HISTORICAL-DEPENDENCIES.csv", "number", "printed_citations"), ("handover/cc-116/STAR-20-21-ROUTES.csv", "number", "printed_citations"),
                       ("handover/cc-142/STAR-22-INVENTORY.csv", "number", "printed_citations")):
        if not (root / path).exists():
            continue
        for r in table(root, path):
            n, text = num(r[a]), r[b]
            hand = {f"{m[1]}.{k}" for m in re.finditer(r"∗(\d+)((?:·\d+)+)", text) for k in re.findall(r"\d+", m[2])}
            hand |= {w for w in names if re.search(rf"\b{w}\b", text)}
            seen = mine.get(n, set())
            only = {x for x in hand - seen - {n}}
            more = {x for x in seen - hand}
            if only or more:
                out.append([star(n), Path(path).parent.name + "/" + Path(path).name, " ".join(star(x) if "." in x else x for x in sorted(only)), " ".join(star(x) if "." in x else x for x in sorted(more))])
    return out


# Where an audit and the index differ in the numbers that a printed proof cites, and why. (number: only in the audit, only in the index)
KNOWN_DIFFERENCES = {
    "14.111": ("", "14.03 14.04"),                     # definitions, which the audit has as T2
    "20.631": ("20.01 10.121 20.151", ""), "20.632": ("20.01 10.122", ""), "20.633": ("11.07", ""),      # PM name them in the sentence
    "20.701": ("", "12.1"),                            # "∗12·11 for ∗12·1": the one that is replaced
    "22.391": ("22.39", ""), "22.392": ("22.39", ""),  # "similar proof"
    "22.621": ("22.62", ""), "22.69": ("22.68", ""),   # the proof is "as in" that number
    "31.14": ("23.02", ""), "31.16": ("23.04", ""),    # a definition that the audit names and PM do not
    "31.15": ("31.14 23.03", ""), "31.22": ("31.21", ""), "31.24": ("31.23", ""),      # "similar proof": the one before it
    "32.15": ("32.14", ""), "32.241": ("32.24", ""),   # the same
    # ∗33: nothing is printed at thirteen numbers. At twelve of them (∗33·101 to ·152, ·61 and ·62, without ·103) the audit takes the model from the note of p. 262,
    # which is about ᗡ and C and not about F; definitions of ᗡ, C and F that the audit names; "similar proof" and "proof as in" otherwise
    "33.101": ("33.1 33.02", ""), "33.102": ("33.1 33.03", ""),
    **{f"33.{a}": (f"33.{b}", "") for a, b in (("111", "11"), ("112", "11"), ("121", "12"), ("122", "12"), ("131", "13"), ("132", "13"), ("151", "15"), ("152", "15"),
                                             ("61", "6"), ("62", "6"), ("182", "181"), ("21", "2"), ("251", "25"), ("252", "25"), ("261", "26"), ("264", "263"), ("271", "27"), ("41", "4"))},
    **{f"34.{a}": (f"34.{b}", "") for a, b in (("203", "202"), ("24", "23"), ("26", "25"), ("28", "27"), ("703", "702"))},      # "similar proof" and "proof as in"
    **{f"35.{a}": (f"35.{b}", "") for a, b in (("452", "451"), ("453", "451"), ("454", "451"), ("461", "46"), ("462", "46"), ("481", "48"), ("672", "671"), ("86", "85"), ("882", "881"))},
    # ∗37: "Similar proof" with no number. That the model is the demonstration next before is the audit's reading of the page
    **{f"37.{a}": (f"37.{b}", "") for a, b in (("201", "2"), ("211", "21"), ("221", "22"), ("301", "3"), ("311", "31"), ("401", "4"), ("502", "501"), ("52", "51"))},
    **{f"32.3{i}": ("32.3", "") for i in range(1, 6)}}  # the note below them, as PM corrected it: see IN_A_NOTE

# Names that PM print and the list by lines of ∗24 (#218) leaves out. They are propositional and stand there under T1. No class turns on them.
NAMES_NOT_LISTED = {"24.52": {"Transp"}, "24.54": {"Transp"}, "24.55": {"Transp"}, "24.57": {"Transp", "Exp"}, "24.571": {"Imp"}}

# Names that PM print and "citations_as_printed" of an audit leaves out. None now: ∗30 lacked three, at ∗30·341 ·36 ·37, until 30 December 2026.
NAMES_NOT_IN_FULL = {}

# Where PM name the model in a note below and not at the proposition. "The proofs of the above propositions are similar to that of ∗32·2" (p. 259, page image)
# stands after ∗32·35, and PM's errata of 1912 have ∗32·3. The index has the note as running text at ∗32·35; the audit's full list has the printed number.
IN_A_NOTE = {f"32.3{i}": {"32.2"} for i in range(1, 6)}


# Numbers in PM's running text that are neither a model nor a reference of the proof, each read by itself. (number, reference): what PM say there.
REMARKS = {
    ("14.112", "14.03"): "p. 184, transcription: \"we assume the convention explained on p. 182, after the statement of ∗14·03\"; the model is ∗14·111, which is cited",
    ("34.26", "34.21"): "p. 271, page image: \"The above two forms of the distributive law, and the associative law (∗34·21), are the only ones\"; the model is ∗34·25",
    **{("37.52", k): "p. 305, after the proof, on the use of (∗37·05) up to ∗37·7; the model is ∗37·51" for k in ("37.05", "37.7")},
}


def prose_references(rows, judged, named):
    """(table, open): every number in the running text at an audited route, and what it is taken for. Codex (review of ∗34, 5) put a reference into the text at ∗34·26,
    and nothing reported that the audit does not name it. So where the text could name the model, that is where a route is classed "as in" or where nothing is printed
    as a reference, each number must be named by the audit or stand in `REMARKS`; the others are `open` and stop the build. Where PM print references besides,
    the text is NOT examined: a direction to a further proposition, printed beside an ordinary demonstration, would be missed here. The table says so at each such number.
    So this finds a model that an audit fails to name, and does not show that every number in PM's text has been taken account of (Codex, review of ∗35, 6.3)."""
    cited, table_, open_ = {r["entry"] for r in rows if r["citation"] and r["place"] not in ("prose", "second demonstration")}, [], []
    seen = {(r["entry"], r["citation"]) for r in rows if r["place"] == "prose"}
    for r in rows:
        n, k = r["entry"], r["citation"]
        if r["place"] != "prose" or not k or n not in judged:
            continue
        if k in named.get(n, ()):
            what = "named by the audit"
        elif (n, k) in REMARKS:
            what = "a remark, read by itself: " + REMARKS[n, k]
        elif judged[n]["basis"] != "as in" and n in cited:
            what = "text beside printed references, NOT examined"
        else:
            what = "NOT CLASSIFIED"
            open_.append((n, k))
        table_.append([star(n), r["page"], star(k) if "." in k else k, judged[n]["basis"], what])
    return table_, open_ + [x for x in REMARKS if x[0] in judged and x not in seen]


# Notices that need evidence for each use: the page of each.
WITH_EVIDENCE = {"N22": "257", "N24": "272"}
# The notices of which the graph lists every use. That of p. 291 is about one named reference in one number, so that the record needs no more than the page.
LISTED = {**WITH_EVIDENCE, "N25": "291"}
REVIEWED = {"N24": REVIEWED_ENDINGS, "N25": REVIEWED_291}          # those whose uses are to be reviewed one by one before a class rests on them


def notice_routes(edges, judged):
    """Every route that leaves out a reference under p. 257, p. 272 or p. 291, and two facts apart: Codex's verdict on the use, and whether the class of the route
    rests on it. It does if the class is better than PARTIAL, no other notice lets the reference go, and no other ground carries the step. A class can have another ground than a notice, such as T2,
    the writing out of a definition, and THIS CANNOT FIND ONE BY ITSELF: "yes" says only that none is entered in `OTHER_GROUND` (Codex, review of ∗36, 6.7). A verdict is for the route, so where a
    route has two uses, as ∗35·16 ·17, one accepted and one refused could not be told apart. PARTIAL routes fall for another reason. Codex asks that the first uses of p. 272 on which a class rests be reviewed one by one."""
    out = defaultdict(lambda: [set(), False])
    for e in edges:
        if e[0] == "reading" and e[6].startswith("left out"):
            ids = permits(num(e[1]), num(e[2]), e[7])
            for i in ids:
                if i in LISTED:
                    out[i, num(e[1])][0].add(num(e[2]))
                    out[i, num(e[1])][1] |= len(ids) == 1
    rows = []
    for (i, n), (ks, alone) in sorted(out.items(), key=lambda x: (x[0][0], order(x[0][1]))):
        other = OTHER_GROUND.get(i, "")
        rests = alone and not other and judged[n]["local"] in ("EXACT", "EXACT-ANALOGUE", "RECONSTRUCTED")
        verdict, where = REVIEWED.get(i, {}).get(n, ("", ""))
        if verdict not in ("", "accepted", "refused") or verdict == "refused" and rests:
            sys.exit(f"{star(n)}: its class rests on p. {LISTED[i]}, and the use was {verdict or 'not judged'}")
        rows.append([LISTED[i], star(n), " ".join(star(k) for k in sorted(ks, key=order)), judged[n]["local"], "yes" if rests else "no",
                     f"{verdict}: {where}" if verdict else "not reviewed yet" if rests and i in REVIEWED else "", other])
    return rows


def models_in_the_text(cites, judged, named):
    """[(number, model)]: "Proof as in ∗n" is running text in the index, and so is any remark that follows. It is the model only where the audit names it too.
    Until ∗34 every number in the text of an "as in" route was followed. That an audit fails to name a model is found by `prose_references`, and not here."""
    return [(r["entry"], r["citation"]) for r in cites if r["place"] == "prose" and judged.get(r["entry"], {}).get("basis") == "as in" and r["citation"] in named[r["entry"]]]


def cites_in_proof(rows):
    """number -> what its first demonstration or its definition cites, names included, from the index put right from the page."""
    out = defaultdict(set)
    for r in as_printed(rows):
        if r["citation"] and r["place"] not in ("prose", "second demonstration"):
            out[r["entry"]].add(r["citation"])
    return out


def audited_citations(root, rows, dirs=None):
    """The printed citations of the audits against the index: every audit whose routes have demonstrations of their own, so not ∗23 and ∗25.
    Returns (number, table, only in the audit, only in the index), numbers alone, for each difference that is not a known one.
    Names of propositions of ∗2 to ∗5 are compared where the audit has a list by lines (`CONCORDANCE.csv`) with what is printed."""
    index, out = cites_in_proof(rows), []
    names = {r["citation"] for r in rows if r["citation"] and "." not in r["citation"]}
    for d in AUDITED if dirs is None else dirs:
        routes = [r for r in table(root, d + "/ROUTE-CLASSES.csv") if num(r["number"]).split(".")[0] not in ANALOGY]
        lines, here, column = defaultdict(str), defaultdict(list), "citation_as_printed_or_what_is_added"
        if (root / d / "CONCORDANCE.csv").exists():
            for r in table(root, d + "/CONCORDANCE.csv"):
                lines[num(r["number"])] += " " + (r.get(column) or "")
                if "printed_here" in r:
                    here[num(r["number"])].append(r["printed_here"])
        for r in routes:
            n = num(r["number"])
            hand = {num(k) for k in cited_numbers(r["printed_citations"] + " " + r["discharged_by_definition"])} - {n}
            seen = {c for c in index[n] if "." in c} - {n}
            known = tuple(set(x.split()) for x in KNOWN_DIFFERENCES.get(n, ("", "")))
            if (hand - seen, seen - hand) != known:
                out.append((n, d, hand - seen, seen - hand))
            if "citations_as_printed" in r:            # the audit's own full list of what the page has: PM's later corrections undone in the index
                full = r["citations_as_printed"]
                named = lambda text: {w for w in names if re.search(rf"\b{w}\b", text)}
                whole = ({num(k) for k in cited_numbers(full)} | named(full)) - {n}
                page = ({CORRECTED.get((n, c), c) for c in index[n]} | IN_A_NOTE.get(n, set())) - {n}
                other = named(full) ^ named(r["printed_citations"] + " " + r["discharged_by_definition"])
                if whole - page or page - whole != NAMES_NOT_IN_FULL.get(n, set()) or other:
                    out.append((n, d + ", citations_as_printed", whole - page, page - whole | other))
            if here[n]:                                # what the page has at each line, in a column of its own: nothing is read from prose
                named = lambda text: {w for w in names if re.search(rf"\b{w}\b", text)}
                said = {k for x in here[n] for k in {num(k) for k in cited_numbers(x)} | named(x)} - {n}
                # "Proof as in ∗33·3" is printed at the route and at no line of it: the lines are ours. The model is compared above, in `citations_as_printed`
                page = set() if r.get("basis") == "as in" else {CORRECTED.get((n, c), c) for c in index[n]} - {n} - {c for c, ns in IN_THE_TEXT[0].items() if n in ns}
                if said != page or any(x.strip() == "" for x in here[n]):
                    out.append((n, d + "/CONCORDANCE.csv, printed_here", said - page, page - said))
            elif lines[n].strip():
                text = lines[n] + " " + r["printed_citations"]
                said = {w for w in names if re.search(rf"\b{w}\b", text)}
                lost = index[n] - {num(k) for k in cited_numbers(text)} - said - {n}
                if lost != NAMES_NOT_LISTED.get(n, set()) or said - index[n]:
                    out.append((n, d + "/CONCORDANCE.csv", said - index[n], lost))
    return out


def summary(root, nodes, decls, edges, status, checked, cross, strong, reached, fidelity, text_refs, noticed, in_text):
    """GRAPH.md. Every figure is counted from the tables."""
    secs = [str(x) for x in SECTIONS if any(r[1] == str(x) for r in nodes)]
    sec = lambda n: n[1:].split("·")[0]
    row = lambda xs: "| " + " | ".join(str(x) for x in xs) + " |"
    out = ["# Dependency graph, in figures", "",
           "Generated by `build_graph.py`; do not edit. Provisional. Codex has reviewed it section by section (`README.md` says up to where); that is a review, and nothing here has been",
           "independently verified. Read `README.md` first: it says what each layer means and what it cannot show.", "",
           "## Sources", ""]
    out += [f"- {l}" for l in (root / "SOURCES.txt").read_text(encoding="utf8").splitlines()]
    out += ["", f"{checked} recorded axiom reports were recomputed from the graph; all agree. No declaration is an axiom.", "",
            "## By section", "", row(["Section", "Definitions", "Primitives", "Propositions", "… with a Lean proof", "Class of the calculi used"]), "|---|---|---|---|---|---|"]
    proved = {d[0] for d in decls if d[4] == "theorem"}
    for s in secs:
        ns = [r for r in nodes if r[1] == s]
        k = Counter(r[2] for r in ns)
        cl = Counter(r[9] or "none" for r in ns if r[2] == "proposition")
        out.append(row(["∗" + s, k["definition"], k["primitive"], k["proposition"], sum(r[2] == "proposition" and r[0] in proved for r in ns),
                        "; ".join(f"{a}: {b}" for a, b in cl.most_common())]))
    none = [r[0] for r in nodes if r[2] == "proposition" and r[0] not in proved]
    out += ["", "Propositions without a Lean proof of their own: " + (", ".join(none) or "none") + ".",
            "", "## What becomes of the printed citations", "",
            "One count for each citation of an entry through ∗37, by place in the text. \"Demonstration\" takes in second",
            "demonstrations and definitions cited in a proof; \"comment\" is the running text, which is often no proof.", "",
            row(["Status", "Demonstration", "Comment"]), "|---|---|---|"]
    c = Counter((r[3], r[2] == "prose") for r in status)
    for s, _ in Counter(r[3] for r in status).most_common():
        out.append(row([s, c[s, False], c[s, True]]))
    out += ["", "## From section to section", "",
            "Printed: pairs of numbers, demonstrations only, families such as *Syll* left out. Lean: pairs of numbers, definitions",
            "and rules of the calculus left out. Rows depend on columns; an empty cell is 0.", ""]
    printed = {(e[1], e[2]) for e in edges if e[0] == "printed" and e[3] not in ("prose", SLIP, PUT_RIGHT) and e[2].startswith("∗")}
    lean = {(e[1], e[2]) for e in edges if e[0] == "lean" and "definition" not in e[7] and "rule of" not in e[7] and "together" not in e[7]}
    for title, pairs in (("Printed", printed), ("Lean", lean)):
        k = Counter((sec(a), sec(b)) for a, b in pairs)
        out += [row([title] + ["∗" + s for s in secs]), "|---" * (len(secs) + 1) + "|"]
        out += [row(["**∗" + a + "**"] + [k[a, b] or "" for b in secs]) for a in secs if any(k[a, b] for b in secs)] + [""]
    now = {r[0]: r[5] for r in nodes}
    miss = defaultdict(list)
    for n, ci, place, st in status:
        if now[n] and place in ("demonstration", "second demonstration") and st == "not used under its number":
            miss[n].append(ci)
    fid = Counter(r[1] for r in fidelity)
    refs = sum(r[1] == "EXACT" and r[4] == "references" for r in fidelity)
    behind = [*PRECEDENCE[::-1], "none"]
    out += ["## Classes of CC-126", "",
            f"{len(fidelity)} routes are classed, each by an audit of its own under the approved standard (CC-126, approved with amendments;",
            f"`handover/fidelity-standard/STANDARD.md`): {'; '.join(f'{k} {v}' for k, v in fid.most_common())}. All are provisional.",
            f"Of the {fid['EXACT']} called EXACT, {refs} rest on references alone: PM print no lines to compare.",
            f"{sum(1 for r in nodes if r[4] and not r[5])} routes are not audited. They keep the older word, \"partial\" or \"in part\", which is not a class.", "",
            "**A class is about the route's own demonstration.** What it inherits is the weakest class among the numbers that its printed citations go back",
            "to. \"none\": nothing behind it has a class. ∗1 to ∗13 have no classes at all, so no inherited class says anything of them.",
            "The two tables give two figures. `INHERITED-FIGURES.md` defines the scope of each; quote both.", ""]
    for title, col in (("by the printed citations", 2), ("with the references that PM say they leave out", 3)):
        k = Counter((r[1], r[col]) for r in fidelity)
        out += [row([f"Local class; inherits, {title}"] + behind), "|---" * (len(behind) + 1) + "|"]
        out += [row([c] + [k[c, b] or "" for b in behind]) for c in PRECEDENCE[::-1] if fid[c]] + [""]
    apart = [r for r in fidelity if (r[2], r[3]) != (r[8], r[9])]
    out += ["The inherited classes of the audits were computed again from the index of the transcription. They differ at " +
            ("; ".join(f"{r[0]} (audit {r[2]}, index {r[8]})" for r in apart) or "no number") + ". `README.md` §1 says why.", "",
            "## Steps that are not cited", "",
            "One count for each number used in a step, by the reading of the audits. Authority, page and scope of what PM say they leave out are in `note`.", "",
            row(["How it stands", "Numbers", "Routes"]), "|---|---|---|"]
    how = defaultdict(list)
    for e in edges:
        if e[0] == "reading":
            how[e[6]].append(e[1])
    out += [row([h, len(ns), len(set(ns))]) for h, ns in sorted(how.items(), key=lambda x: -len(x[1]))]
    out += ["",
            "## Classified routes with a citation that the Lean proofs do not use under its number", "",
            f"{len(miss)} of the {sum(fid.values())}. For these the Lean proof takes the step from an unnumbered lemma instead of",
            "the Lean result for the number cited. This does not show that the route is wrong: it lists steps to look at.", ""]
    out += [f"- {n} ({now[n]}): {', '.join(miss[n])}" for n in sorted(miss, key=lambda n: order(num(n)))]
    prem = defaultdict(set)
    for e in edges:
        if e[0] == "assumption" and e[2].startswith("premiss: "):
            prem[e[2][9:]].add(e[1])
    out += ["", "## Premisses stated in the theorems", "", row(["Premiss", "Numbers with a result that states it"]), "|---|---|"]
    out += [row([p, len(ns)]) for p, ns in sorted(prem.items(), key=lambda x: (-len(x[1]), x[0]))]
    ext = defaultdict(set)
    for e in edges:
        if e[0] == "extension":
            ext[e[2], e[5], e[7]].add(e[1])
    out += ["", "## Calculi and assumptions beyond the text", "",
            "`broad`: allows more than ∗9 states. `ext`: an experimental extension. The last column counts numbers for which",
            "no other Lean result avoids it.", "", row(["", "What it is", "Class", "Numbers", "… with no result that avoids it"]), "|---|---|---|---|---|"]
    uses = defaultdict(set)
    for e in edges:
        if e[0] == "extension":
            uses[e[1], e[4]].add(e[2])
    byn = defaultdict(list)
    for d in decls:
        if d[4] == "theorem":
            byn[d[0]].append(d[1])
    for (i, what, cls), ns in sorted(ext.items(), key=lambda x: (-len(x[1]), x[0])):
        only = sum(all(i in uses[n, d] for d in byn[n]) for n in ns if byn[n])
        out.append(row([f"`{i}`", what, cls, len(ns), only]))
    v = Counter((r[0][1:].split("·")[0], r[1]) for r in strong)
    kinds = [x[0] for x in VERDICTS.values()]
    down = [n for n in reached if reached[n] and n not in OUTSIDE]
    ds = Counter(n.split(".")[0] for n in down)
    un = [r[0] for r in strong if r[1] == "in Hist" and r[6] != "none"]
    apart = [r[0] for r in strong if (r[5] == "none") != (r[6] == "none")]
    out += ["", "## ∗9·1 for elementary functions only (CC-129 to CC-135)", "",
            "`Hist` has ∗9·1 at elementary functions only. Each verdict is a Lean theorem about that calculus, for elementary letters,",
            "and not about PM itself. It concerns ∗10 and ∗11 as derived from ∗9, not the alternative method of ∗10.", "",
            row(["Section"] + kinds), "|---|---|---|---|"]
    out += [row(["∗" + s] + [v[s, k] for k in kinds]) for s in ("9", "10", "11")]
    out += [row(["all"] + [sum(v[s, k] for s in ("9", "10", "11")) for k in kinds]), "",
            f"Printed proofs that go back to one of {', '.join(star(n) for n in OUTSIDE)}, none of which is in `Hist`: " +
            ", ".join(f"∗{s} {ds[s]}" for s in sorted(ds, key=int)) + ".",
            "Numbers cited in first demonstrations and definitions are followed; second demonstrations and names such as *Syll* are not.",
            "From ∗12 on the counts say what the print goes back to. The Lean proofs there are in another object language and do not",
            f"depend on these results. By CC-134, {len(un)} propositions are in `Hist` although their printed proof goes this way.", "",
            f"The two readings of the printed routes differ at {len(apart)} numbers: {', '.join(apart) or 'none'}. CC-134 reads \"similar proof\" as",
            "the citations of the proof it points to; the index of the transcription has only what is printed at the entry.",
            "At ∗10·34, ·36 and ·37 PM print a second method inside the entry, which the index cannot tell apart and CC-134 leaves out."]
    lack = [r for r in strong if r[7] == "no"]
    steps = Counter(r[9] for r in strong)
    out += ["", f"The second round (PR #203) puts the same propositions in more calculi. {len(lack)} are not in `HistX`, which has the wider scope definitions, and",
            f"{sum(r[8] == 'yes' for r in lack)} of these come back when ∗9·11, and not ∗9·1, is generalized (`Hist911`). If the process of ∗9 is repeated, the least number of",
            "repetitions, which is only a lower bound, is " + "; ".join(f"{k}: {steps[k]} propositions" for k in sorted(steps)) + ". To count quantifiers",
            "in the function of ∗9·1 is a modern choice. PM go by the number of apparent variables, p. 135, one more with each application (`handover/cc-151/PRACTICE-CALCULUS.md` §1, §6)."]
    prac = Counter((r[0][1:].split("·")[0], r[10]) for r in strong)
    inst = Counter((e[1][1:].split("·")[0], e[6]) for e in edges if e[0] == "instance")
    out += ["", "`Prac` (PR #212) is a reconstruction of the demonstrated practice: ∗9·1 at functions of the kind that the printed proofs of ∗9 use. Neither it nor `Hist`, the elementary-restriction",
            "reconstruction, is claimed to be the one historical calculus. A \"no\" for `Prac` is shown for atoms only.", "",
            row(["Propositions proved in", "∗9", "∗10", "∗11", "all"]), "|---|---|---|---|---|"]
    for name, i in (("`Hist`", None), ("`HistX`", 7), ("`Prac`", 10)):
        k = [sum(r[0].startswith(f"∗{s}·") and (r[1] == "in Hist" if i is None else r[i] == "yes") for r in strong) for s in ("9", "10", "11")]
        out.append(row([name, *k, sum(k)]))
    kinds9 = sorted({x[1] for x in inst}, key=lambda x: -sum(inst[s, x] for s in ("9", "10", "11")))
    out += ["", "Where the printed proofs apply ∗9·1 or ∗9·11, itself or through a theorem that rests on it, by the reading of PR #212 (layer `instance`):", "",
            row(["The function", "∗9", "∗10", "∗11", "all"]), "|---|---|---|---|---|"]
    out += [row([x, *[inst[s, x] for s in ("9", "10", "11")], sum(inst[s, x] for s in ("9", "10", "11"))]) for x in kinds9]
    out += [""]
    out += ["", "## Routes that leave a reference out by p. 257, p. 272 or p. 291", "",
            "The class of a route rests on the notice if it is better than PARTIAL and nothing else carries the step. Another ground, such as T2, the graph does not find by itself; it is entered after a review (`another_ground` in `notice-routes.csv`). At p. 291 it is T2, so that no class rests on that notice.", "",
            row(["Page", "Routes that use it", "Class rests on it", "Of these, not reviewed one by one"]), "|---|---|---|---|"]
    for i, p in LISTED.items():
        use = [r for r in noticed if r[0] == p]
        rest = [r[1] for r in use if r[4] == "yes"]
        out.append(row([p, " ".join(r[1] for r in use) or "none", " ".join(rest) or "none", " ".join(r[1] for r in use if r[5] == "not reviewed yet") or "none" if i in REVIEWED else "–"]))
    out += ["", "## Citations in PM's running text, before the entry", "",
            f"P. {IN_THE_TEXT[1]}, before ∗37·7, cites ∗32·12 and ∗32·121 for the propositions that follow. They are followed as printed citations at the routes that need one and print neither. This is the coordinator's provisional reading (standard §4.9), and Codex supports it at each of the ten; `text-citations.csv`.", "",
            row(["Route", "Reference", "Class", "Without the text", "Class rests on it", "Codex"]), "|---" * 6 + "|"]
    out += [row([r[0], *r[2:]]) for r in in_text]
    kinds = Counter(r[4].split(",")[0] for r in text_refs)
    out += ["", "## Numbers in running text at audited routes", "",
            "What each is taken for (`prose-references.csv`). Where the text could name the model of a proof, a number that is not classified stops the build.", ""]
    out += [f"- {k}: {v}" for k, v in kinds.most_common()]
    out += ["", f"## Check of the hand-made citation tables", "",
            f"{len(cross)} rows of `citation-crosscheck.csv` differ from the transcription. Most add citations from comments,",
            "which the tables leave out on purpose. Rows where the table has a citation that the entry does not: " +
            ("; ".join(f"{r[0]} ({r[2]})" for r in cross if r[2]) or "none") + ".", ""]
    return "\n".join(out)


def text(header, rows):
    b = io.StringIO()
    w = csv.writer(b, lineterminator="\n")
    w.writerow(header)
    w.writerows(rows)
    return b.getvalue()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--root", type=Path, required=True)
    p.add_argument("--raw", type=Path, required=True)
    p.add_argument("--out", type=Path, default=HERE)
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    L, E, ax, nodes, decls, edges, status, unknown, strong, reached, fidelity, impact, turns, figures, kept, asked_for, text_refs, noticed, in_text = build(a.root, a.raw)
    checked = check_axioms(a.root, L, ax)
    files = {
        "nodes.csv": text(["number", "section", "kind", "page", "route_older_wording", "class_cc126", "lean_results", "printed_route_results", "calculi", "calculus_classes"], nodes),
        "declarations.csv": text(["number", "declaration", "module", "role", "kind", "calculi", "axioms", "proof_stops_at", "uses_numbers"], decls),
        "edges.csv": text(["layer", "source", "target", "role_or_place", "declaration", "through", "how", "note"], sorted(set(edges))),
        "citation-status.csv": text(["number", "citation", "place", "status"], status),
        "fidelity.csv": text(["number", "local_class", "inherited_class", "inherited_class_with_omitted", "basis", "standard", "class_before", "discharged_by_definition",
                              "computed_inherited", "computed_with_omitted", "decided_by",
                              "behind_it_without_a_class", "earlier_sections_behind_it"], fidelity),
        "restricted-star9.csv": text(["number", "verdict", "lean_theorem", "wider_scope_definitions_suffice", "at_quantified_letters", "printed_route_reaches", "printed_route_reaches_cc134",
                                      "in_HistX", "in_Hist911", "repetitions_of_9_at_least", "in_Prac", "letters_of_the_Prac_verdict"], strong),
        "citation-crosscheck.csv": text(["number", "table", "only_in_table", "only_in_transcription"], cross_check(a.root)),
    }
    files.update({f: text(*t) for f, t in impact[0].items()})
    files["IMPACT.md"] = impact[1]
    files.update({f: text(*t) for f, t in turns[0].items()})
    files["SENSITIVITY.md"] = turns[1]
    files["INHERITED-FIGURES.md"] = figures
    files["inheritance-readings.csv"] = text(["number", "local_class"] + [f"{name}_{x}" for name in READINGS for x in ("class", "decided_by", "partial")], kept)
    files["audit-steps.csv"] = text(["number", "rests_on", "rule", "whose_step", "lean_lemma", "times"], asked_for)
    files["prose-references.csv"] = text(["number", "page", "reference", "basis", "taken_for"], text_refs)
    files["notice-routes.csv"] = text(["notice_page", "number", "left_out", "local_class", "class_rests_on_it", "reviewed_by_codex", "another_ground"], noticed)
    files["text-citations.csv"] = text(["number", "page", "reference", "local_class", "class_without_the_text", "class_rests_on_it", "reviewed_by_codex"], in_text)
    files["GRAPH.md"] = summary(a.root, nodes, decls, sorted(set(edges)), status, checked, cross_check(a.root), strong, reached, fidelity, text_refs, noticed, in_text)
    print(f"{checked} axiom reports recomputed, all as recorded")
    print("calculi outside the classification (metatheory only):", " ".join(unknown))
    print("nodes", len(nodes), "| declarations", len(decls), "| edges", dict(Counter(e[0] for e in set(edges))))
    for s, c in Counter((x[3]) for x in status).most_common():
        print(f"  {c:5d}  {s}")
    bad = []
    for f, t in files.items():
        path = a.out / f
        if a.check:
            if not path.exists() or path.read_text(encoding="utf8") != t:
                bad.append(f)
        else:
            path.write_text(t, encoding="utf8")
    if bad:
        sys.exit(f"differ from the committed files: {', '.join(bad)}")


if __name__ == "__main__":
    main()
