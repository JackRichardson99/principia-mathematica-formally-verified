#!/usr/bin/env python3
"""CC-134: which propositions of ∗9, ∗10 and ∗11 need ∗9·1 at a matrix with a quantifier.

Reads the statements from Research/M2/{Star9Quantified,Star10Full,Star11Full}.lean, computes the
prefix that the scope definitions give, and writes
  Research/M2/HistTable.lean                       one verdict theorem for each entry, and
  handover/cc-135/STAR-9-10-11-DEPENDENCIES.csv    the table.
The prefixes computed here are only a guess at the verdicts: Lean proves each of them.
`--check` writes nothing and fails if either file differs.
"""
import csv, io, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M2 = os.path.join(ROOT, "Research", "M2")
LEAN = os.path.join(M2, "HistTable.lean")
TABLE = os.path.join(ROOT, "handover", "cc-135", "STAR-9-10-11-DEPENDENCIES.csv")
OLD = os.path.join(ROOT, "handover", "cc-027")
SOURCES = [("Star9Quantified", "S9Q", 9), ("Star10Full", "S10", 10), ("Star11Full", "S11", 11)]

# Printed citations of ∗9, pp. 138-142, from Project Gutenberg 78050; pp. 139 and 140 (∗9·21 to
# ∗9·36) compared with the page images. "as ∗n" stands for "Proof as above", "As above", "Similar proof".
CITE9 = {
    "9·2": "∗2·1; ∗9·1; ∗1·11; (∗9·05); (∗9·01); (∗1·01)",
    "9·21": "∗2·08; ∗9·1; ∗9·13; (∗9·06); (∗1·01); (∗9·08)",
    "9·22": "∗2·08; ∗9·1; ∗9·13; (∗9·06); (∗1·01); (∗9·08); (∗9·07); (∗9·01·02)",
    "9·23": "Id; ∗9·13·21", "9·24": "Id; ∗9·13·22", "9·25": "∗9·23; (∗9·04)",
    "9·3": "∗1·2; ∗9·1; ∗9·13; (∗9·05·01·04); ∗9·21; (∗9·03)",
    "9·31": "∗9·11·13; (∗9·03·02); (∗9·05·06)",
    "9·32": "∗1·3; ∗9·13; ∗9·25; (∗9·03)", "9·33": "as ∗9·32",
    "9·34": "∗1·3; ∗9·13; ∗9·21; (∗9·04)", "9·35": "as ∗9·34",
    "9·36": "∗1·4; ∗9·13·21; (∗9·03·04)", "9·361": "as ∗9·36", "9·37": "as ∗9·36", "9·371": "as ∗9·36",
    "9·4": "∗1·5; ∗9·21; (∗9·04)", "9·401": "as ∗9·4", "9·41": "as ∗9·4", "9·411": "as ∗9·4",
    "9·42": "as ∗9·4", "9·421": "as ∗9·4",
    "9·5": "∗1·6; ∗9·1; (∗9·06); ∗9·13; (∗9·04); (∗9·08); (∗9·01)", "9·501": "as ∗9·5",
    "9·51": "∗1·6; ∗9·13·21; (∗9·03·04)", "9·511": "as ∗9·51",
    "9·52": "∗1·6; ∗9·13·22; (∗9·05·01); (∗9·03)", "9·521": "as ∗9·52"}
# rules, definitions and typing statements: no verdict theorem, remark by hand
BY_HAND = {
    "9·11": "primitive proposition; at elementary φ a rule of Hist (HTrace.pm911); no instance at a quantified φ is derivable (not_911)",
    "9·12": "primitive: detachment, a rule of Hist", "9·13": "primitive: generalization, a rule of Hist",
    "9·14": "typing", "9·15": "typing", "9·6": "typing", "9·61": "typing", "9·62": "typing", "9·63": "typing",
    "10·02": "definition", "10·03": "definition", "10·121": "typing", "10·122": "typing", "10·221": "typing",
    "10·11": "rule: it is ∗9·13, a rule of Hist",
    "10·13": "rule from ⊢φx and ⊢ψx: for elementary φ, ψ only propositional steps at elementary formulas",
    "11·01": "definition", "11·02": "definition", "11·03": "definition", "11·04": "definition",
    "11·05": "definition", "11·06": "definition", "11·07": "remark on order of variables",
    "11·11": "rule: ∗9·13 twice", "11·13": "rule from ⊢φ(x,y) and ⊢ψ(x,y): as ∗10·13"}


def entries():
    """One record for each proposition: its number, hypotheses, statement and Lean name."""
    ents = []
    for file, ns, star in SOURCES:
        with open(os.path.join(M2, file + ".lean"), encoding="utf8") as f:
            text = f.read().split("end M2.SectionB." + ns)[0]
        found = {m[1]: re.sub(r"\s+", " ", m[2]).strip()
                 for m in re.finditer(r"^theorem (pm\w+)([\s\S]*?):=", text, re.M)}
        for n, t in found.items():
            # rules, special cases, single printed lines, and entries repeated in a second form
            if n in ("pm93_plain", "pm931_plain", "pm1011", "pm1013", "pm1111", "pm1113", "pm1131"):
                continue
            if n != "pm1131_printed" and re.search(r"_(conv|printed|line\d|half|trace)$", n):
                continue
            if n.endswith("E") or n + "G" in found:
                continue
            num, tail = n[2:].replace("_printed", "").rstrip("G"), ""
            if num[-1] in "ab":
                num, tail = num[:-1], num[-1]
            assert num.startswith(str(star))
            dec = num[len(str(star)):]
            i, hyps = 0, []
            while t[i] == "(":
                k, j = 0, i
                while True:
                    k += {"(": 1, ")": -1}.get(t[j], 0)
                    j += 1
                    if k == 0:
                        break
                hyps.append(t[i + 1:j - 1])
                i = j + 1 if t[j] == " " else j
            calc, stmt = re.match(r"(XTrace G|GTrace G|Trace G \.original) \((.*)\)$", t[i:].lstrip(": ")).groups()
            ents.append(dict(no=f"{star}·{dec}{tail}", decl=f"{ns}.{n}", id=f"{star}_{dec}{tail}",
                             hyps=hyps, calc=calc.split()[0], stmt=stmt))
    return ents


# The prefix of a formula, every letter being elementary: a word in ∀ and ∃, as `pre` in HistTrace.lean.
TOKEN = re.compile(r"\s*(\(|\)|⇒|⇔|∨'|&|\.neg|at'|at2|applyF|insertOuter|\w+)")


def mix(a, b):
    if not a or not b:
        return a or b
    if a[0] == b[0] == "∀":
        return "∀" + mix(a[1:], b)
    if "∀" in (a[0], b[0]):
        return "∀∃" + mix(a[1:], b[1:])
    return "∃" + mix(a[1:], b)


def neg(a):
    return a.translate({ord("∀"): "∃", ord("∃"): "∀"})


def imp(a, b):
    return mix(neg(a), b)


def con(a, b):
    return neg(mix(neg(a), neg(b)))


INFIX = {"⇒": (60, 60, imp), "&": (66, 66, con), "∨'": (64, 64, mix),
         "⇔": (55, 56, lambda a, b: con(imp(a, b), imp(b, a)))}


def prefix(s):
    ts = TOKEN.findall(s)
    assert "".join(ts) == re.sub(r"\s", "", s), s

    def atom():
        t = ts.pop(0)
        if t == "(":
            r = expr(0)
            assert ts.pop(0) == ")"
            return r
        if t == ".neg":
            return neg(atom())
        if t in ("every", "ex", "A2", "E2"):
            return {"every": "∀", "ex": "∃", "A2": "∀∀", "E2": "∃∃"}[t] + atom()
        if t in ("shift", "s2", "ins", "swap", "insertOuter"):
            return atom()
        if t in ("at'", "at2"):
            del ts[:1 if t == "at'" else 2]
            return atom()
        if t == "applyF":
            k = 0
            while True:
                k += {"(": 1, ")": -1}.get(ts.pop(0), 0)
                if k == 0:
                    return atom()
        return ""

    def expr(least):
        left = atom()
        while ts and ts[0] in INFIX and INFIX[ts[0]][0] >= least:
            _, right, f = INFIX[ts.pop(0)]
            left = f(left, expr(right))
        return left
    r = expr(0)
    assert not ts, s
    return r


def verdict(w):
    """H: in Hist. S: not in Hist, in Stage. N: not in Stage."""
    tail = w.lstrip("∀")
    return "H" if tail in ("", "∃") else "S" if tail == "∃∃" else "N"


def halves(s):
    k = 0
    for i, c in enumerate(s):
        k += {"(": 1, ")": -1}.get(c, 0)
        if k == 0 and c == "⇔":
            a, b = s[:i].strip(), s[i + 1:].strip()
            return [("_f", "half_f", f"({a}) ⇒ ({b})"), ("_b", "half_b", f"({b}) ⇒ ({a})")]
    return []


HEAD = """import Research.M2.HistStage
import Research.M2.Star11Full

/-
CC-134 · Which propositions of ∗9, ∗10 and ∗11 need ∗9·1 at a matrix with a quantifier.
Experimental, AI-drafted, pending review by Codex. Statements are those of `Star9Quantified`,
`Star10Full` and `Star11Full`, with every letter elementary.

Each theorem below is one of three verdicts, for all elementary matrices:
  `Hist G A`              : A is a theorem of the restricted calculus.
  `¬ Hist G A ∧ Stage G A`: not of the restricted calculus; ∗9·1 at (∃y).elementary suffices.
  `¬ Stage G A`           : not even then.
`x…` : not a theorem of `HistX` either, where ∗9·03 to ∗9·06 take any side formula, so that
for this proposition it is ∗9·1 (or ∗9·11) that is too weak and not the scope definitions.
All of them are theorems of `GTrace`. `_f` and `_b` are the two halves of an equivalence.
A verdict is about this calculus, in which ∗9·07 and ∗9·08 put ∀ before ∃. It is not about the
alternative method of ∗10, where ∗10·1, ∗10·11 and ∗10·12 are primitive.

Written by `scripts/hist_table.py`; Lean checks every line.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X S11B S11 Multi

variable {G : Ctx} {A B : F}

theorem half_f (sup : GenX.Supply G) (ha : Fine G A) (hb : Fine G B) (h : GTrace G (A ⇔ B)) : GTrace G (A ⇒ B) :=
  have x := ha.neg.disj hb; have y := hb.neg.disj ha
  .detach h (pcG sup x y x x (Principia.PM_3_26 v0 v1))
theorem half_b (sup : GenX.Supply G) (ha : Fine G A) (hb : Fine G B) (h : GTrace G (A ⇔ B)) : GTrace G (B ⇒ A) :=
  have x := ha.neg.disj hb; have y := hb.neg.disj ha
  .detach h (pcG sup x y x x (Principia.PM_3_27 v0 v1))
theorem in_hist (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (e : low (pre A) = true) : Hist G A := (hist_iff sup h).mpr ⟨g, e⟩
theorem in_stage (sup : GenX.Supply G) (h : Fine G A) (g : GTrace G A) (e : low (pre A) = false) (e' : low2 (pre A) = true) : ¬ Hist G A ∧ Stage G A :=
  ⟨(fun d => by rw [hist_low d] at e; cases e), (stage_iff sup h).mpr ⟨g, e'⟩⟩
theorem not_stage (e : low2 (pre A) = false) : ¬ Stage G A := fun d => by rw [stage_low d] at e; cases e

theorem not_histX (e : 1 < (cnt A).1) : ¬ HistX G A := fun d => absurd (histX_cnt d) (Nat.not_le.mpr e)

/-- Compute the prefix of a formula from the prefixes of its letters. -/
macro "prefix" : tactic => `(tactic| (simp only [pre, pre_apply, *]; decide))
/-- Two existential quantifiers or more: not a theorem of `HistX`. -/
macro "two_ex" : tactic => `(tactic| (simp only [cnt, cnt_apply, *]; decide))
/-- A theorem of an earlier calculus, in `GTrace`. -/
macro "known " t:term : tactic => `(tactic| first | exact $t | exact .ofX $t | exact .base $t)
"""


def lean_text(ents):
    out = [HEAD]
    for e in ents:
        extra = ["ou : GenX.Uses 0 u"] if e["no"] in ("9·1", "10·24") else []   # asked for by `fine` only
        args = " ".join(h.split(" : ")[0].split()[0] for h in e["hyps"])
        hyps = " ".join(f"({h.lstrip('_')})" for h in e["hyps"] + extra)
        args = re.sub(r"(^| )_", r"\1", args)
        letters = [m[1] for h in e["hyps"] if (m := re.match(r"h\w+ : (?:Fine G|Body G|B2 G|BN G 3) (\w+)$", h))]
        names = [m[1] for h in e["hyps"] if (m := re.match(r"h\w : G (\w) =", h))]
        vars_ = "{" + " ".join(letters) + " : F}" + (" {" + " ".join(names) + " : Nat}" if names else "")
        plain = " ".join(f"(l{v} : Plain {v})" for v in letters)
        pre = " ".join(f"have e{v} := pre_plain l{v};" for v in letters)
        cnt = " ".join(f"have e{v} := cnt_plain l{v};" for v in letters)
        fine = "fine2" if e["decl"].startswith("S11.") else "fine"
        if e["no"] in ("11·21", "11·24"):
            fine = "(first | exact bn_rot (by assumption) | fine3)"
        known = f"first | known ({e['decl']} sup {args}) | known ({e['decl']} {args})"
        out.append(f"/-- ∗{e['no']}, `{e['decl']}`. -/")
        forms = [("", "", e["stmt"])] + halves(e["stmt"])
        e["forms"] = {}
        for suffix, half, stmt in forms:
            w, name = prefix(stmt), "t" + e["id"] + suffix
            v = verdict(w)
            e["forms"][suffix] = dict(prefix=w, verdict=v, lean=name)
            tac = f"refine {half} sup (by {fine}) (by {fine}) ?_; {known}" if half else known
            if v == "N":
                out.append(f"theorem {name} {vars_} {plain} : ¬ Stage G ({stmt}) := by\n  {pre} exact not_stage (by prefix)")
            else:
                goal = f"Hist G ({stmt})" if v == "H" else f"¬ Hist G ({stmt}) ∧ Stage G ({stmt})"
                rule = "in_hist" if v == "H" else "in_stage"
                last = " (by prefix)" * (1 if v == "H" else 2)
                out.append(f"theorem {name} (sup : GenX.Supply G) {vars_} {hyps} {plain} : {goal} := by\n"
                           f"  {pre} exact {rule} sup (by {fine}) (by {tac}){last}")
            if w.count("∃") > 1:
                name = "x" + name[1:]
                e["forms"][suffix]["histx"] = name
                out.append(f"theorem {name} {vars_} {plain} : ¬ HistX G ({stmt}) := by\n  {cnt} exact not_histX (by two_ex)")
        out.append("")
    out.append("end M2.SectionB.Hist\n")
    text = "\n".join(out)
    return text + "".join(f"\n#print axioms M2.SectionB.Hist.{n}" for n in re.findall(r"^theorem (\w+)", text, re.M)) + "\n"


def ledgers():
    """Printed citations of ∗10 and ∗11, and where each entry is proved, from the CC-027 records."""
    cite, x, trace = {k: v for k, v in CITE9.items()}, {}, {}
    for name in ("STAR-9-FINAL-STATUS", "STAR-10-HISTORICAL-AUDIT", "STAR-11-LEDGER"):
        with open(os.path.join(OLD, name + ".csv"), encoding="utf8", newline="") as f:
            for r in csv.DictReader(f):
                n = r["entry"].lstrip("∗")
                cite.setdefault(n, r.get("printed_citations", "—"))
                if "XTrace_quantified" in r:
                    x[n] = "yes" if r["XTrace_quantified"] == "proved" else r["XTrace_quantified"]
                elif "quantified_matrix" in r:
                    x[n] = "yes" if r["quantified_matrix"] == "XTrace" else r["quantified_matrix"]
                else:
                    x[n] = {"every admissible matrix": "yes", "quantifier-free matrices": "GTrace"}.get(r["XTrace"], r["XTrace"])
    return cite, x


def reach(cite):
    """The propositions of ∗9 whose printed proof goes beyond elementary functions, or uses ∗9·11,
    and that an entry reaches through the citations printed in ∗9 to ∗11. Citations of ∗1 to ∗5 and
    of named principles are not followed."""
    marked = ("9·21", "9·22", "9·3", "9·31")
    direct = {}
    for n, text in cite.items():
        nums = set()
        for group in re.findall(r"∗(\d+(?:·\d+)+)", re.sub(r"\([^)]*\)", "", text)):
            star, *decs = group.split("·")
            nums |= {f"{star}·{d}" for d in decs}
        direct[n] = {m for m in nums if m.split("·")[0] in ("9", "10", "11")}
    out = {}
    for n in cite:
        seen, todo = set(), [n]
        while todo:
            for m in direct.get(todo.pop(), ()):
                if m not in seen:
                    seen.add(m)
                    todo.append(m)
        out[n] = [m for m in marked if m in seen or m == n]
    return out


def table_text(ents):
    cite, inx = ledgers()
    printed = reach(cite)
    word = {"H": "no", "S": "yes; at (∃y).elementary suffices", "N": "yes; at (∃y).elementary does not suffice"}
    rows = {}
    for e in ents:
        n = re.sub(r"[ab]$", "", e["no"])
        f = e["forms"]
        w = f[""]["prefix"]
        if f[""]["verdict"] == "H":
            scope = "—"
        elif "histx" in f[""]:
            scope = "no"
        else:
            scope = {"9·31": "yes", "10·52": "yes"}.get(n, "not decided")
        half = "; ".join(f"{k}: {f[s]['prefix'] or 'none'}, {word[f[s]['verdict']].split(';')[0]}"
                         for s, k in (("_f", "⊃"), ("_b", "⊂")) if s in f) or "—"
        lean = [v[k] for v in f.values() for k in ("lean", "histx") if k in v]
        if n == "9·31":
            lean += ["not_931", "histX_931"]
        if n == "10·52":
            lean += ["histX_1052"]
        route = ", ".join("∗" + m for m in printed[n]) or "none"
        rows[e["no"]] = [
            "∗" + e["no"], e["stmt"], w or "none", word[f[""]["verdict"]], scope, half,
            "no" if inx[n] != "open" or n in ("9·3", "9·31") else "open", inx[n].replace("open", "open; GTrace"),
            cite[n], route, "; ".join(lean), e["decl"], "—"]
    for n, note in BY_HAND.items():
        rows[n] = ["∗" + n] + ["—"] * 7 + [cite.get(n, "—"), "—", "—", "—", note]
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(["entry", "statement_elementary_letters", "prefix", "needs_generalized_9_1",
                  "scope_definitions_alone_suffice", "halves", "needs_generalized_9_11_at_elementary_letters",
                  "in_XTrace_at_quantified_letters", "printed_citations", "printed_route_reaches",
                  "lean_verdicts", "lean_source", "remark"])
    star = lambda n: (int(n.split("·")[0]), n.split("·")[1])
    out.writerows(rows[n] for n in sorted(rows, key=star))
    return buf.getvalue()


def main():
    ents = entries()
    lean, table = lean_text(ents), table_text(ents)
    bad = 0
    for path, text in ((LEAN, lean), (TABLE, table)):
        if "--check" in sys.argv:
            with open(path, encoding="utf8", newline="") as f:
                if f.read() != text:
                    print(f"{os.path.relpath(path, ROOT)} differs from what the script writes")
                    bad = 1
        else:
            with open(path, "w", encoding="utf8", newline="") as f:
                f.write(text)
    count = {v: sum(e["forms"][""]["verdict"] == v for e in ents) for v in "HSN"}
    print(f"{len(ents)} propositions: {count['H']} in Hist, {count['S']} in Stage only, {count['N']} beyond Stage")
    return bad


if __name__ == "__main__":
    sys.exit(main())
