"""The two figures for inherited PARTIAL, each with its scope (CC-171). Used by build_graph.py.

Jack and Codex, 28 December 2026: both figures are to be given, with explicitly defined scope.
Nothing is judged here. The classes are those of the audits; only what is followed differs.
"""
import itertools
import json
import re
import unicodedata
from collections import Counter

# "References to ∗22·33·34·35 and to ∗20·43 will in future often be omitted" (p. 221, after ∗22·52)
P221 = {"20.43", "22.33", "22.34", "22.35"}
# The same four carried over to relations, by the general analogies of p. 226 (∗23) and p. 241 (∗25)
P221_REL = {"21.43", "23.33", "23.34", "23.35"}

# Where PM announce that a reference will be left out, how far each notice reaches, and on whose authority (`omissions/NOTICES.csv`, ids as there).
# (id, pages that the record must name, section of the route or None for every later one but ∗23 and ∗25, the first number for which it holds, what it lets go, applied)
# A notice holds from its place on and never before it. ∗23 and ∗25 have those of their models by pp. 226 and 241; no other section has that.
# N19: the paragraph after ∗22·63 begins on p. 222, but the words that restrict the references are on p. 223.
# N22 (after ∗32·133) and N24 (before ∗34·3) were read on the page images too. How they apply is the provisional choice of the project's coordinator,
# after Codex's reading, 30 December 2026. Both ask for evidence in the record: see `class_transfer` and `equality_ending`.
# N24 is switched on since Codex's review of ∗34 (4.4), from ∗34·3 inclusive and under its five limits: see `equality_ending` and `REVIEWED_ENDINGS`. Provisional.
# Its targets for classes are the like of those that p. 272 names for relations.
# N25 stands between ∗36·13 and ∗36·2: "The following propositions are obtained from those of ∗35 by means of ∗36·11, which, as it is used in each case, is not referred to again."
# So from ∗36·2 on, inside ∗36, and for ∗36·11 alone. The coordinator's provisional decision, 30 December 2026, reviewed by Codex (review of ∗36, 3 and 4). It is given
# for the twelve routes of `REVIEWED_291` and for no other, on the evidence that `witness_291` asks for. No class rests on it: see `OTHER_GROUND`.
NOTICES = [
    ("N18", ("221",), None, "22.53", P221.__contains__, True),
    ("N19", ("223",), "22", "22.63", lambda k: k.startswith("10.") or k in P221 - {"20.43"}, True),
    ("N18 by p. 226", ("221", "226"), "23", "23.53", P221_REL.__contains__, True),
    ("N19 by p. 226", ("223", "226"), "23", "23.63", lambda k: k.startswith(("10.", "11.")) or k in P221_REL - {"21.43"}, True),
    ("N18 by p. 241", ("221", "241"), "25", "25.1", P221_REL.__contains__, True),
    ("N22", ("257",), None, "32.14", {"20.57"}.__contains__, True),
    ("N24", ("272",), None, "34.3", {"11.11", "11.3", "21.43", "10.11", "10.21", "20.43"}.__contains__, True),
    ("N25", ("291",), "36", "36.2", {"36.11"}.__contains__, True)]
# The routes whose class rests on p. 272 and that Codex has looked at one by one: number -> (verdict, where). Codex asks for that at the first ones (review of ∗34, 4.4, 3).
# The verdict is "accepted" or "refused", and with "refused" the class may not rest on the notice: the build stops (review of ∗35, 6.2).
# A route that is not here is listed as "not reviewed yet" in `notice-routes.csv` and GRAPH.md. All of this is provisional.
REVIEWED_ENDINGS = {n: ("accepted", "Codex, review of ∗35, 3; provisional decision of the project's coordinator") for n in
                    "35.11 35.12 35.13 35.14 35.16 35.17 35.22 35.23 35.31 35.32 35.33 35.34 35.354 35.82 35.822 35.831".split()}
REVIEWED_ENDINGS.update({n: ("accepted", "Codex, review of ∗37, 4") for n in ("37.8", "37.81")})

# The twelve routes that use the notice of p. 291, the only ones that may. Codex accepts the nine EXACT ones by number and the other three within PARTIAL routes.
REVIEWED_291 = {n: ("accepted", "Codex, review of ∗36, 3; provisional decision of the project's coordinator") for n in "36.2 36.203 36.21 36.23 36.24 36.241 36.26 36.27 36.28 36.29 36.34 36.4".split()}
# What else would carry a class if PM had given no notice. The graph can't find such a ground by itself: it is entered here after a review.
OTHER_GROUND = {"N25": "T2: ∗36·01, a definition, puts what ∗35 asserts into the signs of ∗36 (Codex, review of ∗36, 4; standard §5.2)"}


def witness_291(words, has):
    """The evidence for p. 291: that page and no other in the record's page field, and the Lean theorem that the two sides of ∗36·01 are one formula.
    Codex, review of ∗36, 6.4: page 272 had passed, since the words of the authority name p. 291."""
    return bool(re.match(r"p\. 291: ", words)) and has.get("lemma") == "dis36_01"


def place(n):
    """∗22·551 stands between ∗22·55 and ∗22·56."""
    a, _, b = n.partition(".")
    return int(a), b


def pages_named(record):
    """The pages that a record names after "p." or "pp.". "222–223" names both. A longer or a falling range is no record of one notice and names nothing."""
    out = set()
    for m in re.finditer(r"\bpp?\.\s*(\d+(?:\s*[–-]\s*\d+)?(?:\s*[,;]\s*\d+(?:\s*[–-]\s*\d+)?)*)(?!\d)", record):
        for part in re.split(r"[,;]", m[1]):
            ends = [int(x) for x in re.split(r"[–-]", part)]
            if ends[-1] - ends[0] in (0, 1):
                out |= {str(x) for x in ends}
    return out


CONNECTIVES = "⊃≡∨"
BETWEEN, BEFORE = "=∈⊂⋐∩∪⊍|ʻ", "∼∸−∃!℩"            # signs that need something on both sides, and signs that need something after them
PAIRS = {")": "(", "}": "{", "]": "["}


def in_brackets(text):
    """What stands in the outermost brackets, one string for each. Nothing if a bracket is closed by another kind, before it is opened, or not at all."""
    out, open_, start = [], [], 0
    for i, c in enumerate(text):
        if c in PAIRS.values():
            start = i + 1 if not open_ else start
            open_.append(c)
        elif c in PAIRS:
            if not open_ or open_.pop() != PAIRS[c]:
                return None
            if not open_:
                out.append(text[start:i])
    return None if open_ else out


def outside(text):
    """The text with "_" for every bracket and what stands in it, character for character."""
    flat, depth = "", 0
    for c in text:
        depth -= c in PAIRS
        flat += "_" if depth or c in PAIRS or c in PAIRS.values() else c
        depth += c in PAIRS.values()
    return flat


def lists_only(text):
    """Commas stand between single small letters in round brackets, and nowhere else: a quantifier "(x,y)" or "(∃x,y)", with its dots after it, or
    the arguments of a function letter, "φ(x,y)" or "φ!(x,y)"."""
    for i, c in enumerate(text):
        if c == ",":
            a, b = text.rfind("(", 0, i), text.find(")", i)
            if a < 0 or b < 0 or not re.fullmatch(r"∃?[a-z](,[a-z])+", text[a + 1:b]) or not (text[b + 1:b + 2] in (".", ":") and text[b + 1:b + 2] or a and text[a - 1] in "φϕψχθfg!"):
                return False
    return True


# One canonical spelling: "℩" (U+2129) for the inverted iota of a description and "ʻ" (U+02BB) for "R of x". The upright iota, with which the standard writes ∗20·57,
# is no letter here in any of its forms. Codex, review of ∗33, 7.2: "(ια)(fα)" had passed as a class.
LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZαβγδεζηθκλμνξπρςστυφϕχψωΛᗡ"


def marked(c):
    """A mark on a letter: hat, dot, breve or arrow."""
    return "\u0300" <= c <= "\u036f" or "\u20d0" <= c <= "\u20ff"


def repeated_binder(text):
    """Whether a letter is bound twice at one place: "ûû(uRu)", or "(x,x)" and "(∃x,x)" as a quantifier. "φ(x,x)" is a function of one letter taken twice, and good.
    Codex, review of ∗35, 6.1 C: the first had passed."""
    text = unicodedata.normalize("NFD", text)
    return bool(re.search(r"([a-zα-ωϕ])\u0302\1\u0302", text)) or any(
        len(set(letters := m[1].split(","))) < len(letters) for m in re.finditer(r"(?<![φϕψχθfg!])\(∃?([a-z](?:,[a-z])+)\)", text))


def known_signs(text):
    """The letters of `LETTERS` with their marks, and the signs that this module has a rule for. "⊢" is no part of a formula, and neither is a digit: no form that is accepted has one."""
    return not repeated_binder(text) and all(c in LETTERS or marked(c) or c in CONNECTIVES + BETWEEN + BEFORE + "()[]{}.:,′" for c in unicodedata.normalize("NFD", text))


def formula(text):
    """Whether the text is a formula, for the body of an abstract, where Codex found "12" let through (review of ∗34, 4.3). Again narrow on purpose:
      formula = formulae joined by "⊃", "≡", "∨" or by dots; "∼" before one; one in brackets; one after a quantifier "(x)", "(∃x)" or "(x,y)";
      or p, q, r, s; φx, φ!x, φ(x,y) with φ, ψ, χ, θ, f or g; xRy; x∈α; x=y; terms of one kind joined by "=", "⊂" (classes) or "⋐" (relations); "∃!" before a term.
    A description is refused, as it is everywhere in this check."""
    text = unicodedata.normalize("NFD", text)
    if not text or not known_signs(text) or in_brackets(text) is None:
        return False
    quantifier, size = r"\(∃?[a-z](?:,[a-z])*\)", lambda t: t.count(".") + 2 * t.count(":")
    if m := re.match(rf"{quantifier}([.:]+)", text):           # its dots are more than any that follow, so all the rest is under it
        if all(size(m[1]) > size(t) for t in re.findall(r"[.:]+", outside(text[m.end():]))):
            return formula(text[m.end():])
    cut = main_connective(text)
    if cut is None:
        return False
    if cut[1]:
        return formula(cut[0]) and formula(cut[2])
    parts, at = [], 0
    for m in re.finditer(r"[.:]+", outside(text)):
        parts, at = [*parts, text[at:m.start()]], m.end()
    parts.append(text[at:])
    if len(parts) > 1:
        return not re.fullmatch(quantifier, parts[-1]) and all(re.fullmatch(quantifier, t) or formula(t) for t in parts)
    if text[0] == "∼":
        return formula(text[1:])
    if m := re.match(quantifier, text):
        return formula(text[m.end():])
    if text[0] in PAIRS.values() and text[-1] in PAIRS and len(in_brackets(text)) == 1:
        return formula(text[1:-1])
    if re.fullmatch(r"[pqrs]|[φϕψχθfg]!?(?:[a-z]|\([a-z](?:,[a-z])*\))", text):
        return True
    if text.startswith("∃!"):
        return bool(term(text[2:]))
    if m := re.fullmatch(r"[a-z]∈(.+)", text):
        return term(m[1]) == "class"
    signs = [(i, c) for i, c in enumerate(outside(text)) if c in "=⊂⋐"]
    if len(signs) == 1:
        (i, c), = signs
        kinds = {"thing" if re.fullmatch(r"[a-z]", t) else term(t) for t in (text[:i], text[i + 1:])}
        return kinds in {"=": ({"thing"}, {"class"}, {"relation"}), "⊂": ({"class"},), "⋐": ({"relation"},)}[c]
    m = re.fullmatch(r"[a-z]([A-ZᗡΛ][\u0300-\u036f\u20d0-\u20ff]*′*|[({].+[)}])[a-z]", text)
    return bool(m) and term(m[1]) == "relation"


def term(text):
    """"relation", "class", or nothing if the text is not a term of one of the two kinds. For `equality_ending`, which must not take a formula for a term.
      relation = a capital Latin letter but V, ᗡ, Cnv, sg or gs, Λ or V with a dot, with marks and primes; an abstract with two hats; relations joined by ∩, ∪ with a dot, ⊍ or |; ∸ before one;
      class    = a small Greek letter, Λ, V, with primes; an abstract with one hat; classes joined by ∩ or ∪; − before one;
      abstract = small letters with hats and then a `formula` in round or curly brackets. Brackets of any kind may stand round a term.
    What kind a letter really has only the audit can say. A description is neither."""
    text = unicodedata.normalize("NFD", text)
    if not text or in_brackets(text) is None or not known_signs(text):
        return ""
    flat, joints, i = outside(text), [], 0
    for m in re.finditer(r"([∩∪])(\u0307?)|[⊍|]", flat):
        joints.append((m.start(), m.end(), "relation" if m[2] or not m[1] else "class"))
    if joints:
        cuts = [0, *(x for a, b, _ in joints for x in (a, b)), len(text)]
        kinds = {term(text[a:b]) for a, b in zip(cuts[::2], cuts[1::2])} | {k for _, _, k in joints}
        return kinds.pop() if len(kinds) == 1 else ""
    if text[0] in "−∸":
        kind = "class" if text[0] == "−" else "relation"
        return kind if term(text[1:]) == kind else ""
    if text[0] in PAIRS.values() and len(in_brackets(text)) == 1 and text[-1] in PAIRS:
        return term(text[1:-1])
    if m := re.fullmatch(r"((?:[a-zα-ωϕ]\u0302){1,2})[({](.+)[)}]", text):
        whole = len(in_brackets(text)) == 1 and formula(m[2])
        return ("class" if m[1].count("\u0302") == 1 else "relation") if whole else ""
    if re.fullmatch(r"[α-ωϕΛV]′*", text):
        return "class"
    return "relation" if re.fullmatch(r"(?:[A-UW-Zᗡ][\u0300-\u036f\u20d0-\u20ff]*|Cnv|sg|gs|[ΛV]\u0307)′*", text) else ""


def well_formed(text):
    """Whether the text can be a formula or a term at all, as far as signs, dots and brackets go. The grammar is narrow on purpose:
      formula = side sign side, with "⊃", "≡" or "∨" and dots that settle the scope; or parts with dots between them; or one part;
      part = letters, signs and brackets, not empty; a sign of BETWEEN has something on each side and one of BEFORE something after it;
      bracket = its own kind at both ends, and in it a formula, or small letters with commas where `lists_only` allows them.
    A sign with a subscript is refused beside its dots. It does not tell what a letter stands for, nor whether the formula makes sense."""
    return known_signs(text) and shaped(text)


def shaped(text):
    inner = in_brackets(text)
    if inner is None or not lists_only(text) or not all(re.fullmatch(r"∃?[a-z](,[a-z])+", t) or shaped(t) for t in inner):
        return False
    cut = main_connective(text)
    if cut is None:
        return False
    if cut[1]:
        return shaped(cut[0]) and shaped(cut[2])
    both, lead = re.escape(BETWEEN), re.escape(BEFORE)
    return all(part and not re.search(rf"^[{both}]|[{both}{lead}]$|[{both}{lead}][{both}]", part) for part in re.split(r"[.:]+", outside(text)))


def sides_of(text):
    """The two sides of an equality, cut at the one "=" that stands in no bracket. Nothing if there is none or more than one."""
    at = [i for i, c in enumerate(outside(text)) if c == "="]
    return (text[:at[0]], text[at[0] + 1:]) if len(at) == 1 else None


def main_connective(text):
    """(left, sign, right) at the connective of widest scope, by PM's dots (p. 9 ff.): the dots beside it must be more than those that any other connective
    turns towards it, and at least as many as those of a conjunction or after a quantifier. "" for the sign if there is none; nothing at all if the dots do not settle it.
    A sign with nothing on one side is refused. What stands in brackets is not looked into here: see `well_formed`. `text` has no spaces."""
    if in_brackets(text) is None:
        return None
    flat = outside(text)
    size = lambda t: t.count(".") + 2 * t.count(":")
    runs = [(m.start(), m.end(), size(m[0])) for m in re.finditer(r"[.:]+", flat)]
    signs = [i for i, c in enumerate(flat) if c in CONNECTIVES]
    before = lambda i: next((n for a, b, n in runs if b == i), 0)
    after = lambda i: next((n for a, b, n in runs if a == i + 1), 0)
    free = [(a, n) for a, b, n in runs if a - 1 not in signs and b not in signs]
    widest = [i for i in signs if all(after(j) < before(i) for j in signs if j < i) and all(before(j) < after(i) for j in signs if j > i)
              and all(n <= (before(i) if a < i else after(i)) for a, n in free)]
    if not signs:
        return text, "", ""
    if len(widest) != 1:
        return None
    i = widest[0]
    left, right = re.sub(r"[.:]+$", "", text[:i]), re.sub(r"^[.:]+", "", text[i + 1:])
    return (left, text[i], right) if left and right else None


def under_hypothesis(text):
    """"H .⊃: A" gives (H, A), and "A" gives ("", A). Nothing if the scope is not plain or the text is not well formed."""
    text = re.sub(r"^⊢[.:]*", "", re.sub(r"\s", "", text))
    cut = main_connective(text) if well_formed(text) else None
    return None if cut is None else (cut[0], cut[2]) if cut[1] == "⊃" else ("", text)


def equality_ending(line, proposition):
    """What p. 272 lets go at the end of a proof that two relations, or two classes, are equal. Else nothing.
    `line`: the last line that PM print, "xRy .≡. xSy" or "Hp .⊃: xRy .≡. xSy" (with x∈α .≡. x∈β for classes), with its dots and without a quantifier.
    `proposition`: what is proved, "R = S" or "H .⊃. R = S", of the same two and in the same order. H is written out there, so that it can be seen
    that the argument letters are not in it; the line may have "Hp" for it. ∗11·3 (∗10·21) is for the second form only.
    A description is refused wherever it stands: on either side, in one, or in the hypothesis alone, as at ∗35·48 ·481 (the coordinator's provisional decision after
    Codex's review of ∗35, 6.1 A; Codex thinks that an unchanged hypothesis could safely have one, and that would be another rule). That two descriptions hold of the same arguments does not show that they are equal, for they may describe nothing,
    and p. 272 lets no proof of existence and no change of scope go. Such a case needs a record of its own and a decision.
    An abstract with round brackets inside is refused between argument letters, as in "x(ẑŵ(zRw))y", and taken as "x{ẑŵ(zRw)}y". Such a line, or one with "R²", is entered as normalized, with PM's own
    words beside it. To pass is necessary and never sufficient: this looks at signs, dots, brackets and kinds, and not at what a formula says.
    "℩" and "ʻ" are the one way to write them (`LETTERS`), and brackets side by side, as in "(…)(…)", are refused as well. Each side must be a `term`, and of the kind that the line asks for.
    What this cannot see is for the audit to say in the column `ending_checked`: that the line is the last that PM print, that the letters are of these kinds, that x and y are the argument
    letters, of the types of the two relations, and that neither is free in the hypothesis. A letter is looked for by its shape alone,
    so one that is bound in the hypothesis is refused too. If the line or the proposition is put in another form for this check, as by a new bound letter,
    `ending_form` is "normalized" and `ending_as_printed` has PM's own words; that the two say the same is for the audit to see. `ending_obligations` must say "none": no proof of existence, no scope
    and nothing else is open before ∗11·11 and ∗21·43 can be applied to these very expressions."""
    bare = lambda t: t[1:-1] if re.fullmatch(r"\([^()]*\)|\{[^{}]*\}", t) else t
    one, two = under_hypothesis(line), under_hypothesis(proposition)
    if not one or not two or bool(one[0]) != bool(two[0]) or one[0] not in ("Hp", two[0]) or "Hp" in two[0]:
        return set()
    cut, sides = main_connective(one[1]), sides_of(two[1])
    if not cut or cut[1] != "≡" or not sides or any(c in CONNECTIVES + ".:" for t in (cut[0], cut[2], *sides) for c in outside(t)) or any(c in "ʻ℩" for c in line + proposition):
        return set()
    for form, plain, under in ((r"([a-z])∈(.+)()", {"10.11", "20.43"}, "10.21"), (r"([a-z])([A-ZΛᗡ][\u0300-\u036f\u20d0-\u20ff]*′*|\(.+\)|\{.+\})([a-z])", {"11.11", "21.43"}, "11.3")):
        m = [re.fullmatch(form, t) for t in (cut[0], cut[2])]
        if all(m):
            (x, a, y), (x2, b, y2) = m[0].groups(), m[1].groups()
            kind = "relation" if y else "class"
            if {term(a), term(b)} != {kind} or any(")(" in t for t in sides):
                return set()
            if (x, y) == (x2, y2) and x != y and [bare(a), bare(b)] == [bare(t) for t in sides] and not {x, y} - {""} & set(two[0] + two[1]):
                return plain | ({under} if two[0] else set())
            return set()
    return set()


OPERATORS = "↿↾↑⥏"
PLURAL = "“"                    # R“β, ∗37·01
FRESH = "\ue000"               # the bound letters that `operand` puts in are signs from here on, which no text has, so that none can catch a free letter


def canonical(text):
    """The text with the letters that its abstracts bind numbered in the order in which they come, so that two texts are alike if they differ in bound letters only.
    A free letter stays as it is: "(ŵ(wRu))↑β" is not "ûv̂(u∈ŵ(wRu).v∈β)", where "u" has been caught (Codex, review of ∗36, 6.1 B).
    A letter under "(∃y)." is numbered too where the scope is plain: the quantifier begins what stands in the brackets, one dot follows it, and the rest is joined by single dots, so that
    all of it is under the quantifier, as in ∗37·01. Elsewhere it stays, and must be the same letter in both.
    ValueError where a quantifier binds a letter that an abstract round it binds as well: then this cannot tell which is meant."""
    count = itertools.count()
    binder = re.compile(r"((?:[a-zα-ωϕ\ue000-\uf8ff]\u0302){1,2})([({])")

    plain = re.compile(r"\((∃?)([a-zα-ωϕ\ue000-\uf8ff])\)\.(?![.:])")

    def walk(t, names):
        out, i = "", 0
        if (q := plain.match(t)) and q[2] not in names and not re.search(r"\.\.|[:⊃≡∨]", outside(t[q.end():])):
            names = {**names, q[2]: chr(0xf000 + next(count))}
            out, i = f"({q[1]}{names[q[2]]}).", q.end()
        while i < len(t):
            if m := binder.match(t, i):
                depth, j = 1, m.end()
                while j < len(t) and depth:
                    depth += (t[j] in PAIRS.values()) - (t[j] in PAIRS)
                    j += 1
                letters = m[1].replace("\u0302", "")
                new = {c: chr(0xf000 + next(count)) for c in letters}
                out += "".join(new[c] + "\u0302" for c in letters) + "(" + walk(t[m.end():j - 1], {**names, **new}) + ")"
                i = j
                continue
            if (q := re.match(r"\(∃?([a-z](?:,[a-z])*)\)", t[i:])) and not (i and t[i - 1] in "φϕψχθfg!") and set(q[1]) & set(names):
                raise ValueError(t)
            out += names.get(t[i], t[i])
            i += 1
        return out
    return walk(re.sub(r"\s", "", unicodedata.normalize("NFD", text)), {})


def operand(text, fresh=None):
    """A term with "↿", "↾", "↑", "⥏" and "“", written out by ∗35·01 to ·04, ∗36·01 and ∗37·01: (what it becomes, its kind). Bound letters are fresh: see `canonical`.
      α↿R = x̂ŷ(x∈α.xRy), R↾β = x̂ŷ(xRy.y∈β), α↿R↾β = x̂ŷ(x∈α.xRy.y∈β) by its own definition ∗35·03 and not as one limitation of another, α↑β = x̂ŷ(x∈α.y∈β), P⥏α = α↿P↾α,
      R“β = x̂((∃y).y∈β.xRy), and P“Q“γ is P“(Q“γ), as in ∗37·33. "R̆“β" keeps "R̆", since ∗37·01 says nothing of converses: that xR̆y is yRx is ∗31·11.
    "“" binds more closely than "∩" and "∪", as in R“α ∪ R“β, ∗37·22, and than an operator before it, as in α↑S̆“β, ∗37·8. Before an operator PM bracket it, (R“α)↑β, ∗37·81, and so must the audit.
    PM's rules for brackets beside "|" are definitions too, and are followed: α↿R|S = (α↿R)|S (∗35·24), S|R↾β = (S|R)↾β (∗35·25), α↿R|S↾β = (α↿R|S)↾β (∗35·27). That S|(R↾β) is the same
    relation is a theorem, ∗35·23, and no writing out (Codex, review of ∗36, 6.1 A). "R|α↿S" is R|(α↿S), as in the last line of ∗35·354. Beside "∩̇" and "⊍" the signs bind more closely, "R∩̇S↾β" being
    R∩̇(S↾β), as at ∗35·17: that is the audit's reading, which Codex accepts. "−" binds more closely than all of them. ValueError where PM have no rule and more than one grouping is possible."""
    fresh = fresh or itertools.count()
    text = re.sub(r"\s", "", unicodedata.normalize("NFD", text))
    while text and text[0] in PAIRS.values() and text[-1] in PAIRS and len(in_brackets(text) or "ab") == 1:
        text = text[1:-1]
    if not text or in_brackets(text) is None:
        raise ValueError(text)
    flat = outside(text)
    alone = lambda t: t if len(re.sub(r"[\u0300-\u036f\u20d0-\u20ff′]", "", t)) == 1 else f"({t})"
    at = [i for i, c in enumerate(flat) if c in OPERATORS]
    joints = list(re.finditer(r"[∩∪]\u0307?|[⊍|]", flat))
    signs = {m[0] for m in joints}
    whole = False
    if any(c in OPERATORS for part in re.split(r"[∩∪⊍|]", flat) for c in part.partition(PLURAL)[2]):
        raise ValueError(text)
    if at and "|" in signs:
        last = joints[-1].end()
        ops = ["".join(c for c in part if c in OPERATORS) for part in flat.split("|")]
        if len(signs) > 1 or any(set(o) & set("↑⥏") for o in ops) or any("↾" in o for o in ops[1:-1]) or ops[-1] not in ("", "↿", "↾"):
            raise ValueError(text)
        whole = ops[-1] == "↾"                              # ∗35·25 ·27: the limitation at the end is of the whole product
        at = [i for i in at if i > last] if whole else at
    if joints and not whole:
        cuts = [0, *(x for m in joints for x in m.span()), len(text)]
        parts = [operand(text[a:b], fresh) for a, b in zip(cuts[::2], cuts[1::2])]
        if len({k for _, k in parts}) != 1:
            raise ValueError(text)
        return "".join(x for p, m in zip(parts, [*joints, None]) for x in (alone(p[0]), m[0] if m else "")), parts[0][1]
    if text[0] == "∸":
        if at:                                              # "∸S|R↾β" is (∸S|R)↾β and "∸S↾β" either: write the brackets (Codex, second look at ∗36, 2.1 A)
            raise ValueError(text)
        inner, kind = operand(text[1:], fresh)
        if kind != "relation":
            raise ValueError(text)
        return "∸" + alone(inner), kind
    if not at and PLURAL in flat:
        i = flat.index(PLURAL)
        (relation, one), (among, two) = operand(text[:i], fresh), operand(text[i + 1:], fresh)
        if (one, two) != ("relation", "class") or re.fullmatch(r"_+|.[\u0300-\u036f\u20d0-\u20ff′]*", flat[:i]) is None or flat[i + 1] == "−":
            raise ValueError(text)
        w, y = (chr(ord(FRESH) + next(fresh)) for _ in "wy")
        return f"{w}\u0302((∃{y}).{y}∈{among}.{w}{alone(relation)}{y})", "class"
    if not at:
        kind = term(text)
        if not kind:
            raise ValueError(text)
        return text, kind
    ops, parts = "".join(text[i] for i in at), [operand(text[a:b], fresh) for a, b in zip([0, *(i + 1 for i in at)], [*at, len(text)])]
    if ops == "⥏":
        ops, parts = "↿↾", [parts[1], *parts]
    kinds = {"↿": ("class", "relation"), "↾": ("relation", "class"), "↿↾": ("class", "relation", "class"), "↑": ("class", "class")}
    if tuple(k for _, k in parts) != kinds.get(ops):
        raise ValueError(text)
    u, v = (chr(ord(FRESH) + next(fresh)) for _ in "uv")
    first = [f"{u}∈{parts[0][0]}"] if ops[0] in "↿↑" else []
    last = [f"{v}∈{parts[-1][0]}"] if ops[-1] in "↾↑" else []
    middle = [f"{u}{alone(parts[ops[0] == '↿'][0])}{v}"] if ops != "↑" else []
    return f"{u}\u0302{v}\u0302({'.'.join(first + middle + last)})", "relation"


def written_out(own, proposition):
    """Whether the normalized `proposition` is what PM's own form becomes when the signs of `OPERATORS` are written out by their definitions, bound letters apart. Two sides that are written
    out wrongly in the same way agree with each other, and nothing else would show it (Codex, review of ∗35, 4). PM's form is quoted in `ending_as_printed` after "Proposition:", or, where a similar
    proof has no line of its own, after "turned by us to this proposition:". "“" counts with the signs of `OPERATORS`. A hypothesis must be in both, and the same; for "Hp" it is read from the quoted proposition. One with a sign of
    `OPERATORS` in it is refused.
    The reach of this is small. Where the quotation has none of the signs there is nothing to write out and the answer is true, so a quotation of other words lets anything through; and that the
    line which the audit has turned to a new proposition follows from the model it cannot see. Both are for the audit to certify in `ending_checked` (Codex, review of ∗36, 6.1 D)."""
    if not any(c in OPERATORS + PLURAL for c in own):
        return True
    bare = lambda t: re.sub(r"^⊢[.:]*", "", re.sub(r"\s", "", unicodedata.normalize("NFD", t)))

    def split(t):
        cut = main_connective(t)
        return None if cut is None else (cut[0], cut[2]) if cut[1] == "⊃" else ("", t)
    turned = re.search(r'turned by us to this proposition: "([^"]*)"', own)
    stated = re.search(r'(?<!to this )\b[Pp]roposition: "([^"]*)"', own)
    line, goal = split(bare((turned or stated)[1])) if turned or stated else None, split(bare(proposition))
    if not line or not goal:
        return False
    if turned:                                              # "x{…}y .≡. x{…}y", with letters or brackets between the argument letters
        ends = [re.fullmatch(r"([a-z])(.+)([a-z])", t) for t in line[1].split(".≡.")]
        sides = [e[2] for e in ends] if len(ends) == 2 and all(ends) and len({(e[1], e[3]) for e in ends}) == 1 else None
    else:
        sides = sides_of(line[1])
    given = line[0]
    source = split(bare(stated[1])) if turned and stated else None
    if source and given not in ({"Hp", source[0]} if source[0] else {""}):          # the turned line and the proposition quoted beside it have one hypothesis
        return False
    if given == "Hp":
        given = source[0] if source else ""
    if bool(given) != bool(line[0]) or given != goal[0] or "Hp" in goal[0] or any(c in OPERATORS + PLURAL for c in given):
        return False
    try:
        fresh = itertools.count()
        made = [operand(t, fresh)[0] for t in sides or ()]
        return len(made) == 2 and canonical("=".join(made)) == canonical(goal[1])
    except ValueError:
        return False


def class_transfer(identity, prop, lemma, between):
    """What p. 257 asks for: "a descriptive expression is shown to be identical with a class", and properties of the class are asserted of the expression.
    The record must say which identity, which property and by which lemma, and `identity_between` must be "classes": the text of an identity does not show it.
    A capital letter, or Cnvʻ, on either side is a relation by PM's own usage and is refused all the same. `build_graph.py` stops if the lemma is no theorem
    that a Lean proof of the number uses. That the lemma proves this identity, and that its two sides are classes, is for the audit to see."""
    sides = sides_of(re.sub(r"^⊢[.:]*", "", re.sub(r"\s", "", identity)))
    relation = lambda t: re.fullmatch(r"[A-Z][\u0300-\u036f\u20d0-\u20ff]*|Cnvʻ.*", t)
    return bool(sides) and all(well_formed(t) and not relation(t) for t in sides) and any(c in identity for c in "ʻ℩") and bool(prop.strip()) and bool(lemma.strip()) and between.strip() == "classes"


# The evidence for N22 and N24 goes with the record, each field by its name. In T4-STEPS.csv each has a column of that name.
EVIDENCE = ("identity", "identity_between", "property_transferred", "last_line", "proposition", "ending_checked", "ending_form", "ending_obligations", "ending_as_printed")
MARK = " | evidence: "


def with_evidence(words, fields):
    """The record with its evidence at the end, as JSON, so that every sign of a field comes back as it was. " | " is also PM's sign for the relative product:
    until Codex's review of ∗32 (8.2 A) the fields were joined by it, and "R = S | T" came back as "R = S"."""
    fields = {k: v for k, v in fields.items() if v}
    return words + MARK + json.dumps(fields, ensure_ascii=False) if fields else words


def parted(record):
    """(the words, the evidence) of a record: the first place from which all the rest is one JSON object with names of `EVIDENCE` and the lemma."""
    record = record or ""
    for m in re.finditer(re.escape(MARK), record):
        try:
            has = json.loads(record[m.end():])
        except ValueError:
            continue
        if isinstance(has, dict) and has and set(has) <= {*EVIDENCE, "lemma"} and all(isinstance(v, str) for v in has.values()):
            return record[:m.start()], has
    return record, {}


def evidence(record):
    return parted(record)[1]


def ending_vouched(has):
    """What the audit must say of an ending under p. 272: see `equality_ending`. Every field has fixed words and nothing is read from prose. Codex, review of ∗33, 7.4:
    "yes, Normalized" had passed without PM's wording."""
    form, own = has.get("ending_form", ""), has.get("ending_as_printed", "").strip()
    return has.get("ending_checked") == "yes" and has.get("ending_obligations") == "none" and (form == "as printed" and not own or form == "normalized" and bool(own))


def permits(source, target, record=None, applied=True):
    """The notices under which `source` may leave out `target`. `record`: the text of the authority, which must name the pages, with the evidence.
    Without a record N22, N24 and N25 permit nothing, since they need theirs."""
    sec, (words, has) = source.split(".")[0], parted(record)
    shown = {"N22": lambda: class_transfer(has.get("identity", ""), has.get("property_transferred", ""), has.get("lemma", ""), has.get("identity_between", "")),
             "N25": lambda: source in REVIEWED_291 and witness_291(words, has),
             "N24": lambda: ending_vouched(has) and written_out(has.get("ending_as_printed", ""), has.get("proposition", "")) and target in equality_ending(has.get("last_line", ""), has.get("proposition", ""))}
    return [i for i, pages, only, first, what, now in NOTICES
            if (sec == only if only else sec not in ("23", "25")) and place(source) >= place(first) and what(target)
            and (now or not applied) and (record is None or set(pages) <= pages_named(words)) and (i not in shown or shown[i]())]


# ∗23 and ∗25 have what their models leave out, and nothing else. The number of the model for each that is carried over.
# ∗10·32 and ∗10·301 keep their numbers there: they have no counterpart in ∗11 (T5).
MODEL_TARGET = {"21.43": "20.43", "23.33": "22.33", "23.34": "22.34", "23.35": "22.35", "11.11": "10.11", "11.32": "10.27", "11.33": "10.271",
                "10.32": "10.32", "10.301": "10.301"}


def not_carried(left):
    """`left`: one (number, what it leaves out, authority) for each occurrence. Those of ∗23 and ∗25 that the model does not leave out as often,
    or whose record names another model."""
    count = Counter((n, k) for n, k, _ in left)
    bad = set()
    for n, k, record in left:
        sec, _, rest = n.partition(".")
        if sec in ("23", "25"):
            model = f"{int(sec) - 1}.{rest}"
            if k not in MODEL_TARGET or count[n, k] > count[model, MODEL_TARGET[k]] or not re.search(rf"the model ∗{int(sec) - 1}·{rest}(?!\d)", record):
                bad.add((n, k))
    return sorted(bad)


# Weakest first, as in build_graph.py. ALTERNATIVE has no route yet.
WEAKEST = ("UNRESOLVED", "ALTERNATIVE", "PARTIAL")


def inherits(judged, follow, more=None):
    """The EXACT routes whose inherited class is PARTIAL: a PARTIAL route stands behind them and nothing weaker."""
    return {n for n, classes in classes_behind(judged, follow, more).items() if next((c for c in WEAKEST if c in classes), None) == "PARTIAL"}


def goes_back(judged, follow, more=None, to="PARTIAL"):
    """The EXACT routes with a PARTIAL route anywhere behind them, whatever else stands there. Not the inherited class: until ∗33 the two agreed at every
    route, since nothing went back to an UNRESOLVED one, and this count was given out for the other (Codex, review of ∗33, 2.5)."""
    return {n for n, classes in classes_behind(judged, follow, more).items() if to in classes}


def classes_behind(judged, follow, more=None):
    """EXACT route -> the local classes of the routes anywhere behind it. `more`: number -> further numbers to follow."""
    more, out = more or {}, {}
    for n in judged:
        if judged[n]["local"] != "EXACT":
            continue
        seen, todo = {n}, [n]
        while todo:
            m = todo.pop()
            new = (set(follow.get(m, ())) | set(more.get(m, ()))) - seen
            seen |= new
            todo += new
        out[n] = {judged[m]["local"] for m in seen - {n} if m in judged}
    return out


def apart_table(rows, inherits, row, star):
    """The section of the page on the readings that the graph keeps apart. `inherits`: see `apart` in build_graph.py."""
    names = ("printed", "with_omitted", "substituted", "substituted_with_omitted", "combined")
    what = {"printed": "what PM cite. A route of ∗23 or ∗25, where PM cite nothing, goes to its model in ∗22 or ∗24 and to nothing else",
            "with_omitted": "the same, and what PM announce they leave out. A route of ∗23 or ∗25 still goes to its model only, so the omissions are those of the model",
            "substituted": "what PM cite. A route of ∗23 or ∗25 goes to the counterpart of each citation of its model",
            "substituted_with_omitted": "the same, and what PM announce they leave out, which for ∗23 and ∗25 is carried over with the citations",
            "combined": "`with_omitted`, and for ∗23 and ∗25 also the omissions carried over to them. So a route there follows its model and its own relation proof at once"}
    field = {"printed": "`inherited_class`", "with_omitted": "`inherited_class_with_omitted`", "substituted": "`inherited_class_substituted`",
             "substituted_with_omitted": "`inherited_class_substituted_with_omitted`", "combined": "none: it is for impact analysis only"}
    # With the omissions or without, which is the difference between the two figures; and in each, by what route ∗23 and ∗25 are entered.
    alike = lambda n, i: all(len({x if isinstance(x := inherits[n][k][i], str) else tuple(sorted(x)) for k in ks}) == 1
                             for ks in (("printed", "substituted"), ("with_omitted", "substituted_with_omitted", "combined")))
    far = [n for n in rows if n.split(".")[0] not in ("23", "25") and not alike(n, 2)]
    later = [f"EXACT routes that go back to ∗23 or ∗25, so that the readings name different PARTIAL routes behind them: {' '.join(star(n) for n in far if rows[n]['local_class'] == 'EXACT')}. "
             "Each inherits the same class whichever way ∗23 and ∗25 are entered, so neither figure turns on it."] if far else []
    if any(not alike(n, 0) for n in rows if rows[n]["local_class"] == "EXACT"):
        raise SystemExit("an EXACT route inherits a different class by another reading: say so on the page")
    out = ["## Five readings, kept apart by name", "",
           "The two figures above are about EXACT routes, and none of those is in ∗23 or ∗25. For the routes of ∗23 and ∗25, and for later ones that cite them, \"what stands behind it\" can be read in more than one way.",
           *later,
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


def without(judged, follow, omitted, waiting):
    """(EXACT, inherit PARTIAL, the same with omissions) if the routes of `waiting` were PARTIAL: their class rests on a notice, and the use has not been reviewed."""
    other = {n: {**j, "local": "PARTIAL"} if n in waiting else j for n, j in judged.items()}
    return sum(j["local"] == "EXACT" for j in other.values()), len(inherits(other, follow)), len(inherits(other, follow, omitted))


# What the three would cite if they had the proof of ∗35·1, "[∗21·3 . (∗35·01)]". PM print nothing there, so the classes stay UNRESOLVED and this is no reading of the graph.
SUPPOSED = {"35.101": {"21.3"}, "35.102": {"21.3"}, "35.103": {"21.3"}}
ALL_CLASSES = (*WEAKEST, "RECONSTRUCTED", "EXACT-ANALOGUE", "EXACT")


def supposing(judged, follow, more, given):
    """EXACT route -> its inherited class if the routes of `given` were EXACT and cited what it says. Both are needed: with the class alone, what stands behind the reference
    is lost, and ∗35·87 seemed to inherit EXACT (Codex, review of ∗35, 5)."""
    other = {n: {**j, "local": "EXACT"} if n in given else j for n, j in judged.items()}
    behind = classes_behind(other, {**follow, **{n: set(follow.get(n, ())) | set(ks) for n, ks in given.items()}}, more)
    return {n: next((c for c in ALL_CLASSES if c in classes), "none") for n, classes in behind.items()}


def supposed_table(judged, follow, omitted, row):
    """The section of the page on ∗35·101 ·102 ·103."""
    cases = [Counter(c for n, c in supposing(judged, follow, more, SUPPOSED).items() if pick(n))
             for pick in (lambda n: n.startswith("35.") and n not in SUPPOSED, lambda n: n not in SUPPOSED, lambda n: True) for more in (None, omitted)]
    heads = ("∗35, its own EXACT routes", "all EXACT routes", "the same, with the three")
    out = ["", "## If ∗35·101 ·102 ·103 had the proof of ∗35·1", "",
           "PM print nothing there, and the classes stay UNRESOLVED (Codex, review of ∗35, 5). If a later ruling gave them the proof of ∗35·1, they would be EXACT and cite ∗21·3 with their definitions. "
           "The EXACT routes would then inherit:", "",
           row(["", "Citations", "Routes", *ALL_CLASSES[:-1], "EXACT", "nothing"]), "|---" * 10 + "|"]
    for i, c in enumerate(cases):
        out.append(row([heads[i // 2], ("printed", "expanded")[i % 2], sum(c.values()), *(c[k] or "" for k in ALL_CLASSES), c["none"] or ""]))
    return out + ["", "This is a supposition and no figure to quote.", ""]


def page(judged, follow, omitted, read, order, star, rows, apart, waiting=()):
    """`read`: number -> what our tables say a proof uses without citing it, where PM announce no omission."""
    exact = {n for n in judged if judged[n]["local"] == "EXACT"}
    row = lambda xs: "| " + " | ".join(str(x) for x in xs) + " |"
    a = inherits(judged, follow)
    b = inherits(judged, follow, omitted)
    named = inherits(judged, follow, {n: ks & (P221 | P221_REL) for n, ks in omitted.items()})
    wide = inherits(judged, follow, {n: set(omitted.get(n, ())) | set(read.get(n, ())) for n in {*omitted, *read}})
    more = {n: set(omitted.get(n, ())) | set(read.get(n, ())) for n in {*omitted, *read}}
    back, back2 = goes_back(judged, follow), goes_back(judged, follow, omitted)
    open_, open2 = goes_back(judged, follow, to="UNRESOLVED"), goes_back(judged, follow, omitted, "UNRESOLVED")
    if not back <= back2 <= goes_back(judged, follow, more) or not open_ <= open2:
        raise SystemExit("a route is freed by following more references")
    if a != back - open_ or b != back2 - open2:
        raise SystemExit("the inherited class is not the weakest one behind the route")
    say = lambda s: f"{len(s)} of {len(exact)}"
    few = [n for n in sorted(waiting, key=order) if n in exact]
    e2, a2, b2 = without(judged, follow, omitted, waiting)
    settled = [f"**{len(few)} of the {len(exact)} {'is' if len(few) == 1 else 'are'} not settled.** Their class rests on a notice of PM about references they leave out, or on a reference in PM's running text, and Codex has not reviewed that yet: {' '.join(star(n) for n in few)}. "
               + (f"The same holds of {len(waiting) - len(few)} routes of another class. " if len(waiting) > len(few) else "") + f"See `notice-routes.csv` and `text-citations.csv`. If none of this is accepted, the routes are PARTIAL, and the figures are {a2} and {b2} of {e2}.", ""] if waiting else []
    out = ["# Inherited PARTIAL: the two figures and their scope", "",
           "Generated by `build_graph.py` (`inherited.py`); do not edit. Provisional. **Nothing here has been independently verified;** `README.md` says what Codex has reviewed.", "",
           "Give both figures, each with its scope. (Decision of Jack and Codex, 28 December 2026, CC-171.)", "",
           row(["", "Printed citations", "Expanded graph"]), "|---|---|---|",
           row(["**EXACT routes that inherit PARTIAL**", f"**{say(a)}**", f"**{say(b)}**"]),
           row(["What is followed", "the numbers that PM cite in the first demonstration or the definition, all the way back; also \"proof as in\", and for ∗23 the proposition of ∗22 with the same number (p. 226), for ∗25 that of ∗24 (p. 241)",
                "the same, and the references that PM announce they will leave out, where an audit found one left out"]),
           row(["What it says", "a chain of references that PM print leads from the route to one that is PARTIAL", "a chain of references that PM print, or that they announce they will omit, does so"]),
           row(["Column of `fidelity.csv`", "`inherited_class`", "`inherited_class_with_omitted`"]), "",
           "**To quote:** " + f"\"Of the {len(exact)} routes with local class EXACT, {len(a)} inherit PARTIAL through the printed citations, and {len(b)} through the expanded graph, which adds the references PM say they omit. A proof \"as in\" another is followed to that model, and not to what the adapted proof uses in place of the model's citations.\"", "",
           *settled, "## What both have in common", "",
           "- They count routes whose *local* class is EXACT. Inheriting PARTIAL does not change that class.",
           "- A route that PM prove \"as\" another is followed to that model and no further. What the adapted proof uses in place of a citation of the model does not count: "
           "∗35·17 needs ∗35·101, which is UNRESOLVED, where its model ∗35·13 cites ∗35·1 (Codex, review of ∗35, 2.5).",
           "- They are about fidelity to the printed text, and not about derivability. Every proposition counted has a Lean proof, under the premisses that its statement gives.",
           "- The expanded graph is **not** the graph of what the Lean proofs use. That is the layer `lean`, and neither figure follows it.",
           f"- ∗1 to ∗13 have no classes and count for nothing. So the other {len(exact - a)} and {len(exact - b)} routes are not cleared: only nothing PARTIAL from ∗14 on is known behind them, or an UNRESOLVED route besides.",
           "- The inherited class is the *weakest* class behind the route, and UNRESOLVED is weaker than PARTIAL. So a route that goes back to both inherits UNRESOLVED and is in neither figure.", "",
           "## Inheriting PARTIAL, and going back to a PARTIAL route", "",
           "These are two notions. Until ∗33 they gave the same count, since no classed route went back to an UNRESOLVED one. The figures to quote are those of the first row.", "",
           row(["EXACT routes", "Printed citations", "Expanded graph"]), "|---|---|---|",
           row(["inherit PARTIAL: it is the weakest class behind them", say(a), say(b)]),
           row(["inherit UNRESOLVED", say(open_), say(open2)]),
           row(["go back to a PARTIAL route, whatever else stands behind them", say(back), say(back2)]), "",
           "They inherit UNRESOLVED: " + (" ".join(star(n) for n in sorted(open2, key=order)) or "none") + ". Of all classed routes: " +
           (" ".join(star(n) for n in sorted((n for n in rows if apart[n]["with_omitted"][0] == "UNRESOLVED"), key=order)) or "none") + ". `impact-*.csv` and `sensitivity-*.csv` count the last row.", "",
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
        ends = [e for e in (25, 30, 31, 32, 33, 34, 35, 36) if e < max(order(n)[0] for n in exact)]
        upto = [(e, {n for n in exact if order(n)[0] <= e}) for e in ends]
        out += ["", "Figures quoted earlier have a shorter range: " + "; ".join(f"through ∗{e}, {len(a & o)} and {len(b & o)} of {len(o)}" for e, o in upto) + ". Say which range is meant."]
    for s, name in ((a, "printed"), (b, "with_omitted")):
        if s != {n for n in exact if apart[n][name][0] == "PARTIAL"}:
            raise SystemExit(f"a figure is not that of the reading `{name}`")
    out += ["", f"## The {len(b - a)} routes that make the difference", "", " ".join(star(n) for n in sorted(b - a, key=order)), "",
            "The references that PM announce they will omit are these: the four that p. 221 names (∗22·33 ·34 ·35 and ∗20·43; for ∗23 and ∗25 their counterparts), propositions of ∗10 under the notices of ∗22, and from ∗32·14 on ∗20·57 under that of p. 257, from ∗34·3 on the last steps of a proof of equality (∗21·43) under that of p. 272, and in ∗36 ∗36·11 under that of p. 291.",
            f"The four alone give {say(named)}." + (" The rest change nothing: ∗10 has no classes, and an EXACT route with ∗20·57 behind it has another PARTIAL route behind it by p. 221 or by its citations." if named == b else ""), "",
            "## What neither figure counts", "",
            "Steps that PM neither cite nor announce as omitted: the tacit steps of the approved standard (T3), and references that an audit found missing. They are in the layer `reading`.",
            f"If they were followed as well, " + (f"the figure would be the same as for the expanded graph." if wide == b else f"{say(wide)} would inherit PARTIAL. This is a check on the scope and not a third figure to quote."), ""]
    if set(SUPPOSED) <= set(judged):
        out += supposed_table(judged, follow, omitted, row)
    out += apart_table(rows, apart, row, star)
    return "\n".join(out)
