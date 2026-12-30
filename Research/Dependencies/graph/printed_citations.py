#!/usr/bin/env python3
"""Index the citations printed in PM ∗1-∗25 and ∗30-∗37 from the transcription (CC-143).

    printed_citations.py <pg78050.html>        write printed-citations.csv beside this file

Input: Project Gutenberg no. 78050, HTML edition, whose formulas are in `data-tex`. It is a
transcription of the first edition, not page images. Only numbers and names are kept.
One row for each entry and citation. `place`:
  demonstration   inside a displayed proof or a bracketed reference
  definition      the same, printed in round brackets: PM's sign for a definition used
  second demonstration   PM print the entry again with another proof (∗10, the alternative method),
                  or add one with the words of SECOND (∗14·131)
  prose           in the running text of the entry: a verbal proof or a comment
AI-drafted research tooling, pending review.
"""
import csv, hashlib, html, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "printed-citations.csv"
SECTIONS = {str(n) for n in (1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 36, 37)}
# PM's names for propositions. Several name a family: PM do not say which member is meant.
NAMES = {
    "Taut": "1.2", "Add": "1.3", "Perm": "1.4", "Assoc": "1.5", "Sum": "1.6", "Abs": "2.01",
    "Simp": "2.02 3.26 3.27", "Transp": "2.03 2.15 2.16 2.17 3.37 4.1 4.11", "Comm": "2.04",
    "Syll": "2.05 2.06 3.33 3.34", "Id": "2.08", "Exp": "3.3", "Imp": "3.31", "Ass": "3.35",
    "Comp": "3.43", "Fact": "3.45"}
# the transcription leaves the asterisk out once or twice; a number with "·" is a citation then too
NUM = r"(?:[*∗]|(?<![\d·.*∗])(?=\d+·\d))(\d+)((?:\s*[·.]\s*\d+)+)"


def numbers(text):
    """(number, start) for each citation; `∗10·11·21` cites ∗10·11 and ∗10·21."""
    for m in re.finditer(NUM, text):
        for k in re.findall(r"\d+", m[2]):
            yield f"{m[1]}.{k}", m.start()


def paragraphs(page):
    page = re.sub(r'<img[^>]*?data-tex="([^"]*)"[^>]*>', lambda m: "⟦" + m[1] + "⟧", page, flags=re.S)
    page = re.sub(r'<span[^>]*class="pagenum"[^>]*id="Page_(\d+)".*?</span>|\[Pg (\d+)\]', lambda m: f"⟪{m[1] or m[2]}⟫", page, flags=re.S)
    page = re.sub(r"<b>((?:\s|<[^>]+>)*[*∗]\d+[·.]\d+)((?:\s|<[^>]+>)*)</b>\.?", r"<b>\1.\2</b>", page)  # some lack the stop
    page = re.sub(r"(<b>(?:\s|<[^>]+>)*[*∗]\d+)[*∗](?=\d+[<.])", r"\1·", page)      # ∗24·51 has a second asterisk for the dot
    page = re.sub(r"<h[1-6]\b", "\n¶§<", page)
    page = re.sub(r"<(?:p|div|br)\b[^>]*>", "\n¶", page)
    for p in html.unescape(re.sub(r"<[^>]+>", "", page)).split("\n¶"):
        yield re.sub(r"\s+", " ", p).strip()


def entries(page):
    """number -> [(page, text)], one for each time the entry is printed: in the summary at the
    head of a section, as the entry itself, and in ∗10 once more with a second proof."""
    out, cur, at = {}, None, ""
    for p in paragraphs(page):
        body = re.sub(r"⟪\d+⟫", "", p).strip()
        m = re.match(r"[*∗](\d+)[·.](\d+)\s*\.", body)
        if p.startswith("§"):
            cur = None
        elif m and m[1] in SECTIONS:
            cur = [at, ""]
            out.setdefault(f"{m[1]}.{m[2]}", []).append(cur)
            body = body[m.end():]
        elif m:
            cur = None
        for g in re.findall(r"⟪(\d+)⟫", p):
            at = g
            if m and cur and p.startswith("⟪"):
                cur[0] = at
        if cur:
            cur[1] += "\n" + body
    return out


SECOND = "may also be proved as follows"


def cite(text):
    """[(citation, place)] without repetition. After the words of SECOND the proofs are second demonstrations."""
    if SECOND in text:
        first, rest = text.split(SECOND, 1)
        return list(dict.fromkeys(cite(first) + [(c, "second demonstration" if place != "prose" else place) for c, place in cite(rest)]))
    seen = {}
    pieces = re.split(r"(⟦.*?⟧|\[[^\]⟦⟧]*\])", text)
    for piece in pieces:
        proof = piece[:1] in "⟦[" and piece != ""
        if proof:
            piece = re.sub(r"\\text\s*\{", "{", piece)
            for m in re.finditer(r"\(\s*" + NUM + r"(?:\s*[.,]?\s*" + NUM + r")*[\s.]*\)", piece):
                for n, _ in numbers(m[0]):
                    seen.setdefault((n, "definition"))
                piece = piece.replace(m[0], " " * len(m[0]))
            for m in re.finditer(r"(?<![A-Za-z\\])(" + "|".join(NAMES) + r")(?![A-Za-z])", piece):
                seen.setdefault((m[1], "demonstration"))
        for n, _ in numbers(piece):
            seen.setdefault((n, "demonstration" if proof else "prose"))
    return list(seen)


def main():
    raw = Path(sys.argv[1]).read_bytes()
    found = entries(raw.decode("utf8"))
    rows, pages = [], {}
    for n, times in found.items():
        done = [[(c, place) for c, place in cite(text) if c != n] for _, text in times]
        proofs = [i for i, cs in enumerate(done) if any(place != "prose" for _, place in cs)]
        entry = proofs[0] if proofs else len(times) - 1      # summaries have no proof
        pages[n] = times[entry][0]
        for i, cs in enumerate(done):
            if i >= entry:
                rows += [(n, times[i][0], c, NAMES.get(c, ""), place if i == entry or place == "prose" else "second demonstration") for c, place in cs]
    rows = list(dict.fromkeys(rows))
    key = lambda r: [(int(x), y) for x, y in [r[0].split(".")]]
    rows.sort(key=key)
    with open(OUT, "w", encoding="utf8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["entry", "page", "citation", "family", "place"])
        # an entry without a citation has one row with an empty citation
        have = {r[0] for r in rows}
        w.writerows(sorted(rows + [(n, pages[n], "", "", "none") for n in found if n not in have], key=key))
    print(f"{len(found)} entries, {len(rows)} citations; source sha256 {hashlib.sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()
