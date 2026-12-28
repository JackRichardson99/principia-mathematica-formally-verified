#!/usr/bin/env python3
"""Count how often PM print given references, before and after a notice that they will be left out.

Usage: count_citations.py TRANSCRIPTION.htm > handover/omissions/PRACTICE.csv
TRANSCRIPTION is the HTML file of Project Gutenberg 78050 (Volume I to ∗97). It is not kept in this repository.
A list such as ∗22·33·34·35 counts once for each number. The heading of a proposition is not counted, and mentions in prose are.
The count depends on the transcription: it says what is printed there, not what a proof needs."""
import bisect, csv, html, re, sys
# number, page of the notice (0: PM give none)
ASKED = [("∗1·11", 139), ("∗4·22", 123), ("∗20·43", 221), ("∗22·33", 221), ("∗22·34", 221), ("∗22·35", 221), ("∗20·57", 257), ("∗21·43", 272),
         ("∗36·11", 291), ("∗22·51", 0), ("∗22·52", 0), ("∗22·57", 0), ("∗22·7", 0), ("∗23·33", 0), ("∗23·34", 0), ("∗23·35", 0), ("∗23·51", 0),
         ("∗23·52", 0), ("∗23·57", 0), ("∗23·7", 0), ("∗13·16", 0), ("∗11·55", 0)]
FIRST = 90  # the Introduction is left out


def read(path):
    text = open(path, encoding="utf8").read()
    text = re.sub(r'<[^>]*?data-tex="([^"]*)"[^>]*>', lambda m: " {%s} " % m[1], text)
    text = html.unescape(re.sub(r"<[^>]+>", "", re.sub(r"</p>|<br[^>]*>", "\n", text)))
    return re.sub(r"[ \t]+", " ", text)


def citations(text):
    marks = [(m.start(), int(m[1])) for m in re.finditer(r"\[Pg (\d+)\]", text)]
    starts = [at for at, _ in marks]
    out = {}
    for m in re.finditer(r"\*(\d+)((?:·\d+(?:—·?\d+)?)+)", text):
        k = bisect.bisect_right(starts, m.start())
        page = marks[k - 1][1] if k else 0
        if page < FIRST or re.match(r"\. *\{", text[m.end():m.end() + 3]):
            continue
        for n in re.findall(r"·(\d+)", m[2]):
            out.setdefault("∗%s·%s" % (m[1], n), []).append(page)
    return out


def main():
    found = citations(read(sys.argv[1]))
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["number", "page_of_notice", "printed_before", "printed_on_that_page", "printed_after", "printed_in_all", "last_page"])
    for number, notice in ASKED:
        pages = found.get(number, [])
        split = [sum(p < notice for p in pages), pages.count(notice), sum(p > notice for p in pages)] if notice else ["", "", ""]
        out.writerow([number, notice or "none", *split, len(pages), max(pages, default="")])


if __name__ == "__main__":
    main()
