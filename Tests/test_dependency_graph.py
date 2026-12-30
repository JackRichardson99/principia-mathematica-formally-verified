"""Controls for the cross-section dependency graph (CC-143). No Lean needed."""
import unicodedata
import itertools, random, sys, tempfile, unittest
from collections import defaultdict
from pathlib import Path

GRAPH = Path(__file__).resolve().parents[1] / "Research" / "Dependencies" / "graph"
sys.path.insert(0, str(GRAPH))
import build_graph as bg          # noqa: E402
import impact as im               # noqa: E402
import inherited as ih            # noqa: E402
import sensitivity as se          # noqa: E402
import printed_citations as pc    # noqa: E402


def lean(lines, calculi):
    """A Lean side made of the given records, with its own list of calculi."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", encoding="utf8") as f:
        f.write("\n".join("\t".join(x) for x in lines) + "\n")
        f.flush()
        old, bg.CALCULI = bg.CALCULI, {c: ("base", "") for c in calculi}
        try:
            return bg.Lean(f.name)
        finally:
            bg.CALCULI = old


C = lambda name, kind, ty="-", val="-", parent="-", aux="-", mod="A": ("C", mod, name, kind, parent, aux, ty, val)
BASE = [("M", "A", ""), C("D", "inductive"), C("D.mp", "constructor", "D", parent="D"), C("D.r", "constructor", "D", parent="D"),
        C("D.rec", "recursor", "D D.mp D.r", parent="D"), C("D.casesOn", "def", "D D.mp D.r", "D.rec"),
        ("X", "propext", "propext"), ("X", "Nat", "-")]


class Citations(unittest.TestCase):
    def cite(self, text):
        return set(pc.cite(text))

    def test_contracted_numbers(self):
        self.assertEqual(self.cite(r"⟦\text{*10·11·21}⟧"), {("10.11", "demonstration"), ("10.21", "demonstration")})

    def test_round_brackets_are_definitions(self):
        self.assertEqual(self.cite(r"⟦\text{*4·2.(*14·01)}⟧"), {("4.2", "demonstration"), ("14.01", "definition")})

    def test_line_numbers_are_not_citations(self):
        self.assertEqual(self.cite(r"⟦\text{(1).(2)}. \supset ⟧"), set())

    def test_prose_is_kept_apart(self):
        self.assertEqual(self.cite("This is used in *37·65."), {("37.65", "prose")})

    def test_names(self):
        self.assertIn(("Transp", "demonstration"), self.cite(r"⟦[\text{Transp}] \supset⟧"))
        self.assertEqual(self.cite("We call this Syll in what follows."), set())

    def test_summary_is_not_the_entry(self):
        page = "<h2>*9. X</h2><p><b>*9·1.</b> claim</p><p>as in *9·9</p><p><b>*9·1.</b> claim [*1·2]</p><p><b>*9·1.</b> claim [*1·3]</p>"
        times = pc.entries(page)["9.1"]
        self.assertEqual(len(times), 3)


class LeanSide(unittest.TestCase):
    def test_an_axiom_is_refused(self):
        with self.assertRaises(SystemExit):
            lean(BASE + [C("hidden", "axiom", "D")], ["D"])

    def test_axioms_go_through_every_lemma(self):
        L = lean(BASE + [C("a", "theorem", "D", "propext"), C("a._proof_1", "theorem", "D", "a", aux="aux"), C("b", "theorem", "D", "a._proof_1")], ["D"])
        self.assertEqual(L.axioms()["b", "A"], {"propext"})

    def test_made_constants_are_looked_through(self):
        L = lean(BASE + [C("a", "theorem", "D", "D.r"), C("b._proof_1", "theorem", "D", "a", aux="aux"), C("b", "theorem", "D", "b._proof_1")], ["D"])
        self.assertIn(("a", "A"), L.uses(("b", "A"), "val"))

    def test_induction_on_derivations_is_not_use_of_the_rules(self):
        L = lean(BASE + [C("t", "theorem", "D", "D.rec D.mp D.r"), C("u", "theorem", "D", "D.r")], ["D"])
        self.assertTrue(L.transfers(("t", "A")))
        self.assertFalse(L.transfers(("u", "A")))

    def test_same_name_in_two_modules(self):
        rows = BASE + [("M", "B", ""), ("M", "Z", "B"), C("n", "theorem", "Nat", "Nat"), C("n", "theorem", "Nat", "propext", mod="B"), C("z", "theorem", "Nat", "n", mod="Z")]
        self.assertEqual(lean(rows, ["D"]).info["z", "Z"]["val"], [("n", "B")])

    def test_wrong_axiom_record_is_refused(self):
        L = lean([("M", "Research.A", ""), C("D", "inductive", mod="Research.A"), C("a", "theorem", "Nat", "propext", mod="Research.A"),
                  ("X", "propext", "propext"), ("X", "Nat", "-")], ["D"])
        for axioms, good in (("propext", True), ("none", False), ("propext, Quot.sound", False)):
            with tempfile.TemporaryDirectory() as t:
                d = Path(t) / "handover" / "cc-001"
                d.mkdir(parents=True)
                (d / "VERIFIED-DECLARATIONS.csv").write_text(f'declaration,file,axioms\na,Research/A.lean,"{axioms}"\n', encoding="utf8")
                if good:
                    self.assertEqual(bg.check_axioms(Path(t), L, L.axioms()), 1)
                else:
                    with self.assertRaises(SystemExit):
                        bg.check_axioms(Path(t), L, L.axioms())


    def test_a_wrong_verdict_is_refused(self):
        """The table of CC-134 and the statement of its Lean theorem must agree."""
        P = "M2.SectionB.Hist."
        rows = [("M", "A", ""), C("D", "inductive"), C(P + "Hist", "def", "Nat"), C(P + "Stage", "def", "Nat"), ("X", "Not", "-"), ("X", "Nat", "-"),
                C(P + "t9_1", "theorem", P + "Hist"), C(P + "t9_31", "theorem", f"Not {P}Stage"),
                C(P + "Hist911", "def", "Nat"), C(P + "g9_1", "theorem", f"Not {P}Hist911"), C(P + "g9_2", "theorem", P + "Hist911"),
                C(P + "Prac", "def", "Nat"), C(P + "n9_1", "theorem", f"Not {P}Prac"), C(P + "p9_1", "theorem", P + "Prac")]
        L = lean(rows, ["D"])
        yes, no = "yes,yes,yes,yes,0,t9_1", "no,no,no,no,1,t9_31; g9_1"       # the row of the second table (PR #203)
        for name, words, second, good in (("t9_1", "no", yes, True), ("t9_31", "yes; at (∃y).elementary does not suffice", no, True), ("t9_31", "no", yes, False),
                                          ("t9_1", "yes; at (∃y).elementary suffices", yes, False), ("t9_1", "no", no, False),
                                          ("t9_31", "yes; at (∃y).elementary does not suffice", no.replace("g9_1", "g9_2"), False),
                                          ("t9_31", "yes; at (∃y).elementary does not suffice", no.replace("; g9_1", ""), False)):
            with tempfile.TemporaryDirectory() as t:
                f = Path(t) / bg.RESTRICTED
                f.parent.mkdir(parents=True)
                f.write_text("entry,needs_generalized_9_1,scope_definitions_alone_suffice,in_XTrace_at_quantified_letters,printed_route_reaches,lean_verdicts\n"
                             f"∗9·1,{words},—,yes,none,{name}\n", encoding="utf8")
                g = Path(t) / bg.CALCULI_9
                g.parent.mkdir(parents=True)
                q = Path(t) / bg.PRACTICE / "STAR-9-10-11-RECONSTRUCTIONS.csv"
                q.parent.mkdir(parents=True)
                a, b, c, *_ = second.split(",")
                q.write_text("entry,part,in_Hist,in_HistX,in_Prac,in_Stage,letters_of_the_Prac_verdict,lean_verdicts\n"
                             f"∗9·1,whole,{a},{c},{'yes' if a == 'yes' else 'no'},{b},atoms,{'t9_1' if a == 'yes' else 't9_31; n9_1'}\n", encoding="utf8")
                g.write_text("entry,part,in_Hist,in_Stage,in_HistX,in_Hist911,repetitions_of_9_at_least,lean_verdicts\n∗9·1,whole," + second + "\n", encoding="utf8")
                if good:
                    self.assertEqual(len(bg.strength(Path(t), L, {})), 1)
                else:
                    with self.assertRaises(SystemExit):
                        bg.strength(Path(t), L, {})


class Practice(unittest.TestCase):
    def test_a_verdict_on_prac_must_be_what_lean_says(self):
        P = "M2.SectionB.Hist."
        L = lean([("M", "A", ""), C("D", "inductive"), C(P + "Prac", "def", "Nat"), ("X", "Not", "-"), ("X", "Nat", "-"),
                  C(P + "n9_1", "theorem", f"Not {P}Prac"), C(P + "p9_1", "theorem", P + "Prac"), C(P + "t9_1", "theorem", "Nat")], ["D"])
        for x, prac, names, good in (("no", "yes", "p9_1", True), ("no", "no", "n9_1", True), ("yes", "yes", "t9_1", True),
                                     ("no", "no", "p9_1", False), ("no", "yes", "n9_1", False), ("no", "yes", "t9_1", False), ("no", "no", "t9_1", False)):
            with tempfile.TemporaryDirectory() as t:
                q = Path(t) / bg.PRACTICE / "STAR-9-10-11-RECONSTRUCTIONS.csv"
                q.parent.mkdir(parents=True)
                q.write_text(f"entry,part,in_HistX,in_Prac,lean_verdicts\n∗9·1,whole,{x},{prac},{names}\n", encoding="utf8")
                if good:
                    self.assertEqual(len(bg.third_table(Path(t), L)), 1)
                else:
                    with self.assertRaises(SystemExit):
                        bg.third_table(Path(t), L)


class Fidelity(unittest.TestCase):
    def rows(self, *pairs):
        return [dict(entry=a, citation=b, place=c) for a, b, c in pairs]

    def test_the_weakest_class_is_inherited_all_the_way(self):
        rows = self.rows(("3", "2.1", "demonstration"), ("2.1", "1.1", "definition"), ("3", "9.9", "prose"), ("3", "8.8", "second demonstration"))
        local = {"3": "EXACT", "2.1": "EXACT", "1.1": "PARTIAL", "9.9": "UNRESOLVED", "8.8": "UNRESOLVED"}
        self.assertEqual(bg.inheritance(rows, local)["3"], ("PARTIAL", ["1.1"], []))
        self.assertEqual(bg.inheritance(rows, local)["1.1"][0], "none")

    def test_a_number_without_a_class_is_reported_and_is_not_exact(self):
        rows = self.rows(("3", "2.1", "demonstration"))
        self.assertEqual(bg.inheritance(rows, {"3": "EXACT"})["3"], ("none", [], ["2.1"]))

    def test_an_unknown_class_is_refused(self):
        with tempfile.TemporaryDirectory() as t:
            f = Path(t) / "x.csv"
            old, bg.CLASS_TABLES = bg.CLASS_TABLES, ["x.csv"]
            try:
                f.write_text("number,basis,local_class,discharged_by_definition\n∗22·33,references,EXACT,∗22·2 (rfl)\n", encoding="utf8")
                self.assertEqual(bg.class_rows(Path(t))["22.33"]["discharged"], {"22.2"})
                f.write_text("number,basis,local_class\n∗22·33,references,exact\n", encoding="utf8")
                with self.assertRaises(SystemExit):
                    bg.class_rows(Path(t))
            finally:
                bg.CLASS_TABLES = old


class Impact(unittest.TestCase):
    """a goes back to p and q, b to p alone, c to nothing PARTIAL; d to q through an unaudited u."""
    g = {"a": {"p", "q"}, "b": {"p"}, "c": {"b2"}, "d": {"u"}, "u": {"q"}}
    local = {"a": "EXACT", "b": "EXACT", "c": "EXACT", "d": "EXACT", "p": "PARTIAL", "q": "PARTIAL", "b2": "EXACT"}

    def test_overlaps_are_counted_once(self):
        need = im.needs(self.g, self.local)
        self.assertEqual(need, {"a": {"p", "q"}, "b": {"p"}, "d": {"q"}})
        self.assertEqual(im.freed(need, {"p"}), {"b"})
        self.assertEqual(im.freed(need, {"p", "q"}), {"a", "b", "d"})
        self.assertEqual(sum(im.shares(need, "abcd").values()), 3)
        self.assertEqual(im.best_sets(need, "abcd", 5), [(1, 1, [("p",), ("q",)]), (2, 3, [("p", "q")])])

    def test_the_best_sets_are_those_found_by_trying_every_set(self):
        """Trying every set took minutes once ∗34 was in. The faster search must give the same sets in the same order."""
        rng = random.Random(34)
        for _ in range(150):
            need = {n: frozenset(rng.sample("pqrstuv", rng.randint(1, 5))) for n in range(rng.randint(1, 12))}
            count = rng.sample(range(14), 10)
            names = sorted({m for n in count if n in need for m in need[n]})
            want = []
            for k in range(1, min(6, len(names)) + 1):
                frees = {p: sum(need[n] <= set(p) for n in count if n in need) for p in itertools.combinations(names, k)}
                top = max(frees.values())
                want.append((k, top, [p for p in frees if frees[p] == top]))
            self.assertEqual(im.best_sets(need, count, 6), want)

    def test_an_unresolved_dependency_is_named(self):
        self.assertEqual(im.unresolved({"a": {"b"}, "u": {"b"}}, {"a": "EXACT", "b": "EXACT", "u": "UNRESOLVED"}), ({"u"}, {}))
        self.assertEqual(im.unresolved({"a": {"b"}, "b": {"u"}}, {"a": "EXACT", "b": "EXACT", "u": "UNRESOLVED"}), ({"u"}, {"a": {"u"}, "b": {"u"}}))
        self.assertEqual(im.standing("a", {"a": {"p"}}, set(), {"u"}), "PARTIAL and UNRESOLVED behind it")
        self.assertIn("UNRESOLVED", im.standing("a", {}, set(), {"u"}))

    def test_an_unaudited_dependency_is_never_cleared(self):
        self.assertIn("unaudited", im.standing("c", {}, {"u"}))
        self.assertIn("PARTIAL and unaudited", im.standing("a", {"a": {"p"}}, {"u"}))
        self.assertNotIn("cleared", im.standing("c", {}, set()))

    def test_each_omission_is_a_ground_of_its_own(self):
        self.assertEqual(im.grounds({"∗11·55", "∗13·16"}, "", "∗11·55 ∗13·16"), {"∗11·55", "∗13·16"})
        self.assertEqual(im.grounds({"∗20·21", "∗20·25", "∗12·1"}, "", "∗20·21; ∗20·25 for ∗13·183; a change of scope by ∗12·1"), {"∗20·21", "∗20·25", "a change of scope"})
        self.assertEqual(im.grounds({"∗12·1", "∗12·11"}, "", "as in ∗33·6: changes of scope by ∗12·1 and ∗12·11"), {"a change of scope"})
        self.assertEqual(im.grounds({"∗23·51"}, "the converse", "∗23·51 ∗23·45 (⊂)"), {"∗23·51", "the converse"})
        self.assertEqual(im.grounds(set(), "other", "as in ∗20·631"), {"other"})
        self.assertEqual(im.grounds(set(), "", ""), {"other"})

    def test_what_is_wanting_is_not_read_from_prose(self):
        """Codex, review of ∗33, 6.2: ∗13·195 is where the step stands at ∗33·45, and PM cite it. A field that begins "as in" had been skipped."""
        row = lambda n, text, **more: {"number": star(n), "uncited": text, "printed_citations": "∗13·195", "discharged_by_definition": "", **more}
        star = lambda n: "∗" + n.replace(".", "·")
        self.assertEqual(bg.uncited_in(row("33.45", "∗13·16, before ∗13·195", uncited_numbers="∗13·16")), (["13.16"], ""))
        self.assertEqual(bg.uncited_in(row("33.182", "as in ∗33·181, but for ∗22·57: ∗20·57", uncited_numbers="∗20·57")), (["20.57"], ""))
        self.assertEqual(bg.uncited_in(row("33.1", "", uncited_numbers="none")), ([], ""))
        self.assertEqual(bg.uncited_in(row("24.24", "∗22·57")), (["22.57"], ""))
        self.assertEqual(bg.uncited_in(row("20.55", "∗20·21; a change of scope by ∗12·1")), (["20.21", "12.1"], ""))
        self.assertEqual(bg.uncited_in(row("25.47", "∗23·51 ∗23·45 (⊂)")), (["23.51"], bg.CONVERSE))
        for bad in (row("33.45", "", uncited_numbers="∗13·16 ∗13·195"), row("33.45", "", uncited_numbers="∗13·16, before ∗13·195"), row("33.45", "", uncited_numbers=""),
                    row("24.24", "∗22·57, before ∗22·5"), row("24.24", "∗13·195"), row("20.57", "∗20·21")):
            with self.assertRaises(SystemExit):
                bg.uncited_in(bad)

    def test_a_circle_ends(self):
        self.assertEqual(im.behind({"a": {"b"}, "b": {"a"}}, "a"), {"b"})


class Sensitivity(unittest.TestCase):
    """n cites p and m; m cites p and q; k cites m alone."""
    g = {"n": {"p", "m"}, "m": {"p", "q"}, "k": {"m"}, "j": {"p"}}
    local = {"n": "EXACT", "m": "EXACT", "k": "EXACT", "j": "EXACT", "p": "PARTIAL", "q": "PARTIAL"}

    def test_direct_and_transitive(self):
        self.assertEqual([se.relation(self.g, *x) for x in (("n", "p"), ("n", "q"), ("j", "p"), ("j", "q"))], ["direct and transitive", "transitive", "direct", None])

    def test_a_gate_is_on_every_path(self):
        self.assertEqual(se.gates(self.g, "k", {"p", "q"}), {"m"})
        self.assertEqual(se.gates(self.g, "n", {"p"}), set())          # p is cited by n itself as well

    def test_a_single_citation_on_which_a_route_hangs(self):
        cuts = se.critical(self.g, im.needs(self.g, self.local), self.local, ["n", "m", "k", "j"])
        self.assertEqual(sorted(cuts), [("j", "p", 1), ("k", "m", 1)])

    def test_a_lean_proof_that_goes_round_is_found_and_one_that_does_not_is_not(self):
        owned, uses = {"a": ["a1", "a2"], "p": ["p1"], "b": ["b1"]}, {"a1": {"c1"}, "c1": {"p1"}, "a2": {"d1"}, "b1": {"c1"}}
        self.assertEqual(se.avoided("a", "p", owned, uses), ("a2", 2))
        self.assertEqual(se.avoided("b", "p", owned, uses), ("", 1))
        self.assertEqual(se.avoided("p", "p", owned, uses), ("", 1))


class Inherited(unittest.TestCase):
    J = {n: {"local": c, "basis": "lines"} for n, c in (("20.1", "PARTIAL"), ("20.43", "EXACT"), ("24.1", "EXACT"), ("24.2", "EXACT"), ("24.3", "UNRESOLVED"), ("24.4", "EXACT"))}
    F = {"20.43": {"20.1"}, "24.2": {"24.1"}, "24.4": {"24.3", "1.2"}}

    def test_what_is_followed_makes_the_figure(self):
        self.assertEqual(ih.inherits(self.J, self.F), {"20.43"})
        self.assertEqual(ih.inherits(self.J, self.F, {"24.1": {"20.43"}}), {"20.43", "24.1", "24.2"})

    def test_inheriting_partial_and_going_back_to_partial_are_two_things(self):
        """Codex, review of ∗33, 2.5: ∗33·51 goes back to PARTIAL routes and to ∗33·103, which is UNRESOLVED."""
        f = {**self.F, "24.4": {"24.3", "20.1"}, "24.2": {"24.3"}}
        self.assertEqual(ih.inherits(self.J, f), {"20.43"})
        self.assertEqual(ih.goes_back(self.J, f), {"20.43", "24.4"})
        self.assertEqual(ih.goes_back(self.J, f, to="UNRESOLVED"), {"24.2", "24.4"})

    def test_a_circle_ends_and_does_not_count_itself(self):
        self.assertEqual(ih.inherits(self.J, {"24.1": {"24.2"}, "24.2": {"24.1"}}), set())


class Notices(unittest.TestCase):
    """How far each announced omission reaches."""

    def test_page_221(self):
        for k in ih.P221:
            self.assertEqual([ih.permits(n, k) for n in ("22.5", "22.52")], [[], []])
            for n in ("22.53", "24.1", "30.1", "32.14"):
                self.assertIn("N18", ih.permits(n, k), (n, k))
        for k in ("22.32", "22.43", "23.33", "23.34", "23.35", "21.43", "20.57", "10.11"):
            self.assertEqual(ih.permits("30.1", k), [], k)

    def test_page_223_is_for_star_22_alone(self):
        self.assertEqual([bool(ih.permits(n, "10.11")) for n in ("22.62", "22.63", "22.9", "24.1", "30.1")], [False, True, True, False, False])

    def test_the_analogies_carry_nothing_beyond_23_and_25(self):
        self.assertEqual([bool(ih.permits(n, "23.33")) for n in ("23.5", "23.53", "24.1", "25.1", "30.1")], [False, True, False, True, False])
        self.assertEqual(ih.permits("25.1", "11.11"), [])

    SAID = dict(ending_checked="yes", ending_form="as printed", ending_obligations="none")
    ENDS = dict(last_line="xRy .≡. xSy", proposition="R = S", **SAID)
    MOVES = dict(identity="Rʻy = x̂(xRy)", identity_between="classes", property_transferred="∃!", lemma="move")
    END, MOVE = ih.with_evidence("p. 272: words", ENDS), ih.with_evidence("p. 257: words", MOVES)

    def test_page_272_has_its_place(self):
        """Switched on after Codex's review of ∗34, 4.4, from ∗34·3 inclusive, and with evidence only."""
        for n, holds in (("34.29", False), ("34.299991", False), ("34.3", True), ("34.301", True), ("35.1", True)):
            self.assertEqual(ih.permits(n, "21.43", self.END, applied=False), ["N24"] if holds else [], n)
            self.assertEqual(ih.permits(n, "21.43", self.END), ["N24"] if holds else [])
        for record in (None, "p. 272: words", ih.with_evidence("p. 271: words", self.ENDS)):
            self.assertEqual(ih.permits("34.3", "21.43", record), [], record)
        for k in ("13.12", "14.21", "21.57", "11.2", "12.11"):
            self.assertEqual(ih.permits("34.3", k, self.END), [], k)
        # p. 221 goes on by itself, and the step is still one step
        self.assertEqual(ih.permits("34.3", "20.43", "p. 221: words"), ["N18"])

    def test_page_257(self):
        for n, holds in (("30.1", False), ("32.133", False), ("32.14", True), ("34.3", True)):
            self.assertEqual(ih.permits(n, "20.57", self.MOVE), ["N22"] if holds else [], n)
        for k in ("21.57", "20.56", "20.59", "14.21", "13.16"):
            self.assertEqual(ih.permits("32.14", k, self.MOVE), [], k)
        self.assertEqual(ih.permits("32.14", "20.57", ih.with_evidence("p. 257: words", {**self.MOVES, "identity": "x̂(x=a) = Rʻy"})), ["N22"])
        # the last three: Codex, review of ∗31, 4.4: an identity of relations had passed
        for wrong in ({"lemma": ""}, {"property_transferred": ""}, {"identity": "α = x̂(xRy)"}, {"identity": "Rʻy ⊂ x̂(xRy)"}, {"identity": "Rʻy = x̂(xRy) = α"}, {"identity_between": "relations"},
                      {"identity_between": ""}, {"identity": "CnvʻP = Q"}, {"identity": "Rʻy = Q"}, {"identity": "Rʻy = x̂()"}):
            self.assertEqual(ih.permits("32.14", "20.57", ih.with_evidence("p. 257: words", {**self.MOVES, **wrong})), [], wrong)
        # a page named in the evidence is not named by the record
        for wrong in ("p. 257: words", ih.with_evidence("p. 256: words", self.MOVES), ih.with_evidence("p. 256: words", {**self.MOVES, "property_transferred": "∃!, p. 257"})):
            self.assertEqual(ih.permits("32.14", "20.57", wrong), [], wrong)

    def test_the_record_must_name_the_pages(self):
        self.assertEqual(ih.permits("25.1", "21.43", "p. 221: words"), [])
        self.assertTrue(ih.permits("25.1", "21.43", "p. 221, 241: words"))

    def test_page_223_and_not_222_restricts_the_references(self):
        """Codex's review of ∗30, 9: the paragraph begins on p. 222, the words are on p. 223."""
        for record, holds in (("p. 223", True), ("pp. 222–223", True), ("p. 221 ; 222–223", True), ("p. 222", False), ("p. 1223", False), ("p. 2231", False), ("223", False)):
            self.assertEqual(bool(ih.permits("22.64", "10.11", record)), holds, record)

    def test_pages_are_numbers_and_not_strings(self):
        """The same review: pages 1221 and 1241 had passed for 221 and 241."""
        self.assertEqual(ih.permits("25.1", "21.43", "pp. 1221, 1241"), [])
        self.assertTrue(ih.permits("25.1", "21.43", "pp. 221, 241"))
        self.assertEqual(ih.pages_named("p. 221 ; 222–223, 226: PM (p. 241), ∗22·33"), {"221", "222", "223", "226", "241"})
        self.assertEqual(ih.pages_named("pp. 1–999, 223–222"), set())

    def test_the_condition_of_page_272(self):
        rel, cls = {"11.11", "21.43"}, {"10.11", "20.43"}
        for line, prop, gives in (
                ("⊢: xRy .≡. xSy", "⊢. R = S", rel), ("Hp .⊃: xRy .≡. xSy", "P = Q .⊃. R = S", rel | {"11.3"}), ("⊢:. P = Q .⊃: xRy .≡. xSy", "⊢: P = Q .⊃. R = S", rel | {"11.3"}),
                ("p . q .⊃: xRy .≡. xSy", "p . q .⊃. R = S", rel | {"11.3"}), ("p .⊃. q :⊃:. xRy .≡. xSy", "p .⊃. q :⊃. R = S", rel | {"11.3"}),
                ("x{P|(Q⊍R)}y .≡. x{P|Q⊍P|R}y", "P|(Q⊍R) = P|Q⊍P|R", rel), ("x∈α ≡ x∈β", "α = β", cls), ("Hp .⊃: x∈α .≡. x∈β", "γ = δ .⊃. α = β", cls | {"10.21"}),
                # the scope: Codex's case, and others where the dots make it another formula or do not settle it
                ("p .⊃. xRy :≡: xSy", "p .⊃. R = S", set()), ("p .⊃. xRy .≡. xSy", "p .⊃. R = S", set()), ("p ⊃ xRy ≡ xSy", "p ⊃ R = S", set()),
                ("p : q .⊃: xRy .≡. xSy", "p : q .⊃. R = S", set()), ("p .∨. q .⊃: xRy .≡. xSy", "p .∨. q .⊃. R = S", set()), ("p .⊃: q .⊃: xRy .≡. xSy", "p .⊃: q .⊃. R = S", set()),
                ("xRy .≡. xSy . p", "R = S . p", set()), ("xRy .≡. xSy", "R = S . p", set()), ("(p .⊃. xRy) .≡. xSy", "p .⊃. R = S", set()),
                # the wrong way, other things, a quantifier, a hypothesis lost, hidden or with an argument letter in it
                ("xRy ≡ xSy", "S = R", set()), ("xRy ≡ xSy", "R = T", set()), ("xRy ≡ ySx", "R = S", set()), ("xRy ⊃ xSy", "R ⋐ S", set()), ("xRy ≡ₓ xSy", "R = S", set()),
                ("(x,y): xRy .≡. xSy", "R = S", set()), ("Hp .⊃: xRy .≡. xSy", "R = S", set()), ("xRy .≡. xSy", "P = Q .⊃. R = S", set()), ("xRy ≡ xSy", "R = S .≡. S = R", set()),
                ("xRx ≡ xSx", "R = S", set()), ("Hp .⊃: xRy .≡. xSy", "xTy .⊃. R = S", set()), ("xTy .⊃: xRy .≡. xSy", "xTy .⊃. R = S", set()),
                ("Hp .⊃: xRy .≡. xSy", "Hp .⊃. R = S", set()), ("p .⊃ₓ: xRy .≡. xSy", "p .⊃. R = S", set()), ("q .⊃: xRy .≡. xSy", "p .⊃. R = S", set()), ("R = S", "R = S", set()), ("", "", set())):
            self.assertEqual(ih.equality_ending(line, prop), gives, (line, prop))
            for k in rel | cls | {"11.3", "10.21"}:
                self.assertEqual(ih.permits("34.3", k, ih.with_evidence("p. 272: words", dict(last_line=line, proposition=prop, **self.SAID)), applied=False), ["N24"] if k in gives else [], (line, prop, k))

    def test_malformed_lines_are_refused(self):
        """Codex, review of ∗31, 4.2: the first five had passed."""
        good = ("Hp .⊃: xRy .≡. xSy", "(p ∨ q) .⊃. R = S")
        self.assertEqual(ih.equality_ending(*good), {"11.11", "21.43", "11.3"})
        for line, prop in ((".⊃: xRy .≡. xSy", "R = S"), ("Hp .⊃: xRy .≡. xSy", "(p] .⊃. R = S"), ("p)⊃(q .⊃: xRy .≡. xSy", "p)⊃(q .⊃. R = S"),
                           ("x()y .≡. xSy", "() = S"), ("Hp .⊃: xRy .≡. xSy", "(p .⊃. ) .⊃. R = S"),
                           (".⊃: xRy .≡. xSy", ".⊃. R = S"), ("Hp .⊃: xRy .≡. xSy", "{p) .⊃. R = S"), ("Hp .⊃: xRy .≡. xSy", "([p)] .⊃. R = S"), ("Hp .⊃: xRy .≡. xSy", "() .⊃. R = S"),
                           ("Hp .⊃: xRy .≡. xSy", "((p) .⊃. R = S"), ("Hp .⊃: xRy .≡. xSy", "(p ⊃ q ≡ r) .⊃. R = S"), ("Hp .⊃: xRy .≡. xSy", "P = .⊃. R = S"), ("Hp .⊃: xRy .≡. xSy", "∼ .⊃. R = S"),
                           ("Hp .⊃: xRy .≡. xSy", "(p . (q ∨)) .⊃. R = S"), ("xRy .≡.", "R = S"), (".≡. xSy", "R = S"), ("x{R|}y .≡. xSy", "R| = S"), ("x∈() .≡. x∈β", "() = β"),
                           ("xaRy .≡. xSy", "aR = S"), ("xR|Ty .≡. xSy", "R|T = S")):
            self.assertEqual(ih.equality_ending(line, prop), set(), (line, prop))
        for text in ("", ".", "p.", "(p", "p)", "()", "(,)", "p.⊃.", "⊃", "=", "p==q", "∼", "p.⊃.q.⊃.r"):
            self.assertFalse(ih.well_formed(text), text)
        for text in ("p", "p.⊃:q.⊃.r", "(x,y):xRy", "∼(p∨q)", "x{P|(Q⊍R)}y", "R=∸S", "(∃x).φx"):
            self.assertTrue(ih.well_formed(text), text)

    def test_signs_that_have_no_place_are_refused(self):
        """Codex, review of ∗32, 8.3: these four had passed."""
        for line, prop in (("Hp .⊃: xRy .≡. xSy", "(p,,q) .⊃. R=S"), ("Hp .⊃: xRy .≡. xSy", "⊢⊢ .⊃. R=S"), ("x∈α,,β .≡. x∈γ", "α,,β=γ"), ("x{P,R}y .≡. xSy", "{P,R}=S"),
                           ("Hp .⊃: xRy .≡. xSy", "(p,q) .⊃. R=S"), ("Hp .⊃: xRy .≡. xSy", "p,q .⊃. R=S"), ("x∈(α,β) .≡. x∈γ", "(α,β)=γ"), ("Hp .⊃: xRy .≡. xSy", "p ⊢ q .⊃. R=S"),
                           ("Hp .⊃: xRy .≡. xSy", "p; q .⊃. R=S")):
            self.assertEqual(ih.equality_ending(line, prop), set(), (line, prop))
        for text in ("(a,b):aRb", "φ(a,b)", "φ!(a,b)", "(∃a,b).aRb"):
            self.assertTrue(ih.well_formed(text), text)

    def test_descriptions_are_refused_until_their_obligations_are_recorded(self):
        """Codex, review of ∗32, 8.2 B: two descriptions that describe nothing hold of the same arguments and are not equal."""
        for line, prop in (("x∈Rʻu .≡. x∈Sʻv", "Rʻu = Sʻv"), ("x(Rʻu)y .≡. x(Sʻv)y", "Rʻu = Sʻv"), ("x(R|CnvʻP)y .≡. xSy", "R|CnvʻP = S"), ("x∈(℩β)(φβ) .≡. x∈α", "(℩β)(φβ) = α")):
            self.assertTrue(ih.well_formed(line.replace(" ", "")), line)
            self.assertEqual(ih.equality_ending(line, prop), set(), (line, prop))

    def test_valid_forms_that_had_been_refused(self):
        """Codex, review of ∗32, 8.2 C."""
        self.assertEqual(ih.equality_ending("xR′y .≡. xSy", "R′ = S"), {"11.11", "21.43"})
        self.assertEqual(ih.equality_ending("x∈ẑ(z=a) .≡. x∈β", "ẑ(z=a) = β"), {"10.11", "20.43"})
        self.assertEqual(ih.equality_ending("x∈ẑ(z=a) .≡. x∈β", "ẑ(z=b) = β"), set())
        self.assertEqual(ih.equality_ending("xR′y .≡. xSy", "R = S"), set())

    def through(self, **fields):
        """The record as it is after the whole way from T4-STEPS.csv to the edge."""
        import csv
        with tempfile.TemporaryDirectory() as t:
            d = Path(t) / "h/star34"
            d.mkdir(parents=True)
            (d / "ROUTE-CLASSES.csv").write_text("number,uncited\n∗34·3,\n", encoding="utf8")
            (d / "TACIT-STEPS.csv").write_text("number\n", encoding="utf8")
            row = dict(number="∗34·3", derivation="∗21·43", lean_lemma="end", rule="T4", page="272", authority="words", scope="s", **fields)
            with open(d / "T4-STEPS.csv", "w", encoding="utf8", newline="") as f:
                w = csv.DictWriter(f, list(row))
                w.writeheader()
                w.writerow(row)
            was, bg.older_readings = bg.older_readings, lambda root: []
            try:
                (e,) = bg.readings(Path(t), ["h/star34"])
            finally:
                bg.older_readings = was
        return e[7]

    def test_a_relative_product_comes_through_whole(self):
        """Codex, review of ∗32, 8.2 A: " | " joined the fields and is also PM's relative product, so "R = S | T" came back as "R = S" and was let through."""
        for line, prop, holds in (("xRy .≡. xSy", "R = S | T", False), ("x{P | Q}y .≡. xRy", "P | Q = R", True), ("x{P|Q}y .≡. xRy", "P|Q = R", True), ("xRy .≡. x{S | T}y", "R = S | T", True),
                                  ("xRy .≡. xSy", "R = S", True), ("xRy .≡. xSy", "R = S | proposition: R = S", False), ("xRy .≡. xSy", 'R = S | evidence: {"proposition": "R = S"}', False)):
            record = self.through(last_line=line, proposition=prop, **self.SAID)
            self.assertEqual(ih.evidence(record), dict(last_line=line, proposition=prop, lemma="end", **self.SAID))
            self.assertEqual(ih.permits("34.3", "21.43", record, applied=False), ["N24"] if holds else [], (line, prop))
            self.assertEqual(ih.permits("34.3", "21.43", record), ["N24"] if holds else [])

    def test_what_is_in_brackets_is_another_way_and_no_step(self):
        """Codex, review of ∗32, 1: ∗21·18 at ∗31·34 is an alternative in the record, and had an edge as a step that is used."""
        with tempfile.TemporaryDirectory() as t:
            d = Path(t) / "h/star31"
            d.mkdir(parents=True)
            (d / "ROUTE-CLASSES.csv").write_text('number,uncited\n∗31·34,"∗21·57, for a description; ∗21·21, ∗21·22 (or ∗21·18)"\n', encoding="utf8")
            (d / "TACIT-STEPS.csv").write_text("number\n", encoding="utf8")
            was, bg.older_readings = bg.older_readings, lambda root: []
            try:
                got = list(bg.readings(Path(t), ["h/star31"]))
            finally:
                bg.older_readings = was
        self.assertEqual([e[2] for e in got], ["∗21·57", "∗21·21", "∗21·22"])
        self.assertTrue(all("∗21·18" in e[7] for e in got))

    def test_a_letter_bound_in_the_hypothesis_is_refused_until_it_is_renamed(self):
        self.assertEqual(ih.equality_ending("Hp .⊃: xRy .≡. xSy", "(x).φx .⊃. R = S"), set())
        self.assertTrue(ih.equality_ending("Hp .⊃: xRy .≡. xSy", "{(z).φz} .⊃. R = S"))

    def test_the_audit_must_say_that_it_checked_the_ending(self):
        for change, holds in (({}, True), ({"ending_checked": ""}, False), ({"ending_checked": "no"}, False), ({"ending_checked": "yesterday"}, False), ({"ending_obligations": ""}, False),
                              ({"ending_obligations": "that Rʻu exists"}, False),
                              # Codex, review of ∗33, 7.4: normalization was looked for in prose, and "yes, Normalized" passed without PM's wording
                              ({"ending_checked": "yes, Normalized"}, False), ({"ending_checked": "yes, normalised"}, False), ({"ending_checked": "Yes"}, False),
                              ({"ending_form": ""}, False), ({"ending_form": "Normalized", "ending_as_printed": "Hp .⊃: xRy .≡. xSy"}, False), ({"ending_form": "normalized"}, False),
                              ({"ending_form": "normalized", "ending_as_printed": " "}, False), ({"ending_as_printed": "Hp .⊃: xRy .≡. xSy"}, False),
                              ({"ending_form": "normalized", "ending_as_printed": "Hp .⊃: xRy .≡. xSy"}, True)):
            self.assertEqual(ih.permits("34.3", "21.43", ih.with_evidence("p. 272: words", {**self.ENDS, **change}), applied=False), ["N24"] if holds else [], change)

    def test_a_description_by_any_spelling_and_a_formula_for_a_term(self):
        """Codex, review of ∗33, 7.2 and 7.4: the first and the next three had passed, all the way from the table."""
        for line, prop in (("x∈(ια)(fα) .≡. x∈(ιβ)(gβ)", "(ια)(fα) = (ιβ)(gβ)"),
                           ("x(P=Q)y .≡. xSy", "(P=Q)=S"), ("x∈α∈γ .≡. x∈β", "α∈γ=β"), ("x∈(p .⊃. q) .≡. x∈β", "(p .⊃. q) = β"),
                           ("x∈(℩α)(fα) .≡. x∈β", "(℩α)(fα) = β"), ("x∈(ɩα)(fα) .≡. x∈β", "(ɩα)(fα) = β"), ("x∈(ἰα)(fα) .≡. x∈β", "(ἰα)(fα) = β"), ("x∈(іα)(fα) .≡. x∈β", "(іα)(fα) = β"),
                           ("x∈(iα)(fα) .≡. x∈β", "(iα)(fα) = β"), ("x∈R‘y .≡. x∈β", "R‘y = β"), ("x∈R'y .≡. x∈β", "R'y = β"), ("x∈{(ια)(fα)} .≡. x∈β", "{(ια)(fα)} = β"),
                           ("x∈R .≡. x∈S", "R = S"), ("xαy .≡. xβy", "α = β"), ("x(α∩β)y .≡. xSy", "α∩β = S"), ("x∈α∩R .≡. x∈β", "α∩R = β"), ("x∈a .≡. x∈b", "a = b"), ("x∈ẑ(z) .≡. x∈β", "ẑ(z) = β")):
            record = self.through(last_line=line, proposition=prop, **self.SAID)
            for k in ("11.11", "21.43", "10.11", "20.43"):
                self.assertEqual([i for i in ih.permits("34.3", k, record, applied=False) if i == "N24"], [], (line, prop, k))
        for line, prop, k in (("xR|Sy .≡. xTy", "R|S = T", None), ("x(R|S)y .≡. xTy", "R|S = T", "21.43"), ("x∈ẑ(z=a) .≡. x∈β", "ẑ(z=a) = β", "20.43"), ("x∈(α∩β) .≡. x∈−γ", "α∩β = −γ", "20.43"),
                              ("xV̇y .≡. xR′y", "V̇ = R′", "21.43"), ("x{ẑŵ(zRw)}y .≡. xRy", "ẑŵ(zRw) = R", "21.43")):
            record = self.through(last_line=line, proposition=prop, **self.SAID)
            self.assertEqual("N24" in ih.permits("34.3", k or "21.43", record, applied=False), bool(k), (line, prop))

    def test_an_abstract_needs_a_formula(self):
        """Codex, review of ∗34, 4.2 and 4.3: the first two had passed. The third is a good line that is refused for its brackets; with braces it passes."""
        for line, prop, k, holds in (
                ("x∈ẑ(12) .≡. x∈β", "ẑ(12) = β", "20.43", False), ("x{ẑŵ(12)}y .≡. xSy", "ẑŵ(12) = S", "21.43", False),
                ("x(ẑŵ(zRw))y .≡. xSy", "ẑŵ(zRw) = S", "21.43", False), ("x{ẑŵ(zRw)}y .≡. xSy", "ẑŵ(zRw) = S", "21.43", True),
                ("x∈ẑ(zR) .≡. x∈β", "ẑ(zR) = β", "20.43", False), ("x∈ẑ(ab) .≡. x∈β", "ẑ(ab) = β", "20.43", False), ("x∈ẑ(z=1) .≡. x∈β", "ẑ(z=1) = β", "20.43", False),
                ("x∈ẑ(zαw) .≡. x∈β", "ẑ(zαw) = β", "20.43", False), ("x∈ẑ(z∈R) .≡. x∈β", "ẑ(z∈R) = β", "20.43", False), ("x∈ẑ(z∈Rʻa) .≡. x∈β", "ẑ(z∈Rʻa) = β", "20.43", False),
                ("x{ẑŵ((∃u).zRu.uSw)}y .≡. xTy", "ẑŵ((∃u).zRu.uSw) = T", "21.43", True), ("Hp .⊃: xRy .≡. xSy", "P² = Q .⊃. R = S", "21.43", False)):
            record = self.through(last_line=line, proposition=prop, **self.SAID)
            self.assertEqual("N24" in ih.permits("34.3", k, record), holds, (line, prop))
        for text in ("p", "φz", "φ!z", "φ(x,y)", "zRw", "z{R|S}w", "z∈α", "z∈α∩β", "z=a", "R=S", "α⊂β", "R⋐S", "∼(z∈α)", "p.⊃.q", "(∃y).xRy.ySz", "(x,y):xRy.⊃.xSy", "∃!α", "zRw.∨.zSw", "z=a.∨.z=b"):
            self.assertTrue(ih.formula(text), text)
        for text in ("", "12", "z", "ab", "R", "α", "z=R", "z⊂α", "α=R", "zRw=p", "(z)", "(∃y)", "z.w", "p⊃", "R|S", "z∈(℩α)(fα)", "(z)=w", "p.⊃.q.⊃.r", "zRwz"):
            self.assertFalse(ih.formula(text), text)

    def test_page_291_is_for_one_reference_at_twelve_routes(self):
        """P. 291, after ∗36·13: "by means of ∗36·11, which, as it is used in each case, is not referred to again". Codex, review of ∗36, 6.4: page 272, no lemma and ∗36·201 had passed."""
        good = ih.with_evidence("p. 291: words", {"lemma": "dis36_01"})
        for source, target, record, holds in (("36.2", "36.11", good, True), ("36.4", "36.11", good, True), ("36.203", "36.11", good, True), ("36.201", "36.11", good, False),
                                              ("36.13", "36.11", good, False), ("36.11", "36.11", good, False), ("37.2", "36.11", good, False), ("35.9", "36.11", good, False),
                                              ("36.2", "36.13", good, False), ("36.2", "36.01", good, False), ("36.3", "21.43", good, False), ("36.2", "36.11", "p. 291: words", False), ("36.2", "36.11", None, False),
                                              ("36.2", "36.11", ih.with_evidence("p. 272: p. 291, after ∗36·13", {"lemma": "dis36_01"}), False), ("36.2", "36.11", ih.with_evidence("p. 291: words", {"lemma": "p36_2"}), False)):
            self.assertEqual("N25" in ih.permits(source, target, record), holds, (source, target, record))
        self.assertEqual(len(ih.REVIEWED_291), 12)

    def test_the_verdict_on_a_notice_and_what_the_class_rests_on_are_two_things(self):
        """Codex, review of ∗36, 4 and 6.7: T2 carries the nine classes whether PM announce the omission or not."""
        edges = [("reading", n, "∗36·11", "", "", "", "left out, as PM announce (T4)", ih.with_evidence("p. 291: words", {"lemma": "dis36_01"})) for n in ("∗36·2", "∗36·21")]
        judged, was, other = {"36.2": {"local": "EXACT"}, "36.21": {"local": "PARTIAL"}}, dict(bg.REVIEWED_291), dict(bg.OTHER_GROUND)
        try:
            for r in bg.notice_routes(edges, judged):
                self.assertEqual((r[4], r[5].split(":")[0], r[6].split(":")[0]), ("no", "accepted", "T2"))
            bg.OTHER_GROUND.clear()
            self.assertEqual([r[4] for r in bg.notice_routes(edges, judged)], ["yes", "no"])
            bg.REVIEWED_291["36.2"] = ("refused", "words")
            with self.assertRaises(SystemExit):
                bg.notice_routes(edges, judged)
            bg.OTHER_GROUND.update(other)
            self.assertEqual(bg.notice_routes(edges, judged)[0][4:6], ["no", "refused: words"])          # refused, and the class stands on its other ground
        finally:
            bg.REVIEWED_291.clear()
            bg.REVIEWED_291.update(was)
            bg.OTHER_GROUND.clear()
            bg.OTHER_GROUND.update(other)

    def test_a_description_in_the_hypothesis_alone(self):
        """Codex, review of ∗35, 6.1 A: the first two had passed, the second being ∗35·48 itself. The third is ∗35·481. Without the description all three are good."""
        wide, left = "ûv̂(u∈α.uRv)", "ûv̂(uPv.v∈β)"
        for line, prop, good in (("Hp .⊃: xRy .≡. xSy", "ᗡʻP ⊂ α .⊃. R = S", "γ ⊂ α .⊃. R = S"),
                                 (f"Hp .⊃: x{{P|({wide})}}z .≡. x(P|R)z", f"ᗡʻP⊂α .⊃. P|({wide}) = P|R", f"γ⊂α .⊃. P|({wide}) = P|R"),
                                 (f"Hp .⊃: x{{({left})|R}}z .≡. x(P|R)z", f"DʻR⊂β .⊃. ({left})|R = P|R", f"γ⊂β .⊃. ({left})|R = P|R"),
                                 ("(℩x)(φx)=(℩x)(ψx) .⊃: zRy .≡. zSy", "(℩x)(φx)=(℩x)(ψx) .⊃. R = S", None)):
            for p, holds in ((prop, []), (good, ["N24"])):
                if p:
                    record = self.through(last_line=line, proposition=p, **self.SAID)
                    for k in ("11.11", "11.3", "21.43"):
                        self.assertEqual(ih.permits("35.48", k, record), holds, (line, p, k))

    def test_a_letter_is_bound_once(self):
        """Codex, review of ∗35, 6.1 B and C: the first had passed, and "f(u,v)" was refused in a line though `formula` takes it."""
        for line, prop, holds in (("x{ûû(uRu)}y .≡. xSy", "ûû(uRu) = S", False), ("x{ûv̂((∃w,w).uRw.wSv)}y .≡. xSy", "ûv̂((∃w,w).uRw.wSv) = S", False),
                                  ("x{ûv̂((w,w).uRw)}y .≡. xSy", "ûv̂((w,w).uRw) = S", False), ("Hp .⊃: xRy .≡. xSy", "(u,u).uTu .⊃. R = S", False),
                                  ("x{ûv̂(f(u,v))}y .≡. xSy", "ûv̂(f(u,v)) = S", True), ("x{ûv̂(φ(u,v))}y .≡. xSy", "ûv̂(φ(u,v)) = S", True), ("x{ûv̂(φ(u,u).uRv)}y .≡. xSy", "ûv̂(φ(u,u).uRv) = S", True)):
            self.assertEqual("N24" in ih.permits("35.1", "21.43", self.through(last_line=line, proposition=prop, **self.SAID)), holds, line)

    def test_the_limitations_are_written_out_by_their_definitions(self):
        """Codex, review of ∗35, 4: an expansion that is wrong in the same way on both sides agrees with itself."""
        for text, out in (("α↿R", "ûv̂(u∈α.uRv)"), ("R↾β", "ûv̂(uRv.v∈β)"), ("α↿R↾β", "ûv̂(u∈α.uRv.v∈β)"), ("α↑β", "ûv̂(u∈α.v∈β)"), ("(α↿R)↾β", "ûv̂(u(ŵẑ(w∈α.wRz))v.v∈β)"), ("R|α↿S", "R|(ûv̂(u∈α.uSv))"),
                          ("−α↑β", "ûv̂(u∈−α.v∈β)"), ("∸(α↑β)", "∸(ûv̂(u∈α.v∈β))"), ("α↿V̇↾β", "ûv̂(u∈α.uV̇v.v∈β)"), ("{(α ∩ β)↿(R ∩̇ S)}", "ûv̂(u∈α∩β.u(R∩̇S)v)"), ("α∩β", "α∩β"), ("P⥏α", "ûv̂(u∈α.uPv.v∈α)"),
                          ("P∩̇α↑α", "P∩̇(ûv̂(u∈α.v∈α))"), ("α↿(β↿(γ↿R))", "ûv̂(u∈α.u(ûv̂(u∈β.u(ûv̂(u∈γ.uRv))v))v)"),
                          # PM's brackets beside "|", ∗35·24 ·25 ·27. Codex, review of ∗36, 6.1 A: the second and the third had come out as S|(R↾β) and (α↿R)|(S↾β), the same relations by a theorem
                          ("α↿R|S", "(ûv̂(u∈α.uRv))|S"), ("S|R↾β", "ûv̂(u(S|R)v.v∈β)"), ("α↿R|S↾β", "ûv̂(u((ŵẑ(w∈α.wRz))|S)v.v∈β)"), ("R↾β|S", "(ûv̂(uRv.v∈β))|S"), ("P|S|R↾β", "ûv̂(u(P|S|R)v.v∈β)"),
                          ("S|(R↾β)", "S|(ûv̂(uRv.v∈β))"), ("S|R↾β∩̇T", None), ("∸S|R↾β", None), ("∸S↾β", None), ("(∸S)|R↾β", "ûv̂(u((∸S)|R)v.v∈β)"), ("∸(S|R↾β)", "∸(ûv̂(u(S|R)v.v∈β))"),
                          # a free letter is not caught (6.1 B)
                          ("(ŵ(wRu))↑β", "x̂v̂(x∈ŵ(wRu).v∈β)"), ("α↿(ŵẑ(wRu.uSz))", "x̂ŷ(x∈α.x(ŵẑ(wRu.uSz))y)")):
            if out:
                self.assertEqual(ih.canonical(ih.operand(text)[0]), ih.canonical(out), text)
            else:
                with self.assertRaises(ValueError):
                    ih.operand(text)
        for one, two, same in (("ûv̂(uRv)", "x̂ŷ(xRy)", True), ("ûv̂(uRv)", "x̂ŷ(yRx)", False), ("ûv̂(u∈ŵ(wRu).v∈β)", "x̂v̂(x∈ŵ(wRu).v∈β)", False), ("ẑ(zRu)", "ẑ(zRv)", False), ("ẑ(z∈ẑ(zRa))", "x̂(x∈ŷ(yRa))", True)):
            self.assertEqual(ih.canonical(one) == ih.canonical(two), same, (one, two))
        with self.assertRaises(ValueError):
            ih.canonical("ẑ((∃z).zRa)")
        for bad in ("R↿S", "α↾β", "α↿β", "R↑S", "α↿R↿S", "α↿", "α∩R", "R|S↾β|T", "R|α↿S↾β", "R|α↑β", "P⥏α|Q", "P⥏α⥏β", "DʻR↑β", "α↿CnvʻR"):
            with self.assertRaises(ValueError, msg=bad):
                ih.operand(bad)
        said = 'Last line: "≡. x{R | (α↿S)}z :⊃⊢. Prop" Proposition: "⊢ . (R↾α) | S = R | α↿S"'
        turned = '"[Similar proof to ∗35·13]" and no line of its own. The last line of the model, turned by us to this proposition: "x{α↿(R∩̇S)}y .≡. x{R∩̇(α↿S)}y"'
        for own, prop, holds in ((said, "(ûv̂(uRv.v∈α))|S = R|(ûv̂(u∈α.uSv))", True), (said, "(ûv̂(u∈α.uRv))|S = R|(ûv̂(uSv.v∈α))", False), (said, "(ûv̂(uRv.v∈α))|S = R|(ûv̂(uSv.v∈α))", False),
                                 (turned, "ûv̂(u∈α.u(R∩̇S)v) = R∩̇(ûv̂(u∈α.uSv))", True), (turned, "ûv̂(u(R∩̇S)v.v∈α) = R∩̇(ûv̂(uSv.v∈α))", False), ("Prop: R↾α = S", "R = S", False), ("P² = Q", "P|P = Q", True)):
            self.assertEqual(ih.written_out(own, prop), holds, (own, prop))
        wrong = {"last_line": "x{(ûv̂(u∈α.uRv))|S}z .≡. x{R|(ûv̂(uSv.v∈α))}z", "proposition": "(ûv̂(u∈α.uRv))|S = R|(ûv̂(uSv.v∈α))", "ending_form": "normalized", "ending_checked": "yes", "ending_obligations": "none"}
        self.assertEqual(ih.permits("35.354", "21.43", ih.with_evidence("p. 272: words", {**wrong, "ending_as_printed": "words without the signs"})), ["N24"])      # what passed before
        self.assertEqual(ih.permits("35.354", "21.43", ih.with_evidence("p. 272: words", {**wrong, "ending_as_printed": said})), [])

    def test_the_plural_is_written_out_by_its_definition(self):
        """∗37·01: R“β = x̂((∃y).y∈β.xRy). The two endings are those of ∗37·8 and ·81, each through T4-STEPS.csv, the record and `permits`. Codex has not reviewed this rule."""
        for text, out in (("R“β", "x̂((∃y).y∈β.xRy)"), ("P“Q“γ", "x̂((∃y).y∈ẑ((∃w).w∈γ.zQw).xPy)"), ("(R|S)“γ", "x̂((∃y).y∈γ.x(R|S)y)"), ("R“DʻS", None),
                          ("R“α∩R“β", "(x̂((∃y).y∈α.xRy))∩(ẑ((∃w).w∈β.zRw))"), ("R“(α∩β)", "x̂((∃y).y∈α∩β.xRy)"), ("α↑S̆“β", "ûv̂(u∈α.v∈ŵ((∃y).y∈β.wS̆y))"), ("(R“α)↑β", "ûv̂(u∈ŵ((∃y).y∈α.wRy).v∈β)"),
                          ("R“α↑β", None), ("P|R“α↑β", None), ("α“β", None), ("R“S", None), ("R“", None), ("“β", None), ("∸R“β", None), ("DʻR“β", None), ("CnvʻR“β", None), ("R“−α", None), ("R|S“β", None)):
            if out:
                self.assertEqual(ih.canonical(ih.operand(text)[0]), ih.canonical(out), text)
            else:
                with self.assertRaises(ValueError, msg=text):
                    ih.operand(text)
        for one, two, same in (("x̂((∃y).y∈β.xRy)", "ẑ((∃w).w∈β.zRw)", True), ("x̂((∃y).y∈β.xRy)", "x̂((∃y).y∈β.yRx)", False), ("x̂((∃y).y∈β.xRy)", "x̂((∃y).y∈β.xRz)", False), ("x̂((∃y).y∈β.xRy)", "x̂((y).y∈β.xRy)", False),
                               ("x̂((∃y).xRy)", "x̂((∃z).xRz)", True), ("x̂((∃y).xRy.⊃.xSy)", "x̂((∃z).xRz.⊃.xSz)", False), ("x̂((∃y):xRy)", "x̂((∃z):xRz)", False), ("x̂(xRa.(∃y).xRy)", "x̂(xRa.(∃z).xRz)", False)):      # where the scope is not plain the letters must be the same
            self.assertEqual(ih.canonical(one) == ih.canonical(two), same, (one, two))
        eight, one = 'Last line: "≡. x(α↑S̆“β)z :⊃⊢. Prop" Proposition: "⊢ . (α↑β) | S = α↑S̆“β"', 'turned by us to this proposition: "x{R | (α↑β)}z .≡. x{(R“α)↑β}z" Proposition: "⊢ . R | (α↑β) = (R“α)↑β"'
        for own, left, right, holds in ((eight, "(ûv̂(u∈α.v∈β))|S", "ûv̂(u∈α.v∈ŵ((∃y).y∈β.wS̆y))", True), (eight, "(ûv̂(u∈α.v∈β))|S", "ûv̂(u∈α.v∈ŵ((∃t).t∈β.wS̆t))", True), (eight, "(ûv̂(u∈α.v∈β))|S", "ûv̂(u∈α.v∈ŵ((∃y).y∈β.ySw))", False),       # by ∗31·11 besides
                                        (eight, "(ûv̂(u∈α.v∈β))|S", "ûv̂(u∈α.v∈ŵ((∃y).y∈β.wSy))", False), (eight, "(ûv̂(u∈α.v∈β))|S", "ûv̂(u∈α.v∈ŵ((y).y∈β.wS̆y))", False), (eight, "(ûv̂(u∈α.v∈β))|S", "ûv̂(u∈α.v∈ŵ((∃y).y∈α.wS̆y))", False),
                                        (one, "R|(ûv̂(u∈α.v∈β))", "ûv̂(u∈ŵ((∃y).y∈α.wRy).v∈β)", True), (one, "R|(ûv̂(u∈α.v∈β))", "ûv̂(u∈ŵ((∃y).y∈α.yRw).v∈β)", False), (one.replace("(R“α)↑β", "R“α↑β"), "R|(ûv̂(u∈α.v∈β))", "ûv̂(u∈ŵ((∃y).y∈α.wRy).v∈β)", False)):
            record = self.through(last_line=f"x{{{left}}}z.≡.x{{{right}}}z", proposition=f"{left}={right}", ending_checked="yes", ending_obligations="none", ending_form="normalized", ending_as_printed=own)
            for k in ("11.11", "21.43"):
                self.assertEqual("N24" in ih.permits("37.8", k, record), holds, (own, right, k))

    def test_a_citation_in_the_running_text_before_the_entry(self):
        """P. 308 cites ∗32·12 ·121 for the propositions after it. The graph follows them, and the audit's table must agree; Codex accepts each use (review of ∗37, 3)."""
        self.assertEqual({v[0] for v in bg.REVIEWED_TEXT.values()}, {"accepted"})
        was = dict(bg.REVIEWED_TEXT)
        bg.REVIEWED_TEXT.clear()
        self.addCleanup(bg.REVIEWED_TEXT.update, was)
        rows = bg.as_printed([dict(entry=n, page="309", citation="37.61", family="", place="demonstration") for n in ("37.702", "37.703", "37.704")])
        follows = bg.cited_by(rows)
        self.assertEqual([follows[n] for n in ("37.702", "37.703", "37.704")], [{"37.61", "32.12"}, {"37.61", "32.121"}, {"37.61"}])
        head = "number,what_the_sentence_gives,class_with_the_sentence,class_without_it,class_rests_on_it\n"
        good = {n: [bg.star(n), bg.star(c) + ", which gives E!", "EXACT-ANALOGUE", "PARTIAL", "yes"] for c, ns in bg.IN_THE_TEXT[0].items() for n in ns}
        judged = {n: {"local": "EXACT-ANALOGUE"} for n in good}

        def run(change=None, drop=None):
            with tempfile.TemporaryDirectory() as t:
                d = Path(t) / "h"
                d.mkdir()
                table = {n: list(r) for n, r in good.items() if n != drop}
                if change:
                    table["37.702"][change[0]] = change[1]
                (d / "P308-CITATIONS.csv").write_text(head + "".join(",".join(f'"{x}"' for x in r) + "\n" for r in table.values()), encoding="utf8")
                return bg.text_citations(Path(t), judged, "h")
        self.assertEqual({tuple(r[5:]) for r in run()}, {("yes", "not reviewed yet")})
        for change in ((1, "∗32·121, which"), (2, "PARTIAL"), (4, "no"), (3, "EXACT-ANALOGUE")):
            with self.assertRaises(SystemExit, msg=change):
                run(change)
        with self.assertRaises(SystemExit):
            run(drop="37.713")
        bg.REVIEWED_TEXT["37.702"] = ("refused", "words")
        try:
            with self.assertRaises(SystemExit):
                run()
            bg.REVIEWED_TEXT["37.702"] = ("accepted", "words")
            self.assertEqual(run()[0][5:], ["yes", "accepted: words"])
        finally:
            bg.REVIEWED_TEXT.clear()

    def test_the_writing_out_goes_all_the_way_from_the_table(self):
        """Codex, review of ∗36, 6.1 A to C, each through T4-STEPS.csv, the record and `permits`."""
        two = lambda a, b: (f"x{{{a}}}y .≡. x{{{b}}}y", f"{a} = {b}")
        right, wrong = "ûv̂(u(S|R)v.v∈β)", "S|(ûv̂(uRv.v∈β))"
        both, apart = "ûv̂(u((ŵẑ(w∈α.wRz))|S)v.v∈β)", "(ûv̂(u∈α.uRv))|(ûv̂(uSv.v∈β))"
        free, caught = "x̂v̂(x∈ŵ(wRu).v∈β)", "ûv̂(u∈ŵ(wRu).v∈β)"
        for own, side, holds in (("∸S | R↾β = T", "∸(ûv̂(u(S|R)v.v∈β))", False), ("∸S | R↾β = T", "ûv̂(u((∸S)|R)v.v∈β)", False), ("(∸S) | R↾β = T", "ûv̂(u((∸S)|R)v.v∈β)", True), ("S | R↾β = T", right, True), ("S | R↾β = T", wrong, False), ("S | (R↾β) = T", wrong, True), ("S | (R↾β) = T", right, False),
                                 ("α↿R | S↾β = T", both, True), ("α↿R | S↾β = T", apart, False), ("(ŵ(wRu))↑β = T", free, True), ("(ŵ(wRu))↑β = T", caught, False), ("(ŵ(wRu))↑β = T", free.replace("x", "z"), True),
                                 ("α↿(ŵẑ(wRu.uSz)) = T", "x̂ŷ(x∈α.x{ŵẑ(wRu.uSz)}y)", False), ("α↿(ŵẑ(wRu.uSz)) = T", "ûŷ(u∈α.u{ŵẑ(wRu.uSz)}y)", False)):
            line, prop = two(side, "T")
            line = line.replace("x{T}y", "xTy").replace("x{", "a{").replace("}y .", "}c .").replace("xTy", "aTc")
            record = self.through(last_line=line, proposition=prop, ending_checked="yes", ending_obligations="none", ending_form="normalized", ending_as_printed=f'Proposition: "⊢ . {own}"')
            for k in ("11.11", "21.43"):
                self.assertEqual("N24" in ih.permits("35.9", k, record), holds, (own, side, k))
        # a conditional ending, which had been refused: the hypothesis is taken off, must be the same, and may have none of the signs
        wide = "ûv̂(u∈α.uRv)"
        turned = 'proposition: "⊢ : γ ⊂ α .⊃. α↿R = S", with "[Similar proof]". The last line of the model, turned by us to this proposition: "Hp .⊃: x(α↿R)y .≡. xSy"'
        for own, prop, holds in (('Proposition: "⊢ : γ ⊂ α .⊃. α↿R = S"', f"γ ⊂ α .⊃. {wide} = S", True), ('Proposition: "⊢ : γ ⊂ α .⊃. α↿R = S"', f"α ⊂ γ .⊃. {wide} = S", False),
                                 ('Proposition: "⊢ . α↿R = S"', f"γ ⊂ α .⊃. {wide} = S", False), (turned, f"γ ⊂ α .⊃. {wide} = S", True), (turned, f"γ = α .⊃. {wide} = S", False),
                                 (turned.replace('"Hp .⊃:', '"γ = α .⊃:'), f"γ = α .⊃. {wide} = S", False), (turned.replace('"Hp .⊃: x(α↿R)y', '"x(α↿R)y'), f"{wide} = S", False), (turned.replace("xSy", "ySx"), f"γ ⊂ α .⊃. {wide} = S", False),
                                 (turned.replace('"Hp .⊃:', '"γ ⊂ α .⊃:'), f"γ ⊂ α .⊃. {wide} = S", True),
                                 (turned.replace("γ ⊂ α .⊃. ", ""), f"γ ⊂ α .⊃. {wide} = S", False), ('Proposition: "⊢ : γ ⊂ α .⊃. α↿R = S"', "γ ⊂ α .⊃. ûv̂(uRv.v∈α) = S", False),
                                 ('Proposition: "⊢ : γ↿R = T .⊃. α↿R = S"', f"ûv̂(u∈γ.uRv) = T .⊃. {wide} = S", False), ('Proposition: "⊢ : DʻR ⊂ α .⊃. α↿R = S"', f"DʻR ⊂ α .⊃. {wide} = S", False)):
            record = self.through(last_line=f"Hp .⊃: x{{{wide}}}y .≡. xSy" if "v̂(u∈α" in prop else "Hp .⊃: x{ûv̂(uRv.v∈α)}y .≡. xSy", proposition=prop, ending_checked="yes", ending_obligations="none",
                                  ending_form="normalized", ending_as_printed=own)
            self.assertEqual("N24" in ih.permits("35.9", "11.3", record), holds, (own, prop))

    def test_a_step_is_no_proof_of_its_own(self):
        """∗36·33 names `join22`, which joins its two equations and needs nothing of what is behind the route."""
        info = {(n, "x"): {"kind": "theorem", "val": [(v, "x") for v in vs]} for n, vs in {"route": ["mid"], "mid": ["step"], "step": [], "other": ["else"], "else": []}.items()}
        L = type("L", (), {"info": info})
        self.assertEqual(bg.whole_proofs(L, ["route", "step", "other"]), ["route", "other"])
        self.assertEqual(bg.whole_proofs(L, ["step"]), ["step"])

    def test_a_use_that_was_refused_carries_no_class(self):
        """Codex, review of ∗35, 6.2: "reviewed" alone must not keep a class."""
        edges = [("reading", "∗34·3", "∗21·43", "", "", "", "left out, as PM announce (T4)", self.END)]
        was = dict(bg.REVIEWED_ENDINGS)
        try:
            bg.REVIEWED_ENDINGS["34.3"] = ("accepted", "words")
            self.assertEqual(bg.notice_routes(edges, {"34.3": {"local": "EXACT"}})[0][5], "accepted: words")
            for verdict, local, stops in (("refused", "EXACT", True), ("refused", "PARTIAL", False), ("reviewed", "EXACT", True)):
                bg.REVIEWED_ENDINGS["34.3"] = (verdict, "words")
                if stops:
                    with self.assertRaises(SystemExit):
                        bg.notice_routes(edges, {"34.3": {"local": local}})
                else:
                    self.assertEqual(bg.notice_routes(edges, {"34.3": {"local": local}})[0][4:], ["no", "refused: words", ""])
        finally:
            bg.REVIEWED_ENDINGS.clear()
            bg.REVIEWED_ENDINGS.update(was)

    def test_the_graph_lists_what_rests_on_a_notice(self):
        """Codex, review of ∗34, 4.4: the first classes that rest on p. 272 are to be reviewed one by one."""
        e = lambda n, k, note: ("reading", n, k, "", "", "", "left out, as PM announce (T4)", note)
        edges = [e("∗34·3", "∗21·43", self.END), e("∗34·3", "∗11·11", self.END), e("∗34·31", "∗21·43", self.END), e("∗34·3", "∗20·43", "p. 221: words"), e("∗32·14", "∗20·57", self.MOVE)]
        judged = {"34.3": {"local": "EXACT"}, "34.31": {"local": "PARTIAL"}, "32.14": {"local": "RECONSTRUCTED"}}
        self.assertEqual(bg.notice_routes(edges, judged), [["257", "∗32·14", "∗20·57", "RECONSTRUCTED", "yes", "", ""], ["272", "∗34·3", "∗11·11 ∗21·43", "EXACT", "yes", "not reviewed yet", ""],
                                                           ["272", "∗34·31", "∗21·43", "PARTIAL", "no", "", ""]])

    def test_the_evidence_goes_from_the_table_to_the_graph(self):
        with tempfile.TemporaryDirectory() as t:
            d = Path(t) / "h/star32"
            d.mkdir(parents=True)
            (d / "ROUTE-CLASSES.csv").write_text("number,uncited\n∗32·14,\n", encoding="utf8")
            (d / "TACIT-STEPS.csv").write_text("number\n", encoding="utf8")
            (d / "T4-STEPS.csv").write_text("number,derivation,lean_lemma,rule,page,authority,scope,identity,identity_between,property_transferred\n∗32·14,∗20·57,move,T4,257,words,s,Rʻy = x̂(xRy),classes,∃!\n", encoding="utf8")
            was, bg.older_readings = bg.older_readings, lambda root: []
            try:
                (e,) = bg.readings(Path(t), ["h/star32"])
            finally:
                bg.older_readings = was
            self.assertEqual(ih.permits("32.14", "20.57", e[7]), ["N22"])
            self.assertEqual(ih.permits("32.14", "20.57", ih.parted(e[7])[0]), [])

    def test_the_analogies_carry_only_what_the_model_leaves_out(self):
        good = [("22.64", "20.43", "p. 221"), ("23.64", "21.43", "the model ∗22·64 has it")]
        self.assertEqual(ih.not_carried(good), [])
        for bad in (good[1:], good + good[1:], [good[0], ("23.64", "21.43", "the model ∗22·6 has it")], [good[0], ("23.64", "21.43", "the model ∗22·641 has it")], [good[0], ("23.64", "23.33", good[1][2])]):
            self.assertTrue(ih.not_carried(bad), bad)


class Readings(unittest.TestCase):
    """b (∗23) has the model a (∗22). a leaves out p; b leaves out q, the counterpart. In b the citation c of a is replaced by d."""
    HEAD = "number,local_class,printed_citations,discharged_by_definition,uncited,citations_substituted,inherited_class,inherits,inherited_class_with_omitted,inherits_with_omitted,inherited_class_substituted,inherits_substituted,inherited_class_substituted_with_omitted,inherits_substituted_with_omitted\n"
    A = "number,local_class,printed_citations,discharged_by_definition,uncited\n∗22·9,EXACT,∗22·1,,\n∗22·1,EXACT,,,\n∗20·1,PARTIAL,,,\n∗21·1,PARTIAL,,,\n∗23·1,RECONSTRUCTED,,,\n"
    B = "∗23·9,EXACT-ANALOGUE,∗22·9,,,∗23·1,{},{},{},{},{},{},{},{}\n"
    GOOD = ("EXACT", "", "PARTIAL", "∗20·1", "RECONSTRUCTED", "∗23·1", "PARTIAL", "∗21·1")
    T4 = "number,derivation,lean_lemma,rule,page,authority,scope\n"

    def result(self, fields):
        with tempfile.TemporaryDirectory() as t:
            for d, classes, left in (("h/a", self.A, "∗22·9,∗20·1"), ("h/b", self.HEAD + self.B.format(*fields), "∗23·9,∗21·1")):
                (Path(t) / d).mkdir(parents=True)
                (Path(t) / d / "ROUTE-CLASSES.csv").write_text(classes, encoding="utf8")
                (Path(t) / d / "TACIT-STEPS.csv").write_text("number\n", encoding="utf8")
                (Path(t) / d / "T4-STEPS.csv").write_text(self.T4 + left + ",x,T4,221,w,s\n", encoding="utf8")
            was, bg.older_readings = bg.older_readings, lambda root: []
            try:
                rows, out = bg.apart(Path(t), ["h/a", "h/b"])
            finally:
                bg.older_readings = was
            return out, bg.check_inherited(rows, out)

    def test_the_five_are_different(self):
        out, bad = self.result(self.GOOD)
        self.assertEqual(bad, [])
        self.assertEqual({k: v[2] for k, v in out["23.9"].items()}, {"printed": set(), "with_omitted": {"20.1"}, "substituted": set(),
                                                                    "substituted_with_omitted": {"21.1"}, "combined": {"20.1", "21.1"}})

    def test_a_wrong_class_or_source_is_found_in_every_field(self):
        """Codex's second look, 4.2: the fields with the omitted references were not looked at."""
        for i, name in enumerate(k for k in bg.READINGS if k != "combined"):
            for at, wrong in ((2 * i, "UNRESOLVED"), (2 * i + 1, "∗22·1 ∗20·1 ∗21·1")):
                fields = list(self.GOOD)
                fields[at] = wrong
                self.assertEqual(self.result(fields)[1], [("23.9", name)], (name, wrong))

    def test_a_missing_field_is_found(self):
        """Codex's review of ∗30, 8.2: a field was checked only if it was there."""
        with tempfile.TemporaryDirectory() as t:
            d = Path(t) / "h/b"
            d.mkdir(parents=True)
            head = self.HEAD.strip().split(",")
            row = self.B.format(*self.GOOD).strip().split(",")
            def write(name, without=()):
                keep = [i for i, c in enumerate(head) if c not in without]
                (d / name).write_text("\n".join(",".join(x[i] for i in keep) for x in (head, row)) + "\n", encoding="utf8")
            fields = [c for k, p in bg.READINGS.items() if k != "combined" for c in p]
            write("ROUTE-CLASSES.csv")
            self.assertEqual(bg.check_columns(Path(t), ["h/b"]), [])
            for c in [*fields, "citations_substituted"]:
                write("ROUTE-CLASSES.csv", [c])
                self.assertEqual(bg.check_columns(Path(t), ["h/b"]), [("h/b", "ROUTE-CLASSES.csv", c)])
            write("ROUTE-CLASSES.csv")
            # ∗30 and later undertake all four, and so does an audit that has one of them (Codex's second review of ∗30)
            for row[0], drop, lost in (("∗30·1", bg.READINGS["substituted_with_omitted"], 2), ("∗24·1", ("inherits_substituted",), 1), ("∗24·1", [c for c in fields if "substituted" in c], 0)):
                write("ROUTE-CLASSES.csv", [*drop, "citations_substituted"])
                late = [("h/b", "ROUTE-CLASSES.csv", "citations_as_printed")] * row[0].startswith("∗30")
                self.assertEqual(bg.check_columns(Path(t), ["h/b"]), [("h/b", "ROUTE-CLASSES.csv", c) for c in drop][:lost] + late, row[0])
            row[0] = "∗23·9"
            write("ROUTE-CLASSES.csv")
            for c in fields:
                write("INHERITED-FIDELITY.csv", [c])
                self.assertEqual(bg.check_columns(Path(t), ["h/b"]), [("h/b", "INHERITED-FIDELITY.csv", c)])

    def test_a_difference_of_sources_must_come_from_a_model(self):
        """Codex, review of ∗31, 5: a changed list of deciding routes had passed at a route that goes back to no model."""
        rows = {n: {"local_class": c, **({"citations_substituted": ""} if n == "25.1" else {})} for n, c in
                (("20.1", "PARTIAL"), ("21.1", "PARTIAL"), ("24.1", "EXACT"), ("25.1", "EXACT-ANALOGUE"), ("31.1", "EXACT"), ("31.2", "EXACT"))}
        base = {"20.1": set(), "21.1": set(), "24.1": {"20.1"}, "31.1": {"25.1"}, "31.2": {"20.1"}}
        g = {"printed": {**base, "25.1": {"24.1"}}, "substituted": {**base, "25.1": {"21.1"}}}
        g.update(with_omitted=g["printed"], substituted_with_omitted=g["substituted"], combined={**base, "25.1": {"24.1", "21.1"}})
        p, q = {"20.1"}, {"21.1"}
        say = lambda a, b, c: {k: ("PARTIAL", v, v) for k, v in zip(("printed", "with_omitted", "substituted", "substituted_with_omitted", "combined"), (a, a, b, b, c))}
        none = {k: ("none", set(), set()) for k in g}
        out = {"20.1": none, "21.1": none, "24.1": say(p, p, p), "25.1": say(p, q, p | q), "31.1": say(p, q, p | q), "31.2": say(p, p, p)}
        self.assertEqual(bg.check_sources(rows, g, out), [])
        for n, wrong in (("31.2", ("PARTIAL", p | q, p)), ("31.2", ("PARTIAL", p, p | q)), ("31.1", ("PARTIAL", p, p)), ("31.1", ("EXACT", p | q, p | q))):
            self.assertEqual(bg.check_sources(rows, g, {**out, n: {**out[n], "combined": wrong}}), [(n, "with_omitted", "combined")])
        stray = {**g, "combined": {**g["combined"], "31.2": {"20.1", "21.1"}}}
        self.assertIn(("31.2", "with_omitted", "combined"), bg.check_sources(rows, stray, {**out, "31.2": say(p, p, p | q)}))

    def test_the_sources_of_the_combined_reading_are_not_those_of_the_audit(self):
        fields = list(self.GOOD)
        fields[3] = "∗20·1 ∗21·1"
        self.assertEqual(self.result(fields)[1], [("23.9", "with_omitted")])


class Importing(unittest.TestCase):
    """No row of the audits is dropped or relabelled in silence."""

    def test_whose_step_it_is(self):
        for who, says in ((None, "tacit"), ("PM", "tacit"), ("PM, in the model", "tacit"), ("ours: x is free in PM", "in Lean only")):
            self.assertTrue(bg.asked({"number": "n", "asked_by": who}).startswith(says), who)
        with self.assertRaises(SystemExit):
            bg.asked({"number": "n", "asked_by": "someone"})

    def test_a_derivation_without_a_number_stops_the_build(self):
        self.assertEqual(bg.derived_from({"number": "a", "derivation": "∗20·43; T3-07 (or T3-10); ∗20·43"}), ["∗20·43"])
        with self.assertRaises(SystemExit):
            bg.derived_from({"number": "b", "derivation": "turned round and joined, as above"})


class PrintedCitations(unittest.TestCase):
    """The citations of an audit against the index of the transcription (Codex's review of PR #230)."""
    INDEX = [dict(entry="30.1", page="1", citation=c, family="", place=p) for c, p in (("14.1", "demonstration"), ("30.01", "definition"), ("Comm", "demonstration"), ("14.5", "prose"))] + \
        [dict(entry="30.2", page="1", citation="Imp", family="", place="demonstration")]

    def differences(self, cited, lines=None):
        with tempfile.TemporaryDirectory() as t:
            d = Path(t) / "h/star30"
            d.mkdir(parents=True)
            (d / "ROUTE-CLASSES.csv").write_text(f"number,printed_citations,discharged_by_definition\n∗30·1,{cited},\n", encoding="utf8")
            if lines:
                (d / "CONCORDANCE.csv").write_text(f"number,citation_as_printed_or_what_is_added\n∗30·1,{lines}\n", encoding="utf8")
            return [(b, c) for _, _, b, c in bg.audited_citations(Path(t), self.INDEX, ["h/star30"])]

    def test_a_lost_or_an_added_citation_is_found(self):
        self.assertEqual(self.differences("∗14·1 ∗30·01", "∗14·1 . Comm . (∗30·01)"), [])
        self.assertEqual(self.differences("∗14·1"), [(set(), {"30.01"})])
        self.assertEqual(self.differences("∗14·1·5 ∗30·01"), [({"14.5"}, set())])
        self.assertEqual(self.differences("∗14·1 ∗30·01", "∗14·1 . (∗30·01)"), [(set(), {"Comm"})])
        self.assertEqual(self.differences("∗14·1 ∗30·01", "∗14·1 . Comm . Imp . (∗30·01)"), [({"Imp"}, set())])

    def test_the_full_list_of_an_audit_is_compared(self):
        """Codex's second review of ∗30, 1.5: a citation lost from `citations_as_printed` alone had passed."""
        for full, gives in (("∗14·1 Comm ∗30·01", []), ("∗14·1 Comm", [(set(), {"30.01"})]), ("", [(set(), {"14.1", "30.01", "Comm"})]),
                            ("∗14·1 ∗30·01", [(set(), {"Comm"})]), ("∗14·1·5 Comm ∗30·01", [({"14.5"}, set())])):
            with tempfile.TemporaryDirectory() as t:
                d = Path(t) / "h/star30"
                d.mkdir(parents=True)
                (d / "ROUTE-CLASSES.csv").write_text(f"number,printed_citations,discharged_by_definition,citations_as_printed\n∗30·1,∗14·1 Comm,∗30·01: dis,{full}\n", encoding="utf8")
                self.assertEqual([(b, c) for _, _, b, c in bg.audited_citations(Path(t), self.INDEX, ["h/star30"])], gives, full)

    def test_a_number_that_pm_corrected_themselves(self):
        """∗31·16: the page has ∗21·35 twice, PM's errata of 1912 have ∗23·35 for both, and the transcription has one of each. The audit
        must follow the corrected number and list the printed one."""
        row = dict(entry="31.16", page="253", family="", place="demonstration")
        index = [dict(row, citation=c) for c in ("31.131", "23.35", "21.35", "11.11", "21.43")]
        self.assertNotIn("21.35", bg.cites_in_proof(index)["31.16"])
        right, printed = "∗31·131 ∗23·35 ∗11·11 ∗21·43", "∗31·131 ∗21·35 ∗11·11 ∗21·43"
        for follows, full, wrong in ((right, printed, 0), (printed, printed, 1), (right, right, 1)):
            with tempfile.TemporaryDirectory() as t:
                d = Path(t) / "h/star31"
                d.mkdir(parents=True)
                (d / "ROUTE-CLASSES.csv").write_text(f"number,printed_citations,discharged_by_definition,citations_as_printed\n∗31·16,{follows},(∗23·04): dis,{full}\n", encoding="utf8")
                self.assertEqual(len(bg.audited_citations(Path(t), index, ["h/star31"])), wrong, (follows, full))

    def test_a_model_that_pm_name_in_a_note(self):
        """∗32·31 to ·35: the note after ∗32·35 prints ∗32·2, and PM's errata of 1912 have ∗32·3."""
        index = [dict(entry="32.31", page="259", citation="", family="", place="none")]
        for follows, full, wrong in (("∗32·3 (similar proof)", "∗32·2, in the note below", 0), ("∗32·2", "∗32·2", 1), ("∗32·3", "∗32·3", 1), ("∗32·3", "", 1)):
            with tempfile.TemporaryDirectory() as t:
                d = Path(t) / "h/star32"
                d.mkdir(parents=True)
                (d / "ROUTE-CLASSES.csv").write_text(f'number,printed_citations,discharged_by_definition,citations_as_printed\n∗32·31,{follows},,"{full}"\n', encoding="utf8")
                self.assertEqual(len(bg.audited_citations(Path(t), index, ["h/star32"])), wrong, (follows, full))

    def test_the_later_sections_are_covered(self):
        self.assertLessEqual({"handover/star30", "handover/star31", "handover/star32", "handover/star33", "handover/star34", "handover/star35", "handover/star36", "handover/star37"}, set(bg.AUDITED))

    def test_the_figures_without_the_uses_that_wait_for_review(self):
        j = lambda **k: {n: {"local": c} for n, c in k.items()}
        judged, follow = j(a="EXACT", b="EXACT", c="EXACT", d="PARTIAL", e="EXACT"), {"b": {"a"}, "c": {"d"}}
        self.assertEqual(ih.without(judged, follow, {}, set()), (4, 1, 1))
        self.assertEqual(ih.without(judged, follow, {"e": {"d"}}, {"a"}), (3, 2, 3))

    def test_an_exchange_is_forced_cited_or_a_gap(self):
        row, gap = lambda n, d: dict(number=n, direction_in_pm=d), {("∗34·28", "11.2")}
        self.assertIsNone(bg.exchange(row("∗34·3", "a cited proposition"), set(), {})[0])
        self.assertIn("a gap", bg.exchange(row("∗34·28", '"Similar proof", to ∗34·27'), gap, {})[0])
        self.assertIn("forced", bg.exchange(row("∗33·264", '"Similar proof"'), gap, {})[0])
        self.assertIn("forced", bg.exchange(row("∗20·701", "the same"), gap, {})[0])
        # Codex, review of ∗35, 6.4: the second and the third had passed as forced. A gap is known for the route only, so it may have one row, and only ∗11·2
        for bad in (("∗34·55", "none"), ("∗34·55", ""), ("∗34·55", "rubbish"), ("∗34·55", "Similar"), ("∗34·28", "none", 2), ("∗34·9", "none")):
            with self.assertRaises(SystemExit, msg=bad):
                bg.exchange(row(*bad[:2]), gap | {("∗34·9", "11.23")}, {}, [row(*bad[:2])] * (bad[2] if len(bad) > 2 else 1))

    def test_an_exchange_with_its_own_number_and_authority(self):
        row = lambda n, by, authority, i="1": dict(number=n, direction_in_pm="", occurrence=i, exchanged_by=by, authority=authority)
        gaps, like = {("∗37·1", "11.23")}, {"∗35·672", "∗37·1", "∗37·2"}
        printed = {"∗35·671": {"∗11·23"}, "∗35·672": {"∗35·671"}, "∗37·1": {"∗35·671"}, "∗37·2": {"∗35·66"}, "∗37·3": {"∗35·671"}}
        two = [row("∗37·1", "∗11·23", "none"), row("∗37·1", "∗11·23", "directed analogy to ∗35·671", "2")]          # one theorem, uncited at one place and directed at the other
        for r, what, by, rows in ((row("∗35·671", "∗11·23", "cited"), None, "∗11·23", ()), (row("∗35·672", "∗11·23", "cited in the model ∗35·671"), None, "∗11·23", ()),
                                  (two[0], "a gap", "∗11·23", two), (two[1], "forced", "∗11·23", two), (row("∗37·2", "∗11·2", "directed analogy to ∗35·66"), "forced", "∗11·2", ())):
            got = bg.exchange(r, gaps, printed, rows, like)
            self.assertEqual((got[0] is None, got[1]), (what is None, by))
            self.assertIn(what or "", got[0] or "")
        # Codex, review of ∗36, 6.5 B: a route with no model, a wrong model that happens to cite the exchange, and a proposition that exchanges nothing had passed
        for r in (row("∗37·3", "∗11·2", "directed analogy to ∗35·671"), row("∗37·3", "∗11·23", "cited in the model ∗35·671"), row("∗37·2", "∗11·23", "cited in the model ∗35·671"), row("∗37·2", "∗36·11", "directed analogy to ∗35·66"),
                  row("∗37·2", "∗11·2", "directed analogy"), row("∗37·2", "∗11·2", "directed analogy to ∗35·671"), two[1], row("∗35·672", "∗11·23", "cited"), row("∗35·671", "∗11·2", "cited"),
                  row("∗35·671", "∗11·23", "cited") | {"order_before": "(y,z)"}, row("∗37·2", "∗11·2", "directed analogy to ∗35·66") | {"order_before": "(∃y,z)"},
                  row("∗37·1", "∗11·2", "none"), row("∗35·671", "∗11·23", ""), row("∗35·671", "∗11·23", "forced"), row("∗35·671", "", "cited"), row("∗35·671", "∗11·23", "cited", "")):
            with self.assertRaises(SystemExit, msg=r):
                bg.exchange(r, gaps, printed, [r], like)

    def test_an_omission_without_a_number_stays_beside_those_with_one(self):
        """Codex, review of ∗35, 6.5: at ∗35·26 the replacement of equals under a limitation was lost, since ∗21·22 and ∗21·43 are wanting too."""
        row = lambda **more: {"number": "∗35·26", "uncited": "∗21·43; and equals under ↾β", "printed_citations": "", "discharged_by_definition": "", "uncited_numbers": "∗21·43", **more}
        ks, rest = bg.uncited_in(row(uncited_other="equals under ↾β"))
        self.assertEqual((ks, rest), (["21.43"], "equals under ↾β"))
        self.assertEqual(im.grounds({"∗21·43"}, rest, ""), {"∗21·43", "equals under ↾β"})
        self.assertEqual(bg.uncited_in(row(uncited_other="none")), (["21.43"], ""))
        for bad in (row(), row(uncited_other=" ")):
            with self.assertRaises(SystemExit):
                bg.uncited_in(bad)

    def test_supposing_a_proof_brings_what_it_cites(self):
        """Codex, review of ∗35, 5: ∗35·87 seemed to inherit EXACT when ∗35·103 was called EXACT and ∗21·3 left out."""
        judged = {"35.87": {"local": "EXACT"}, "35.103": {"local": "UNRESOLVED"}, "21.3": {"local": "EXACT-ANALOGUE"}}
        follow = {"35.87": {"35.103"}}
        self.assertEqual(ih.supposing(judged, follow, None, {"35.103": set()})["35.87"], "EXACT")
        self.assertEqual(ih.supposing(judged, follow, None, {"35.103": {"21.3"}}), {"35.87": "EXACT-ANALOGUE", "35.103": "EXACT-ANALOGUE"})
        self.assertEqual((judged["35.103"]["local"], follow), ("UNRESOLVED", {"35.87": {"35.103"}}))

    def test_a_model_that_the_audit_does_not_name_is_reported(self):
        """Codex, review of ∗34, 5: a reference put into the text at ∗34·26 was reported by nothing."""
        row = lambda n, k, place="prose": dict(entry=n, page="271", citation=k, place=place)
        known = [row(*x) for x in bg.REMARKS]
        judged = {"34.26": {"basis": "as in"}, "14.112": {"basis": "as in"}, "34.2": {"basis": "lines"}, "34.9": {"basis": "references"}}
        named = {"34.26": {"34.25"}}
        for more, open_ in (([], []), ([row("34.26", "34.23")], [("34.26", "34.23")]), ([row("34.26", "34.25")], []), ([row("34.26", "Transp")], [("34.26", "Transp")]),
                            ([row("34.2", "34.1", "demonstration"), row("34.2", "34.23")], []), ([row("34.9", "34.23")], [("34.9", "34.23")]), ([row("33.1", "33.2")], [])):
            table, got = bg.prose_references(known + more, judged, named)
            self.assertEqual(got, open_, more)
            self.assertEqual(sum(r[4] == "NOT CLASSIFIED" for r in table), len(open_))
        self.assertEqual(bg.prose_references(known[1:], judged, named)[1], [("14.112", "14.03")])       # a remark that the text no longer has

    def test_a_remark_after_a_similar_proof_is_no_model(self):
        """P. 271: "[Similar proof] The above two forms of the distributive law, and the associative law (∗34·21), are the only ones"."""
        cites = [dict(entry="34.26", citation="34.21", place="prose"), dict(entry="32.35", citation="32.3", place="prose"), dict(entry="32.36", citation="32.3", place="prose")]
        judged = {"34.26": {"basis": "as in"}, "32.35": {"basis": "as in"}, "32.36": {"basis": "lines"}}
        self.assertEqual(bg.models_in_the_text(cites, judged, {"34.26": ["34.25"], "32.35": ["32.3"], "32.36": ["32.3"]}), [("32.35", "32.3")])

    def test_what_the_page_has_is_read_from_a_column_of_its_own(self):
        """Codex, review of ∗33, 6.1: ∗33·34 has "uncited: ∗22·44, by Syll" in the prose of its list by lines, and ∗33·32 prints Transp. What is said to be printed must
        be what the index has, both ways, whatever the prose says and whatever the other list has."""
        index = [dict(entry="33.32", page="266", citation=c, family="2.05" if "." not in c else "", place="demonstration") for c in ("24.13", "Transp")] + [dict(entry="1.1", page="1", citation="Syll", family="2.05", place="demonstration")]
        for prose, here, wrong in (("∗24·13; uncited: ∗22·44, by Syll", ("∗24·13", "Transp"), 0), ("Transp, R | S", ("∗24·13", "none"), 1), ("uncited: Transp", ("∗24·13 Transp", "none"), 0),
                                   ("", ("∗24·13 Transp", "Syll"), 1), ("", ("∗24·13 Transp ∗22·44", "none"), 1), ("", ("∗24·13 Transp", ""), 1), ("∗24·13 Transp", ("none", "none"), 1)):
            with tempfile.TemporaryDirectory() as t:
                d = Path(t) / "h/star33"
                d.mkdir(parents=True)
                (d / "ROUTE-CLASSES.csv").write_text("number,printed_citations,discharged_by_definition\n∗33·32,∗24·13 Transp,\n", encoding="utf8")
                (d / "CONCORDANCE.csv").write_text("number,citation_as_printed_or_what_is_added,printed_here\n" + "".join(f'∗33·32,"{prose}",{x}\n' for x in here), encoding="utf8")
                self.assertEqual(len(bg.audited_citations(Path(t), index, ["h/star33"])), wrong, (prose, here))
                # "Proof as in" another number: no line is PM's, so no line may be given as printed
                (d / "ROUTE-CLASSES.csv").write_text("number,basis,printed_citations,discharged_by_definition\n∗33·32,as in,∗24·13 Transp,\n", encoding="utf8")
                self.assertEqual(len(bg.audited_citations(Path(t), index, ["h/star33"])), 0 if set(here) == {"none"} else 1, (prose, here))


class Committed(unittest.TestCase):
    """The committed tables agree with one another."""

    @classmethod
    def setUpClass(cls):
        cls.t = {f: bg.table(GRAPH, f + ".csv") for f in ("nodes", "declarations", "edges", "citation-status", "printed-citations", "fidelity", "impact-partial", "impact-routes", "impact-unaudited", "sensitivity-pairs", "sensitivity-sets", "inheritance-readings", "audit-steps")}

    def test_layers(self):
        self.assertEqual({e["layer"] for e in self.t["edges"]}, {"printed", "lean", "reading", "assumption", "extension", "strength", "instance"})

    def test_ends_are_nodes(self):
        nodes = {n["number"] for n in self.t["nodes"]}
        for e in self.t["edges"]:
            if e["layer"] not in ("printed", "reading", "instance"):
                self.assertIn(e["source"], nodes)
            if e["layer"] == "lean":
                self.assertTrue(e["target"] in nodes, e)

    def test_no_proof_is_claimed_for_an_underivable_proposition(self):
        """An underivability result is in its own layer; it is never a Lean result for the number."""
        self.assertFalse([d for d in self.t["declarations"] if d["declaration"].startswith("M2.SectionB.Hist.")])
        self.assertEqual(sum(e["layer"] == "strength" for e in self.t["edges"]), 98)

    def test_local_and_inherited_class_are_kept_apart(self):
        """The class of a node is the local one, and an inherited class never replaces it."""
        shown = {n["number"]: n["class_cc126"] for n in self.t["nodes"] if n["class_cc126"]}
        self.assertEqual(shown, {f["number"]: f["local_class"] for f in self.t["fidelity"]})
        self.assertTrue(all(f["inherited_class"] and f["standard"] in ("2.1", "2.2", "2.3") and (f["basis"] in ("lines", "references", "as in") or (f["basis"], f["local_class"]) == ("nothing printed", "UNRESOLVED")) for f in self.t["fidelity"]))

    def test_the_impact_agrees_with_the_audits(self):
        fid = {f["number"]: f for f in self.t["fidelity"]}
        for r in self.t["impact-routes"]:
            f = fid[r["number"]]
            self.assertEqual((bool(r["partial_behind_it"]), bool(r["partial_behind_it_combined"])),
                             tuple(f[c] == "PARTIAL" or f[c] == "UNRESOLVED" and r[w] == "PARTIAL and UNRESOLVED behind it"
                                   for c, w in (("inherited_class", "standing"), ("inherited_class_with_omitted", "standing_combined"))), r["number"])
            # the weakest class decides: whatever goes back to an UNRESOLVED route inherits UNRESOLVED and nothing else does (Codex, review of ∗33, 2.5)
            self.assertEqual("UNRESOLVED" in r["standing"], f["inherited_class"] == "UNRESOLVED", r["number"])

    def test_the_two_figures_are_those_of_the_audits(self):
        exact = [f for f in self.t["fidelity"] if f["local_class"] == "EXACT"]
        a, b = (sum(f[c] == "PARTIAL" for f in exact) for c in ("inherited_class", "inherited_class_with_omitted"))
        self.assertIn(f"| **{a} of {len(exact)}** | **{b} of {len(exact)}** |", (GRAPH / "INHERITED-FIGURES.md").read_text(encoding="utf8"))

    def test_what_is_left_out_has_a_notice_that_reaches_it(self):
        """Each notice has its place, its targets and its authority. The general analogies carry it to ∗23 and ∗25 alone."""
        for e in self.t["edges"]:
            if e["layer"] == "reading" and e["how"].startswith("left out"):
                self.assertTrue(ih.permits(bg.num(e["source"]), bg.num(e["target"]), e["note"]), (e["source"], e["target"]))

    def test_what_is_carried_over_is_left_out_in_the_model(self):
        left = [(bg.num(e["source"]), bg.num(e["target"]), e["note"]) for e in self.t["edges"] if e["layer"] == "reading" and e["how"].startswith("left out")]
        self.assertTrue(any(n.startswith("25.") for n, _, _ in left))
        self.assertEqual(ih.not_carried(left), [])

    def test_the_readings_are_the_same_as_their_sources_elsewhere(self):
        """Codex's second look at CC-190, 4.1: a list of sources is compared with one of the same definition."""
        mine = {r["number"]: r for r in self.t["inheritance-readings"]}
        self.assertEqual(set(mine), {f["number"] for f in self.t["fidelity"]})
        for f in self.t["fidelity"]:
            r = mine[f["number"]]
            self.assertEqual((f["inherited_class"], f["inherited_class_with_omitted"]), (r["printed_class"], r["with_omitted_class"]), f["number"])
        more = set()
        for f in self.t["impact-routes"]:
            r = mine[f["number"]]
            self.assertEqual((f["partial_behind_it"], f["partial_behind_it_combined"]), (r["printed_partial"], r["combined_partial"]), f["number"])
            if r["with_omitted_partial"] != r["combined_partial"]:
                more.add(f["number"])
        # Outside ∗23 and ∗25 only what goes back to them can differ, and only in the sources.
        self.assertEqual({n for n in more if n[:3] not in ("∗23", "∗25")}, {"∗31·23", "∗31·24", "∗31·5", "∗33·32", "∗33·33", "∗33·34", "∗34·73", "∗35·471"})     # they go back to ∗23 or ∗25
        for n in more:
            self.assertEqual(mine[n]["with_omitted_class"], mine[n]["combined_class"], n)

    def test_the_differences_at_star_31_are_these(self):
        """Codex, review of ∗31, 5: the numbers themselves, and not only which routes differ."""
        mine = {r["number"]: r for r in self.t["inheritance-readings"]}
        old, new = {"∗20·13", "∗20·14"}, {"∗20·14", "∗21·13", "∗21·14"}
        for n in ("∗31·23", "∗31·24", "∗31·5"):
            for name, gives in (("printed", old), ("with_omitted", old), ("substituted", new), ("substituted_with_omitted", new), ("combined", old | new)):
                self.assertEqual(mine[n][name + "_class"], "PARTIAL")
                for what in ("decided_by", "partial"):
                    self.assertEqual(set(mine[n][f"{name}_{what}"].split()), gives, (n, name, what))

    def test_nothing_is_reckoned_from_a_slip_of_the_transcription(self):
        """Codex's review of CC-190, F2: ∗24·411 stood behind ∗24·42, where the page has ∗24·41."""
        printed = {(e["source"], e["target"]): e["role_or_place"] for e in self.t["edges"] if e["layer"] == "printed"}
        st = lambda k: "∗" + k.replace(".", "·")
        for (n, right), wrong in bg.ON_THE_PAGE.items():
            self.assertEqual(printed[st(n), st(right)], "demonstration")
            if wrong:
                self.assertEqual(printed[st(n), st(wrong)], bg.SLIP)
                self.assertNotIn(wrong, bg.cited_by(bg.as_printed(self.t["printed-citations"]))[n])
        for n, wrong in bg.SUPERSEDED:
            self.assertEqual(printed[st(n), st(wrong)], bg.PUT_RIGHT)
            self.assertNotIn(wrong, bg.cited_by(bg.as_printed(self.t["printed-citations"]))[n])
        self.assertNotIn("∗24·411", {r["number"]: r for r in self.t["impact-routes"]}["∗24·42"]["partial_behind_it_combined"].split())

    def edge_rows(self):
        return [tuple(e.values()) for e in self.t["edges"]]

    def test_every_step_of_the_audits_has_its_edge(self):
        """Codex's two reviews of CC-190 (F3, 4.3). Each step counts with its source, target, rule, whose it is and its lemma, and as often as
        it occurs. `audit-steps.csv` is made from the tables of the audits, without the code that makes the edges."""
        asks = {(r["number"], r["rests_on"], r["rule"], r["whose_step"], r["lean_lemma"]): int(r["times"]) for r in self.t["audit-steps"]}
        self.assertEqual(asks, dict(bg.steps_in(self.edge_rows())))
        self.assertFalse([k for k in asks if k[0].startswith(("∗24·", "∗25·")) and k[3] != "PM"])

    def test_a_lost_edge_is_seen_even_if_another_step_has_the_same_target(self):
        """The two examples of Codex's second look."""
        rows = self.edge_rows()
        whole = bg.steps_in(rows)
        for source, target, lemma in (("∗25·21", "∗11·32", "lnA"), ("∗25·103", "∗21·43", "cEq1")):
            gone = [e for e in rows if e[0] == "reading" and (e[1], e[2], e[5]) == (source, target, lemma)]
            self.assertTrue(gone, source)
            rest = list(rows)
            rest.remove(gone[0])
            self.assertEqual(sum((whole - bg.steps_in(rest)).values()), 1)

    def test_an_unnumbered_analogue_is_neither_printed_nor_numbered(self):
        """Codex, 29 December 2026: no invented ∗11 number, and not a printed proposition."""
        those = [e for e in self.t["edges"] if e["how"] == bg.UNNUMBERED]
        self.assertTrue(those)
        fid = {f["number"]: f["local_class"] for f in self.t["fidelity"]}
        missing = {(e["source"], e["target"]) for e in self.t["edges"] if e["how"] == "used, not cited"}
        for e in those:
            self.assertEqual(e["layer"], "reading")
            self.assertTrue(e["target"].startswith("∗10·"), e["target"])
            self.assertIn("not printed in PM", e["note"])
            self.assertIn("p. 161", e["note"])
            self.assertNotIn((e["source"], e["target"]), missing)
            self.assertNotEqual(fid[e["source"]], "EXACT")

    def test_each_route_is_in_one_jointly_necessary_set(self):
        """And that set is what IMPACT.md has behind the route."""
        one = {n: s["jointly_necessary"] for s in self.t["sensitivity-sets"] for n in s["routes"].split()}
        self.assertEqual(sum(int(s["any"]) for s in self.t["sensitivity-sets"]), len(one))
        self.assertEqual(one, {r["number"]: r["partial_behind_it"] for r in self.t["impact-routes"] if r["partial_behind_it"]})
        pairs = defaultdict(set)
        for r in self.t["sensitivity-pairs"]:
            if r["relation"] != "only with the omitted references":
                pairs[r["number"]].add(r["partial_route"])
        self.assertEqual(pairs, {n: set(s.split()) for n, s in one.items()})

    def test_an_unaudited_number_is_named_and_not_cleared(self):
        for r in self.t["impact-routes"]:
            self.assertEqual(bool(r["unaudited_behind_it"]), "unaudited behind" in r["standing"], r["number"])
        classed = {f["number"] for f in self.t["fidelity"]}
        self.assertFalse(classed & {r["number"] for r in self.t["impact-unaudited"]})

    def test_what_is_left_out_has_authority_page_and_scope(self):
        for e in self.t["edges"]:
            if e["layer"] == "reading" and e["how"].startswith("left out"):
                self.assertRegex(e["note"], r"^p\. \d[\d–,; ]*: .+ \| scope: .+")

    def test_lean_edges_repeat_the_declarations(self):
        a, b = defaultdict(set), {}
        for e in self.t["edges"]:
            if e["layer"] == "lean":
                a[e["source"], e["declaration"]].add(e["target"])
        for d in self.t["declarations"]:
            b[d["number"], d["declaration"]] = set(d["uses_numbers"].split())
        self.assertEqual({k: v for k, v in b.items() if v}, dict(a))

    def test_no_theorem_rests_on_itself(self):
        """Theorems only: a definition may be shared by several numbers."""
        theorem = {d["declaration"] for d in self.t["declarations"] if d["kind"] == "theorem"}
        after = defaultdict(set)
        for e in self.t["edges"]:
            if e["layer"] == "lean" and e["through"] in theorem:
                after[e["declaration"]].add(e["through"])
        state = {}

        def visit(k):
            self.assertNotEqual(state.get(k), 1, k)
            if k not in state:
                state[k] = 1
                for j in after[k]:
                    visit(j)
                state[k] = 2
        for k in list(after):
            visit(k)


if __name__ == "__main__":
    unittest.main()
