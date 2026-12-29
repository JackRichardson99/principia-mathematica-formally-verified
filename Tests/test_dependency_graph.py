"""Controls for the cross-section dependency graph (CC-143). No Lean needed."""
import sys, tempfile, unittest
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

    def test_an_unresolved_dependency_stops_the_count(self):
        self.assertEqual(im.unresolved({"a": {"b"}, "u": {"b"}}, {"a": "EXACT", "b": "EXACT", "u": "UNRESOLVED"}), {"u"})
        with self.assertRaises(SystemExit):
            im.unresolved({"a": {"b"}, "b": {"u"}}, {"a": "EXACT", "b": "EXACT", "u": "UNRESOLVED"})

    def test_an_unaudited_dependency_is_never_cleared(self):
        self.assertIn("unaudited", im.standing("c", {}, {"u"}))
        self.assertIn("PARTIAL and unaudited", im.standing("a", {"a": {"p"}}, {"u"}))
        self.assertNotIn("cleared", im.standing("c", {}, set()))

    def test_each_omission_is_a_ground_of_its_own(self):
        self.assertEqual(im.grounds("∗11·55 ∗13·16"), {"∗11·55", "∗13·16"})
        self.assertEqual(im.grounds("∗20·21; ∗20·25 for ∗13·183; a change of scope by ∗12·1"), {"∗20·21", "∗20·25", "a change of scope"})
        self.assertEqual(im.grounds("∗11·23, twice"), {"∗11·23"})
        self.assertEqual(im.grounds("∗20·3; ∗20·15 (∗20·13)"), {"∗20·3", "∗20·15"})
        for x in ("citation not used: ∗10·122", "as in ∗20·631", ""):
            self.assertEqual(im.grounds(x), {"other"})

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

    def test_a_circle_ends_and_does_not_count_itself(self):
        self.assertEqual(ih.inherits(self.J, {"24.1": {"24.2"}, "24.2": {"24.1"}}), set())


class Importing(unittest.TestCase):
    """No row of the audits is dropped or relabelled in silence."""

    def test_whose_step_it_is(self):
        for who, says in ((None, "tacit"), ("PM", "tacit"), ("PM, in the model", "tacit"), ("ours: x is free in PM", "in Lean only")):
            self.assertTrue(bg.asked({"number": "n", "asked_by": who}).startswith(says), who)
        with self.assertRaises(SystemExit):
            bg.asked({"number": "n", "asked_by": "someone"})

    def test_a_derivation_without_a_number_stops_the_build(self):
        steps = [{"number": "a", "what_is_done": "turned round", "derivation": "∗20·43; T3-07; ∗20·43"}, {"number": "b", "what_is_done": "carried", "derivation": "turned round and joined, as above"},
                 {"number": "c", "what_is_done": "carried", "derivation": "as before"}]
        self.assertEqual(bg.derived_from(steps[1], steps), ["∗20·43"])
        with self.assertRaises(SystemExit):
            bg.derived_from(steps[2], steps)
        with self.assertRaises(SystemExit):
            bg.derived_from(steps[1], steps[1:])


class Committed(unittest.TestCase):
    """The committed tables agree with one another."""

    @classmethod
    def setUpClass(cls):
        cls.t = {f: bg.table(GRAPH, f + ".csv") for f in ("nodes", "declarations", "edges", "citation-status", "printed-citations", "fidelity", "impact-partial", "impact-routes", "impact-unaudited", "sensitivity-pairs", "sensitivity-sets")}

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
        self.assertTrue(all(f["inherited_class"] and f["standard"] in ("2.1", "2.2", "2.3") and f["basis"] in ("lines", "references", "as in") for f in self.t["fidelity"]))

    def test_the_impact_agrees_with_the_audits(self):
        fid = {f["number"]: f for f in self.t["fidelity"]}
        for r in self.t["impact-routes"]:
            f = fid[r["number"]]
            self.assertEqual((bool(r["partial_behind_it"]), bool(r["partial_behind_it_with_omitted"])),
                             (f["inherited_class"] == "PARTIAL", f["inherited_class_with_omitted"] == "PARTIAL"), r["number"])

    def test_the_two_figures_are_those_of_the_audits(self):
        exact = [f for f in self.t["fidelity"] if f["local_class"] == "EXACT"]
        a, b = (sum(f[c] == "PARTIAL" for f in exact) for c in ("inherited_class", "inherited_class_with_omitted"))
        self.assertIn(f"| **{a} of {len(exact)}** | **{b} of {len(exact)}** |", (GRAPH / "INHERITED-FIGURES.md").read_text(encoding="utf8"))

    def test_from_24_on_only_what_p_221_names_is_left_out(self):
        """Jack and Codex, 28 December 2026: the notice of p. 221 reaches ∗24 and later, for the four propositions that it names.
        ∗25 has their counterparts, by the analogy of p. 241 (`STANDARD.md` §4.5)."""
        star = lambda ks: {"∗" + k.replace(".", "·") for k in ks}
        for e in self.t["edges"]:
            if e["layer"] == "reading" and e["how"].startswith("left out") and int(e["source"][1:].split("·")[0]) >= 24:
                self.assertIn(e["target"], star(ih.P221_REL if e["source"].startswith("∗25·") else ih.P221), e["source"])

    def test_nothing_is_reckoned_from_a_slip_of_the_transcription(self):
        """Codex's review of CC-190, F2: ∗24·411 stood behind ∗24·42, where the page has ∗24·41."""
        printed = {(e["source"], e["target"]): e["role_or_place"] for e in self.t["edges"] if e["layer"] == "printed"}
        st = lambda k: "∗" + k.replace(".", "·")
        for (n, right), wrong in bg.ON_THE_PAGE.items():
            self.assertEqual(printed[st(n), st(right)], "demonstration")
            if wrong:
                self.assertEqual(printed[st(n), st(wrong)], bg.SLIP)
                self.assertNotIn(wrong, bg.cited_by(bg.as_printed(self.t["printed-citations"]))[n])
        self.assertNotIn("∗24·411", {r["number"]: r for r in self.t["impact-routes"]}["∗24·42"]["partial_behind_it_with_omitted"].split())

    def test_every_step_of_the_audits_has_its_edge(self):
        """Codex's review of CC-190, F3: steps of ∗25 were taken for steps of Lean only, and "as above" gave no edge.
        The numbers are those of the tables at the commits in sources.json."""
        how = defaultdict(set)
        for e in self.t["edges"]:
            if e["layer"] == "reading":
                how[e["source"], e["how"]].add(e["target"])
        for sec, eq in (("24", "∗20·43"), ("25", "∗21·43")):
            for k in "103 14 15 38 4 45 47 48 481 49 493 494 57 6".split():
                self.assertIn(eq, how[f"∗{sec}·{k}", "left out, as PM announce (T4.1)"], (sec, k))
        self.assertFalse([k for k in how if k[0].startswith(("∗24·", "∗25·")) and k[1].startswith("in Lean only")])
        tacit = lambda sec: {n.split("·")[1]: ks for (n, h), ks in how.items() if n.startswith(f"∗{sec}·") and h == "tacit (T3)"}
        self.assertEqual(set(tacit("24")), set(tacit("25")))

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
