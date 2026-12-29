#!/usr/bin/env python3
"""Tests for tools/scan_decls.py: name guesses must not cross from one Lean library to another.
   python3 tools/test_scan_decls.py"""
import contextlib, io, json, os, tempfile, unittest

import scan_decls

A = """namespace RationalTangles
structure CF where
  n : Nat
def CF.length (c : CF) : Nat := c.n
def CF.add (c d : CF) : Nat := c.n + d.n
def usesBinder (c : CF) : Nat := c.length
def usesGuess := fun c => c.add
def usesLocal := fun c => c.length
def usesOtherSuffix : Nat := Frac.numAbs
end RationalTangles
"""
B = """namespace ConwayEnumeration
structure Frac where
  n : Nat
def Frac.add (a b : Frac) : Nat := a.n + b.n
def Frac.numAbs (a : Frac) : Nat := a.n
def better (a b : List Nat) : Bool := a.length < b.length
def rev (a : List Nat) : List Nat := a
def usesParen (a : List Nat) : Nat := (rev a).length
def usesSuffix : Nat := CF.length
def usesFull : Nat := RationalTangles.CF.length
end ConwayEnumeration
"""


class CrossLibrary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in (("A", A), ("B", B)):
                os.makedirs(os.path.join(tmp, "src"), exist_ok=True)
                with open(os.path.join(tmp, "src", name + ".lean"), "w", encoding="utf-8") as f: f.write(text)
            scan_decls.ROOT, scan_decls.OUT = tmp, tmp
            scan_decls.HEADS = ["usesBinder"]
            with contextlib.redirect_stdout(io.StringIO()): scan_decls.main()
            with open(os.path.join(tmp, "decls.json"), encoding="utf-8") as f:
                cls.deps = {d["id"]: d["meaningDeps"] for d in json.load(f)}
            with open(os.path.join(tmp, "xref.json"), encoding="utf-8") as f: cls.xref = json.load(f)

    def test_list_method_does_not_link_to_other_library(self):  # the `betterNotation` case
        self.assertEqual(self.deps["ConwayEnumeration.better"], [])

    def test_parenthesized_method_does_not_link_to_other_library(self):
        self.assertEqual(self.deps["ConwayEnumeration.usesParen"], ["ConwayEnumeration.rev"])

    def test_dotted_suffix_does_not_link_to_other_library(self):
        self.assertEqual(self.deps["ConwayEnumeration.usesSuffix"], [])
        self.assertEqual(self.deps["usesOtherSuffix"], [])

    def test_same_name_in_other_library_does_not_hide_a_guess(self):
        self.assertEqual(self.deps["usesGuess"], ["CF.add"])

    def test_same_library_links_still_work(self):
        self.assertEqual(self.deps["usesBinder"], ["CF", "CF.length"])
        self.assertEqual(self.deps["usesLocal"], ["CF.length"])

    def test_full_name_may_cross(self):
        self.assertEqual(self.deps["ConwayEnumeration.usesFull"], ["CF.length"])

    def test_source_page_links_follow_the_same_rule(self):
        names, lines = self.xref["names"], B.split("\n")
        crossing = [lines[r[0]] for r in self.xref["files"]["src/B.lean"]["refs"] if names[r[3]].startswith("RationalTangles.")]
        self.assertEqual(crossing, ["def usesFull : Nat := RationalTangles.CF.length"])


if __name__ == "__main__":
    unittest.main(warnings="ignore")
