/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration

/-!
# Tests for the knot enumerator

Run them with `lake test`. The `#guard` lines test the rational knots when this file
compiles. `main` tests the full census with compiled code: knots with at most 10 crossings and
links with at most 9. For all of Conway's range, run `enumerate_knots 11 --check` and
`enumerate_knots 10 --links --check`.
-/

open ConwayEnumeration

/-! Continued fractions. -/
#guard Frac.ofContinuedFraction [2, 2] == some ⟨5, 2⟩
#guard Frac.ofContinuedFraction [2, 1, 1, 2] == some ⟨13, 5⟩
#guard Frac.ofContinuedFraction [1, 0] == none

/-! Schubert keys: mirrors and modular inverses agree; links and the unknot drop out. -/
#guard schubertKey 5 3 == schubertKey 5 2
#guard schubertKey 7 4 == schubertKey 7 2
#guard schubertKey (-7) 2 == schubertKey 7 2
#guard schubertKey 7 1 != schubertKey 7 2
#guard schubertKey 4 1 == none
#guard schubertKey 1 1 == none

/-! Notation: a twist of 10 or more is delimited, in every position. -/
#guard twistsToString [2, 1, 1, 2] == "2112"
#guard twistsToString [9] == "9"
#guard twistsToString [10] == "(10)"
#guard twistsToString [11] == "(11)"
#guard twistsToString [1, 1] == "11"
#guard twistsToString [2, 11, 3] == "2(11)3"
#guard twistsToString [2, 1, 13] == "21(13)"
#guard twistsToString [12, 10] == "(12)(10)"
#guard twistsToString [100, 2] == "(100)2"

/-! No two sequences with a sum of at most 12 share a notation. -/
#guard
  let all := ((List.range 13).flatMap positiveCFSequences).map twistsToString
  all.length == 2048 && all.eraseDups.length == all.length

/-! The knot records print the same notation. -/
#guard ((enumerateRationalPrimes 11).filter (·.key == (11, 1))).map toString ==
  ["cr=11  Conway (11)  Schubert 11/1"]

/-! Small knots: 3_1, 4_1, 5_1, 5_2. -/
#guard (enumerateRationalPrimes 5).map (·.key) == [(3, 1), (5, 2), (7, 2), (5, 1)]
#guard (enumerateRationalPrimes 2).isEmpty

/-! Counts through 11 crossings, and all primes through 7. -/
#guard countsByCrossing (enumerateRationalPrimes 11) 3 11 == expectedTwoBridgeCounts
#guard countsByCrossing (enumerateRationalPrimes 7) 3 7 == expectedAllPrimeCounts.take 5

/-! The mismatch report finds a missing knot, and respects the bound. -/
#guard (twoBridgeMismatches (enumerateRationalPrimes 11) 11).isEmpty
#guard twoBridgeMismatches (enumerateRationalPrimes 4) 5 == [(5, 2, 0)]
#guard (twoBridgeMismatches (enumerateRationalPrimes 4) 4).isEmpty

/-! ## The full census -/

/-- PD codes from KnotInfo. -/
def trefoil := #[#[1, 5, 2, 4], #[3, 1, 4, 6], #[5, 3, 6, 2]]
def figureEight := #[#[4, 2, 5, 1], #[8, 6, 1, 5], #[6, 3, 7, 4], #[2, 7, 3, 8]]
def knot8_19 := #[#[2, 14, 3, 13], #[5, 11, 6, 10], #[7, 15, 8, 14], #[9, 5, 10, 4],
  #[11, 7, 12, 6], #[12, 2, 13, 1], #[15, 9, 16, 8], #[16, 4, 1, 3]]
def knot9_42 := #[#[1, 5, 2, 4], #[5, 11, 6, 10], #[3, 8, 4, 9], #[9, 2, 10, 3],
  #[16, 11, 17, 12], #[14, 8, 15, 7], #[6, 16, 7, 15], #[18, 13, 1, 14], #[12, 17, 13, 18]]
def knot10_161 := #[#[1, 13, 2, 12], #[4, 18, 5, 17], #[6, 14, 7, 13], #[8, 4, 9, 3],
  #[9, 17, 10, 16], #[11, 1, 12, 20], #[14, 6, 15, 5], #[15, 11, 16, 10], #[18, 8, 19, 7],
  #[19, 3, 20, 2]]
/-- The Conway knot and the Kinoshita-Terasaka knot: mutants, with one Jones polynomial. -/
def knot11n_34 := #[#[4, 2, 5, 1], #[8, 4, 9, 3], #[17, 1, 18, 22], #[12, 5, 13, 6],
  #[6, 13, 7, 14], #[11, 18, 12, 19], #[19, 14, 20, 15], #[9, 17, 10, 16], #[15, 20, 16, 21],
  #[21, 10, 22, 11], #[2, 8, 3, 7]]
def knot11n_42 := #[#[4, 2, 5, 1], #[8, 4, 9, 3], #[9, 18, 10, 19], #[12, 5, 13, 6],
  #[6, 13, 7, 14], #[19, 15, 20, 14], #[11, 21, 12, 20], #[17, 22, 18, 1], #[21, 16, 22, 17],
  #[15, 10, 16, 11], #[2, 8, 3, 7]]

def main : IO UInt32 := do
  let failures ← IO.mkRef 0
  let check (name : String) (ok : Bool) : IO Unit := do
    unless ok do failures.modify (· + 1)
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
    (← IO.getStdout).flush
  let profile := Profile.of invariantGroups
  let get pd := (Diagram.ofPD pd).get!
  let samples := #[trefoil, figureEight, knot8_19, knot9_42, knot10_161, knot11n_34].map get

  -- diagrams
  check "a bad PD code is refused" ((Diagram.ofPD #[#[1, 2, 3, 4]]).isNone &&
    (Diagram.ofPD #[#[1, 1, 2]]).isNone)
  check "a PD code that is not planar or not connected is refused"
    ((Diagram.ofPD #[#[1, 2, 1, 2]]).isNone && (Diagram.ofPD #[]).isNone &&
      (Diagram.ofPD (trefoil ++ trefoil.map (·.map (· + 6)))).isNone)
  let kink := #[#[1, 1, 2, 2]]            -- one crossing on the sphere
  let torus := #[#[3, 4, 3, 4]]           -- one crossing on a torus
  let torus' := #[#[5, 6, 5, 6]]
  check "one kink is a diagram" (Diagram.ofPD kink).isSome
  check "sphere and torus parts together are refused, in each order"
    (#[kink ++ torus, torus ++ kink, torus ++ torus', kink ++ torus ++ torus',
       trefoil.map (·.map (· + 6)) ++ torus].all fun pd => (Diagram.ofPD pd).isNone)
  check "a diagram with separate parts is not prime"
    (let sphereAndTorus : Diagram := ⟨#[1, 0, 3, 2, 6, 7, 4, 5]⟩
     sphereAndTorus.faces.2 == sphereAndTorus.size + 2 && !sphereAndTorus.isConnected &&
       !sphereAndTorus.isPrime && !(⟨#[]⟩ : Diagram).isConnected)
  check "the samples are connected diagrams on the sphere" (samples.all (·.isSpherical))
  check "PD codes survive a round trip" (samples.all fun D => (get D.toPD).code == D.code)
  check "the code does not see the mirror image" (samples.all fun D => D.mirror.code == D.code)
  check "alternating diagrams are recognized"
    (samples.map (·.isAlternating) == #[true, true, false, false, false, false])
  check "a shadow gets an alternating diagram" (samples.all fun D => D.alternate.isAlternating)
  let t := get trefoil
  check "a connected sum is not prime" ((t.connectedSums t).all fun D => !D.isPrime)
  check "one switched crossing makes the trefoil reducible"
    (t.switch (· == 0)).passMoves.isNone
  check "a component on top can be lifted off"
    (Diagram.splitUnion t t).passMoves.isNone

  -- invariants
  let moved := samples.flatMap fun D =>
    (D.flypes ++ (D.passMoves.getD #[])).map fun E => (D, E)
  check s!"flypes and pass moves keep the invariants ({moved.size} moves)"
    (let fast := Profile.of #[Group.psl2 5, Group.symmetric 5]
     moved.size > 50 && moved.all fun (D, E) => (fast D).agree (fast E))
  check "the bracket of a connected sum is the product"
    ((t.connectedSums (get figureEight)).all fun D =>
      bracket D == normalizeSign (polyMul (bracket t) (bracket (get figureEight))))
  check "square and granny knots differ"
    (let sums := (t.connectedSums t).map profile
     !sums[0]!.agree sums[2]! && sums[0]!.agree sums[1]!)
  check "the samples have different invariants" ((List.range samples.size).all fun i =>
    (List.range i).all fun j => !(profile samples[i]!).agree (profile samples[j]!))
  let conway := profile (get knot11n_34)
  let kinoshita := profile (get knot11n_42)
  check "the Conway and Kinoshita-Terasaka mutants share the bracket but differ"
    (bracketKey conway.bracket == bracketKey kinoshita.bracket && !conway.agree kinoshita)

  -- basic polyhedra
  let polyhedra := basicPolyhedra 11
  check "basic polyhedra: 6*, 8*, 9*, three with 10 and three with 11 vertices"
    (polyhedra.map (·.size) == #[0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 3, 3])
  -- Two different constructions of all prime shadows: pinching, and Conway's tangles with
  -- flypes. (The tangles alone give at least one shadow for each flype class.)
  let shadows := primeShadows 9
  let rows := Tangle.rows 9
  for n in [3:10] do
    let a : Std.HashSet (Array Nat) := .ofArray (shadows[n]!.map (·.alternate.code))
    let mut b : Std.HashSet (Array Nat) := {}
    for A in assemblies rows polyhedra n do
      unless b.contains A.shadow.alternate.code do
        b := b.insertMany (flypeClass A.shadow.alternate)
    check s!"both constructions give the same {a.size} shadows with {n} crossings"
      (a.size == b.size && a.all b.contains)

  -- the census
  let knots ← census true 10 fun _ _ => pure ()
  for (c, expected) in expectedKnots do
    if c ≤ 10 then check s!"knots with {c} crossings: {expected}" (knots.count c == expected)
  for (c, expected) in expectedTwoBridgeCounts do
    if c ≤ 10 then
      let rational := knots.links.filter fun L => L.crossings == c && L.alternating &&
        L.notation'.all fun x => x.isDigit || x == '(' || x == ')'
      check s!"rational knots with {c} crossings: {expected}" (rational.size == expected)
  check "8_19, 9_42 and 10_161 are in the list" (#[knot8_19, knot9_42, knot10_161].map
    (fun pd => (knots.identify (get pd)).map fun i => knots.links[i]!.crossings) ==
      #[some 8, some 9, some 10])
  check "a composite knot is not in the list" ((t.connectedSums t).all fun D =>
    (knots.identify D).isNone)
  let links ← census false 9 fun _ _ => pure ()
  for (c, expected) in expectedLinks do
    if c ≤ 9 then
      check s!"links with {c} crossings: {expected}"
        (links.count c (·.profile.components != 1) == expected)
  check "the link census has the same knots" ((List.range 10).all fun c =>
    links.count c (·.profile.components == 1) == knots.count c)

  -- `--match`: only the selected list counts
  let knot := "3_1 [[1,5,2,4],[3,1,4,6],[5,3,6,2]]"
  let knot4 := "4_1 [[4,2,5,1],[8,6,1,5],[6,3,7,4],[2,7,3,8]]"
  let hopf := "L2a1 {{4, 1, 3, 2}, {2, 3, 1, 4}}"
  let small ← census false 3 fun _ _ => pure ()
  let isLink (L : Link) := L.profile.components != 1
  let problems keep lines := (small.matchLines keep lines).2.size
  check "match: the right list passes, with blank lines" (problems isLink #[hopf, ""] == 0 &&
    problems (!isLink ·) #[knot] == 0 && problems (fun _ => true) #[hopf, knot] == 0)
  check "match: a knot in a list of links fails" (problems isLink #[hopf, knot, knot] == 2)
  check "match: a link in a list of knots fails" (problems (!isLink ·) #[knot, hopf] == 1)
  check "match: a knot above the bound fails" (problems (!isLink ·) #[knot, knot4] == 1)
  check "match: a repeated entry fails" (problems isLink #[hopf, hopf] == 1)
  check "match: a missing entry fails" (problems isLink #[] == 1)
  check "match: bad codes fail" (problems isLink #[hopf, "bad [[1,2,3]]", "v [[1,2,1,2]]", "x",
    "w [[1,1,2,2],[3,4,3,4]]"] == 4)

  let n ← failures.get
  IO.println (if n == 0 then "All tests passed." else s!"{n} tests failed.")
  return if n == 0 then 0 else 1
