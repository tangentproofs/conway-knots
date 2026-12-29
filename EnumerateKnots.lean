/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration

/-!
# `enumerate_knots` executable

```
lake exe enumerate_knots 11 --check            # prime knots, Conway's range
lake exe enumerate_knots 10 --links --check    # prime links with two or more components
lake exe enumerate_knots 7 --rational          # only rational (2-bridge) knots
```

`--check` compares the counts with the known tables; the exit code is 1 if one differs, or
if the bound is above the tables. `--match FILE` compares the list with diagrams from another
source; the exit code is 1 if the match is not one-to-one.
-/

open ConwayEnumeration

def usage : String :=
  "Usage: enumerate_knots <maxCrossing> [--links | --rational] [--check] [--pd] [--match FILE]\n\
   \n\
   Lists the prime knots with at most maxCrossing crossings, up to mirror image.\n\
   \n\
   --links       list prime links with two or more components, without orientation\n\
   --rational    list only the rational (2-bridge) knots, by continued fractions\n\
   --check       compare the counts with the known tables; exit 1 if one differs\n\
   --pd          print a PD code for each entry\n\
   --match FILE  each line of FILE is a name, a space and a PD code; exit 1 if the\n\
   \x20             entries of FILE and of the list are not one-to-one\n\
   \n\
   Example: lake exe enumerate_knots 11 --check\n\
   Example: lake exe enumerate_knots 10 --links --check"

structure Options where
  maxN : Nat
  links : Bool := false
  rational : Bool := false
  check : Bool := false
  pd : Bool := false
  matchFile : Option String := none

/-- Read the arguments, or explain what is wrong. -/
def parseArgs (args : List String) : Except String Options := do
  let maxS :: rest := args.filter (· != "--") | throw "maxCrossing is missing"
  let some maxN := maxS.toNat? | throw s!"Could not parse max crossing number: {maxS}"
  if maxN = 0 then throw "maxCrossing must be at least 1"
  let rec go (o : Options) : List String → Except String Options
    | [] => pure o
    | "--links" :: r => go { o with links := true } r
    | "--rational" :: r => go { o with rational := true } r
    | "--check" :: r | "-c" :: r => go { o with check := true } r
    | "--pd" :: r => go { o with pd := true } r
    | "--match" :: f :: r => go { o with matchFile := some f } r
    | ["--match"] => throw "--match needs a file"
    | a :: _ => throw s!"Unknown argument: {a}"
  let o ← go { maxN } rest
  if o.links && o.rational then throw "--links and --rational do not go together"
  if o.rational && (o.pd || o.matchFile.isSome) then throw "--rational has no diagrams"
  return o

/-- The rational knots, with the check of their counts. -/
def runRational (o : Options) : IO UInt32 := do
  IO.println s!"Rational (2-bridge) prime knots with at most {o.maxN} crossings"
  let knots := enumerateRationalPrimes o.maxN
  for k in knots do IO.println s!"  {k}"
  for (cr, c) in countsByCrossing knots 3 o.maxN do IO.println s!"{cr} crossings: {c}"
  if o.check then
    let bad := twoBridgeMismatches knots o.maxN
    for (cr, expected, actual) in bad do
      IO.eprintln s!"Check failed at {cr} crossings: expected {expected}, got {actual}"
    if o.maxN > 11 then IO.eprintln "Check failed: the table stops at 11 crossings"
    if !bad.isEmpty || o.maxN > 11 then return 1
    IO.println "Check passed: all counts agree with the 2-bridge table."
  return 0

/-- Compare the census with named PD codes. -/
def runMatch (S : Census) (keep : Link → Bool) (file : String) : IO Bool := do
  let mut names : Array (Array String) := Array.replicate S.links.size #[]
  let mut ok := true
  let mut total := 0
  for line in (← IO.FS.lines file) do
    if line.trimAscii.isEmpty then continue
    total := total + 1
    let (name, code) := ((line.splitOn " ").head!, " ".intercalate (line.splitOn " ").tail!)
    let numbers := (code.map fun c => if c.isDigit then c else ' ').splitOn " "
      |>.filterMap (·.toNat?)
    let rows := (Array.range (numbers.length / 4)).map fun i => ((numbers.drop (4 * i)).take 4).toArray
    let D? := if numbers.length % 4 == 0 && !numbers.isEmpty then Diagram.ofPD rows else none
    let some D := D? | ok := false; IO.eprintln s!"{name}: not a PD code"
    match S.identify D with
    | none => ok := false; IO.eprintln s!"{name}: not in the list"
    | some i =>
      IO.println s!"  {name} = {S.links[i]!.notation'}"
      names := names.modify i (·.push name)
  for L in S.links, ns in names do
    if keep L && ns.size != 1 then
      ok := false
      IO.eprintln s!"{L.notation'} ({L.crossings} crossings) matches {ns.size} entries: {ns}"
  if ok then IO.println s!"Match passed: {total} entries, one-to-one."
  return ok

/-- The full census of knots or links. -/
def runCensus (o : Options) : IO UInt32 := do
  let what := if o.links then "links with two or more components" else "knots"
  IO.println s!"Prime {what} with at most {o.maxN} crossings, up to mirror image"
  let table := if o.links then expectedLinks else expectedKnots
  let last := if o.links then 10 else 11
  if o.maxN > last then
    IO.println s!"Note: above {last} crossings there is no table here to check the result."
  let keep (L : Link) := (L.profile.components == 1) != o.links
  let stdout ← IO.getStdout
  let S ← census (!o.links) o.maxN fun c S => do
    for L in S.links do
      if L.crossings == c && keep L then
        let comps := if o.links then s!"  components={L.profile.components}" else ""
        let kind := if L.alternating then "alternating    " else "non-alternating"
        let pd := if o.pd then s!"  PD={L.profile.diagram.toPD.toList.map (·.toList)}" else ""
        IO.println s!"  cr={c}  {kind}{comps}  Conway {L.notation'}{pd}"
    stdout.flush
  IO.println "crossings: alternating + non-alternating = total"
  let mut ok := true
  for c in [if o.links then 2 else 3:o.maxN + 1] do
    let (a, b) := S.count c keep
    IO.println s!"  {c}: {a} + {b} = {a + b}"
    if o.check then
      match table.find? (·.1 == c) with
      | some (_, a', b') =>
        if (a, b) != (a', b') then
          ok := false
          IO.eprintln s!"Check failed at {c} crossings: expected {a'} + {b'}"
      | none =>
        ok := false
        IO.eprintln s!"Check failed: no table for {c} crossings"
  if o.check && ok then IO.println "Check passed: all counts agree with the known tables."
  if let some f := o.matchFile then
    unless ← runMatch S keep f do ok := false
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e =>
    IO.eprintln e
    IO.eprintln usage
    return 2
  | .ok o => if o.rational then runRational o else runCensus o
