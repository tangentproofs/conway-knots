/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration.Tangle
import ConwayEnumeration.Polyhedron
import ConwayEnumeration.Invariant

/-!
# The census of prime knots and links by Conway's method

Conway (1970) lists the prime knots with at most 11 crossings and the prime links with at
most 10. `census` makes these lists for unoriented links, up to mirror image.

## Method

1. *Shadows.* Each prime shadow is a closed algebraic tangle, or a basic polyhedron with an
   algebraic tangle at each vertex. `assemblies` makes them all.
2. *Alternating links.* Each shadow has one alternating diagram up to mirror image. Two
   reduced alternating diagrams show the same link exactly when flypes connect them (the
   Tait flyping theorem of Menasco and Thistlethwaite). So one flype class is one link, and
   the crossing number is the number of crossings.
3. *Other links.* A flype also acts on a diagram that does not alternate, so one shadow
   from each flype class is enough. A rational tangle that does not alternate has a diagram
   with fewer crossings, so there is one sign for each rational piece.
4. *Reduction.* Flypes and pass moves connect diagrams of one link. A diagram is dropped if
   they show that it is split or composite or has too many crossings.
5. *Separation.* Diagrams that are left are compared by `Profile.agree`: with each other,
   with all links that have fewer crossings, and with composite and split links.

## What is proved, and by what

Steps 1 to 3 use theorems from the literature; they are not formalized here. Different
invariants prove that links are different, so the lists have no repeats, and each entry is
prime and not split and has the given crossing number, if the lists for fewer crossings are
complete. If two diagrams have the same invariants, the program takes them as one link. This
could hide a link, so the number of links that do not alternate is a lower bound. The
bound is equal to the known count in the range of Conway's tables (`expectedKnots`,
`expectedLinks`).
-/

namespace ConwayEnumeration

/-- All assemblies with `n` crossings: closed algebraic tangles, and basic polyhedra with
    an algebraic tangle at each vertex. -/
def assemblies (rows : Array (Array Tangle)) (polyhedra : Array (Array Diagram)) (n : Nat) :
    Array Assembly := Id.run do
  let mut out := Assembly.algebraic rows n
  -- `fill v c`: the lists of `v` tangles with `c` crossings in total
  let rec fill (v c : Nat) : List (List Tangle) :=
    match v with
    | 0 => if c = 0 then [[]] else []
    | v + 1 => (List.range (c + 1)).flatMap fun k =>
      if k = 0 || c < k + v then []
      else
        let tails := fill v (c - k)
        (Tangle.withCrossings rows k).toList.flatMap fun t => tails.map (t :: ·)
  for v in [6:n + 1] do
    let ps := polyhedra[v]!
    if ps.isEmpty then continue
    let fills := fill v n
    for P in ps, i in [0:ps.size] do
      for ts in fills do
        out := out.push (Assembly.substitute (polyhedronLabel v i) P ts.toArray)
  return out

/-- The codes of all diagrams that flypes give from an alternating diagram. -/
def flypeClass (D : Diagram) : Array (Array Nat) := Id.run do
  let c := D.code
  let mut seen : Std.HashSet (Array Nat) := {c}
  let mut codes := #[c]
  let mut todo := #[D]
  let mut i := 0
  while i < todo.size do
    for E in todo[i]!.flypes do
      let k := E.code
      unless seen.contains k do
        seen := seen.insert k
        codes := codes.push k
        todo := todo.push E
    i := i + 1
  return codes

/-- The codes of the diagrams that flypes and pass moves give from `D`. The result is
    `none` if one of them shows that the link is split, is composite, or has a diagram with
    fewer crossings. -/
def moveClass (D : Diagram) : Option (Array (Array Nat)) := Id.run do
  let c := D.code
  let mut seen : Std.HashSet (Array Nat) := {c}
  let mut codes := #[c]
  let mut todo := #[D]
  let mut i := 0
  while i < todo.size do
    let some passes := todo[i]!.passMoves | return none
    for E in todo[i]!.flypes ++ passes do
      -- `code` needs a connected diagram, so this test comes first
      unless E.isPrime do return none
      let k := E.code
      unless seen.contains k do
        seen := seen.insert k
        codes := codes.push k
        todo := todo.push E
    i := i + 1
  return some codes

/-- One prime link of the census. -/
structure Link where
  crossings : Nat
  alternating : Bool
  /-- Conway notation. The order of polyhedron vertices is our own. -/
  notation' : String
  profile : Profile
  deriving Inhabited

/-- A link that is not split, as part of a composite or split link. Mirror images and the
    choice of components are left open, so this can be more than one link. -/
structure Block where
  crossings : Nat
  components : Nat
  /-- The brackets for all choices. A connected sum multiplies the brackets, for any choice
      of components. -/
  brackets : Array (Array Int)
  /-- A diagram for each choice. They are made only when a bracket matches. -/
  diagrams : Thunk (Array Diagram)
  deriving Inhabited

/-- The state of the census: all lists up to some crossing number. -/
structure Census where
  links : Array Link := #[]
  /-- The link (its place in `links`) of each diagram code that was met. -/
  codes : Std.HashMap (Array Nat) Nat := {}
  /-- The unknot, the prime links and the composite links. -/
  blocks : Array Block := #[]
  /-- Places in `links`, by bracket. -/
  byBracket : Std.HashMap (Array Int) (Array Nat) := {}
  /-- The unknot, the composite links and the split links, by bracket. -/
  others : Std.HashMap (Array Int) (Array (Thunk (Array Profile))) := {}

namespace Census

/-- Record that `B` is not a prime link. -/
private def addOther (S : Census) (groups : Array Group) (B : Block) : Census := Id.run do
  let profiles : Thunk (Array Profile) := .mk fun _ => B.diagrams.get.map (.of groups)
  let mut others := S.others
  for b in B.brackets do
    others := others.alter (bracketKey b) fun ps => some ((ps.getD #[]).push profiles)
  return { S with others }

private def addLink (S : Census) (L : Link) (codes : Array (Array Nat)) : Census :=
  let i := S.links.size
  { S with
    links := S.links.push L
    codes := codes.foldl (fun m k => m.insert k i) S.codes
    byBracket := S.byBracket.alter (bracketKey L.profile.bracket) fun ps =>
      some ((ps.getD #[]).push i) }

/-- The link in the census that has the same invariants as `P`. -/
def find? (S : Census) (P : Profile) : Option Nat :=
  (S.byBracket.getD (bracketKey P.bracket) #[]).find? fun i => S.links[i]!.profile.agree P

/-- All products of a bracket from `ps` and a bracket from `qs` or its mirror image. -/
private def products (ps qs : Array (Array Int)) : Array (Array Int) := Id.run do
  let mut out := #[]
  for p in ps do for q in qs do for q' in [q, mirrorBracket q] do
    let b := normalizeSign (polyMul p q')
    unless out.contains b do out := out.push b
  return out

/-- All connected sums of the links of `Ds`, taken in every order. -/
private partial def allSums (Ds : List Diagram) : Array Diagram :=
  match Ds with
  | [] => #[]
  | [D] => #[D]
  | _ => (List.range Ds.length).toArray.flatMap fun i =>
    (allSums (Ds.eraseIdx i)).flatMap fun E => E.connectedSums Ds[i]!

/-- Add the composite links with `c` crossings: each multiset of at least two prime links. -/
private partial def addComposites (S : Census) (groups : Array Group) (c : Nat) : Census := Id.run do
  let rec go (first left : Nat) (Ds : List Diagram) (B : Block) (S : Census) : Census := Id.run do
    if left == 0 then
      if Ds.length < 2 then return S
      let B := { B with crossings := c, diagrams := .mk fun _ => allSums Ds }
      return { S.addOther groups B with blocks := S.blocks.push B }
    let mut S := S
    for i in [first:S.links.size] do
      let L := S.links[i]!
      if L.crossings ≤ left then
        let P := L.profile
        S := go i (left - L.crossings) (P.diagram :: Ds)
          { B with
            components := B.components + P.components - 1
            brackets := products B.brackets #[P.bracket] } S
    return S
  return go 0 c [] { crossings := 0, components := 1, brackets := #[#[1]], diagrams := .pure #[] } S

/-- Add the split links with `c` crossings: each multiset of at least two blocks. -/
private partial def addSplits (S : Census) (groups : Array Group) (maxComponents c : Nat) :
    Census := Id.run do
  let rec go (first left : Nat) (B : Block) (split : Bool) (S : Census) : Census := Id.run do
    let mut S := if left == 0 && split then S.addOther groups B else S
    for i in [first:S.blocks.size] do
      let C := S.blocks[i]!
      if C.crossings > left || B.components + C.components > maxComponents then continue
      S := go i (left - C.crossings)
        { crossings := c
          components := B.components + C.components
          brackets := (products B.brackets C.brackets).map (polyMul #[1, 1])
          diagrams := .mk fun _ => B.diagrams.get.flatMap fun D =>
            C.diagrams.get.flatMap fun E => #[D.splitUnion E, D.splitUnion E.mirror] } true S
    return S
  let mut S := S
  for i in [0:S.blocks.size] do
    let B := S.blocks[i]!
    if B.crossings ≤ c then S := go i (c - B.crossings) B false S
  return S

/-- Add the links with `n` crossings. `S` must have all links with fewer crossings. -/
private def step (groups : Array Group) (rows : Array (Array Tangle))
    (polyhedra : Array (Array Diagram)) (knotsOnly : Bool) (maxComponents n : Nat) (S : Census) :
    Census := Id.run do
  let mut S := S
  -- Group the shadows into flype classes. Keep the shortest notation of each class.
  let mut classOf : Std.HashMap (Array Nat) Nat := {}
  let mut classes : Array (Assembly × Array (Array Nat)) := #[]
  let cost (a : Assembly) := (a.pieces, (a.notation fun _ => false).length)
  for a in assemblies rows polyhedra n do
    let D := a.shadow.alternate
    if knotsOnly && D.components.size != 1 then continue
    let k := D.code
    match classOf[k]? with
    | some i =>
      let (p, l) := cost a
      let (p', l') := cost classes[i]!.1
      if p < p' || p == p' && l < l' then classes := classes.modify i fun x => (a, x.2)
    | none =>
      let codes := flypeClass D
      for x in codes do classOf := classOf.insert x classes.size
      classes := classes.push (a, codes)
  for (a, codes) in classes do
    let D := a.shadow.alternate
    S := S.addLink ⟨n, true, a.notation fun _ => false, .of groups D⟩ codes
  S := S.addComposites groups n
  -- All signs of the pieces, up to mirror image.
  let mut seen : Std.HashSet (Array Nat) := {}
  for (a, _) in classes do
    let D := a.shadow.alternate
    for s in [1:2 ^ (a.pieces - 1)] do
      let negative p := p != 0 && s.testBit (p - 1)
      let E := D.switch fun c => negative a.piece[c]!
      if seen.contains E.code then continue
      let some codes := moveClass E | continue
      for x in codes do seen := seen.insert x
      let P := Profile.of groups E
      match S.find? P with
      | some i =>
        -- the same link again; remember its diagrams
        if S.links[i]!.crossings == n then
          S := { S with codes := codes.foldl (fun m k => m.insert k i) S.codes }
      | none =>
        let other := (S.others.getD (bracketKey P.bracket) #[]).any (·.get.any (·.agree P))
        unless other do S := S.addLink ⟨n, false, a.notation negative, P⟩ codes
  for L in S.links do
    if L.crossings == n then
      let P := L.profile
      S := { S with blocks := S.blocks.push ⟨n, P.components, #[P.bracket], .pure #[P.diagram]⟩ }
  -- In a connected diagram of a split link, some crossings are between two parts. So these
  -- links matter only for later steps.
  unless knotsOnly do S := S.addSplits groups maxComponents n
  return S

end Census

/-- The prime knots (or, if `knotsOnly` is false, the prime knots and links) with at most `n`
    crossings. `report` is called after each crossing number. -/
def census {m : Type → Type} [Monad m] (knotsOnly : Bool) (n : Nat)
    (report : Nat → Census → m Unit) : m Census := do
  let rows := Tangle.rows n
  let polyhedra := basicPolyhedra n
  let groups := invariantGroups
  let O : Block := ⟨0, 1, #[#[1]], .pure #[.unknot]⟩
  -- a connected diagram with `n` crossings has at most `n / 2 + 1` components
  let maxComponents := n / 2 + 1
  let mut S := { ({} : Census).addOther groups O with blocks := #[O] }
  unless knotsOnly do S := S.addSplits groups maxComponents 0
  for c in [2:n + 1] do
    S := Census.step groups rows polyhedra knotsOnly maxComponents c S
    report c S
  return S

/-- The numbers of alternating and other links with `c` crossings that `keep` selects. -/
def Census.count (S : Census) (c : Nat) (keep : Link → Bool := fun _ => true) : Nat × Nat :=
  let ls := S.links.filter fun L => L.crossings == c && keep L
  ((ls.filter (·.alternating)).size, (ls.filter (!·.alternating)).size)

/-- The link of a diagram: by its codes, and if they are new, by its invariants. -/
def Census.identify (S : Census) (D : Diagram) : Option Nat :=
  match S.codes[D.code]? with
  | some i => some i
  | none => S.find? (.of invariantGroups D)

/-- One line of a match file: a name, a space, and a PD code with any brackets. -/
def parseNamedPD (line : String) : String × Option Diagram :=
  let words := line.splitOn " "
  let numbers := ((" ".intercalate words.tail!).map fun c => if c.isDigit then c else ' ').splitOn " "
    |>.filterMap (·.toNat?)
  let rows := (Array.range (numbers.length / 4)).map fun i => ((numbers.drop (4 * i)).take 4).toArray
  (words.head!, if numbers.length % 4 == 0 then Diagram.ofPD rows else none)

/-- Compare the links that `keep` selects with the lines of a match file. The result is the
    list of matches (name and place in `links`) and the list of problems. There is no problem
    exactly when the lines and the selected links are one-to-one. -/
def Census.matchLines (S : Census) (keep : Link → Bool) (lines : Array String) :
    Array (String × Nat) × Array String := Id.run do
  let mut names : Array (Array String) := Array.replicate S.links.size #[]
  let mut found := #[]
  let mut problems := #[]
  for line in lines do
    if line.trimAscii.isEmpty then continue
    let (name, D?) := parseNamedPD line
    let some D := D? | problems := problems.push s!"{name}: not a PD code of a connected diagram"
    -- `S` can have links that are not selected, for example the knots in a list of links
    match (S.identify D).filter fun i => keep S.links[i]! with
    | none => problems := problems.push s!"{name}: not in the list"
    | some i =>
      found := found.push (name, i)
      names := names.modify i (·.push name)
  for L in S.links, ns in names do
    if keep L && ns.size != 1 then
      problems := problems.push
        s!"{L.notation'} ({L.crossings} crossings) matches {ns.size} entries: {ns}"
  return (found, problems)

/-- Prime knots up to mirror image: crossings, alternating, not alternating
    (OEIS A002863; Hoste, Thistlethwaite and Weeks 1998). -/
def expectedKnots : List (Nat × Nat × Nat) :=
  [(3, 1, 0), (4, 1, 0), (5, 2, 0), (6, 3, 0), (7, 7, 0), (8, 18, 3), (9, 41, 8),
   (10, 123, 42), (11, 367, 185)]

/-- Prime links with two or more components, without orientation and up to mirror image:
    crossings, alternating, not alternating (LinkInfo). The table stops at 10, as Conway's
    does. For 11 the counts agree with LinkInfo (548 and 459), but the lists do not match
    one-to-one: `Profile.agree` does not separate L11n432 and L11n437, and one entry has no
    partner in LinkInfo. -/
def expectedLinks : List (Nat × Nat × Nat) :=
  [(2, 1, 0), (3, 0, 0), (4, 1, 0), (5, 1, 0), (6, 5, 1), (7, 7, 2), (8, 21, 8), (9, 55, 28),
   (10, 174, 113)]

end ConwayEnumeration
