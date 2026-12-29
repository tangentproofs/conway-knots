/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

/-!
# Link diagrams on the sphere

A diagram with `n` crossings is an involution on `4 * n` darts. Dart `4 * c + i`
is end `i` of crossing `c`; the ends are numbered counterclockwise. Even ends
are the under strand and odd ends are the over strand (the PD-code convention).

This file has the operations that the census needs: faces, primality, a
canonical code up to mirror image, flypes, pass moves, and connected sums.
-/

namespace ConwayEnumeration

/-- A 4-valent plane diagram: `adj[d]` is the dart at the other end of the edge of `d`. -/
structure Diagram where
  adj : Array Nat
  deriving Repr, Inhabited, BEq

namespace Diagram

/-- The dart `k` steps counterclockwise from `d` at the same crossing. -/
@[inline] def rot (d k : Nat) : Nat := d / 4 * 4 + (d + k) % 4

/-- Number of crossings. -/
def size (D : Diagram) : Nat := D.adj.size / 4

/-- The face to the left of each dart, and the number of faces. -/
def faces (D : Diagram) : Array Nat × Nat := Id.run do
  let m := D.adj.size
  let mut face := Array.replicate m m
  let mut count := 0
  for d in [0:m] do
    if face[d]! == m then
      let mut x := d
      for _ in [0:m] do
        if face[x]! != m then break
        face := face.set! x count
        x := rot D.adj[x]! 3
      count := count + 1
  return (face, count)

/-- Is there at least one crossing, and can we reach every crossing from the first one? -/
def isConnected (D : Diagram) : Bool := Id.run do
  let n := D.size
  if n == 0 then return false
  let mut seen := (Array.replicate n false).set! 0 true
  let mut reached := #[0]
  for i in [0:n] do
    let some c := reached[i]? | return false
    for j in [0:4] do
      let k := D.adj[4 * c + j]! / 4
      unless seen[k]! do
        seen := seen.set! k true
        reached := reached.push k
  return true

/-- Is this a connected diagram on the sphere? Euler's formula decides this only for a
    connected diagram: with more parts, a part on a torus can cancel a part on a sphere. -/
def isSpherical (D : Diagram) : Bool := D.isConnected && D.faces.2 == D.size + 2

/-- Connected, planar, and with no nugatory crossing or connected-sum circle: no edge has
    one face on both sides, and no two edges separate the same two faces. -/
def isPrime (D : Diagram) : Bool := Id.run do
  unless D.isSpherical do return false
  let (face, count) := D.faces
  let mut seen := Array.replicate (count * count) false
  for d in [0:D.adj.size] do
    let e := D.adj[d]!
    if d < e then
      let a := face[d]!
      let b := face[e]!
      if a == b then return false
      let k := min a b * count + max a b
      if seen[k]! then return false
      seen := seen.set! k true
  return true

/-- Does the diagram have a face with two sides? -/
def hasBigon (D : Diagram) : Bool :=
  (List.range D.adj.size).any fun d =>
    rot D.adj[rot D.adj[d]! 3]! 3 == d

/-- Every edge goes from an over end to an under end. -/
def isAlternating (D : Diagram) : Bool :=
  (List.range D.adj.size).all fun d => d % 2 != D.adj[d]! % 2

/-- The components, each as the list of darts at which a traveller leaves a crossing. -/
def components (D : Diagram) : Array (Array Nat) := Id.run do
  let m := D.adj.size
  let mut seen := Array.replicate m false
  let mut out := #[]
  for d in [0:m] do
    unless seen[d]! do
      let mut comp := #[]
      let mut x := d
      for _ in [0:m] do
        if seen[x]! then break
        comp := comp.push x
        seen := (seen.set! x true).set! D.adj[x]! true
        x := rot D.adj[x]! 2
      out := out.push comp
  return out

/-- Exchange over and under at the crossings that `flip` selects. -/
def switch (D : Diagram) (flip : Nat → Bool) : Diagram :=
  let f d := if flip (d / 4) then rot d 1 else d
  let g d := if flip (d / 4) then rot d 3 else d
  ⟨(Array.range D.adj.size).map fun d => f D.adj[g d]!⟩

/-- The mirror image. -/
def mirror (D : Diagram) : Diagram := D.switch fun _ => true

/-- Choose over and under so that the diagram alternates. Only the shadow of `D` matters.
    Every connected plane shadow has exactly two such choices, which are mirror images. -/
def alternate (D : Diagram) : Diagram := Id.run do
  let n := D.size
  -- `par[c]`: 0 unknown, 1 keep, 2 switch
  let mut par := (Array.replicate n 0).set! 0 1
  let mut stack := #[0]
  for _ in [0:n] do
    let some c := stack.back? | break
    stack := stack.pop
    for i in [0:4] do
      let e := D.adj[4 * c + i]!
      if par[e / 4]! == 0 then
        -- the two ends of an edge must have different parity after the switches
        let same := i % 2 == e % 2
        par := par.set! (e / 4) (if same then 3 - par[c]! else par[c]!)
        stack := stack.push (e / 4)
  let p := par
  return D.switch fun c => p[c]! == 2

/-- Read the diagram from dart `start`, counterclockwise (`step = 1`) or clockwise
    (`step = 3`). If `signs`, record over/under relative to the first dart. Stops with
    `none` as soon as the code is larger than `best`. -/
def codeFrom (D : Diagram) (signs : Bool) (start step : Nat) (best : Array Nat) :
    Option (Array Nat) := Id.run do
  let n := D.size
  let mut label := Array.replicate n n
  let mut entry := Array.mkEmpty n
  label := label.set! (start / 4) 0
  entry := entry.push start
  let mut out := Array.mkEmpty (4 * n)
  let mut smaller := best.isEmpty
  for c in [0:n] do
    let e0 := entry[c]!
    for i in [0:4] do
      let t := D.adj[rot e0 (i * step)]!
      let k := t / 4
      if label[k]! == n then
        label := label.set! k entry.size
        entry := entry.push t
      let base := entry[label[k]!]!
      let off := ((t + 4 - base % 4) * step) % 4
      let s := if signs && (e0 + start) % 2 == 1 then 1 else 0
      let v := (label[k]! * 4 + off) * 2 + s
      unless smaller do
        let b := best[out.size]!
        if v > b then return none
        if v < b then smaller := true
      out := out.push v
  return if smaller then some out else none

/-- Canonical code. Two diagrams have the same code exactly when a homeomorphism of the
    sphere, and possibly a mirror image, takes one to the other. With `signs = false` only
    the shadows are compared. -/
def code (D : Diagram) (signs : Bool := true) : Array Nat := Id.run do
  let mut best := #[]
  for d in [0:D.adj.size] do
    for step in [1, 3] do
      if let some b := D.codeFrom signs d step best then best := b
  return best

/-- All flypes of `D`. At a crossing with ends `p, q, r, s` in cyclic order, `p` and `q`
    enter a tangle that has two more ends. The flype turns the tangle over and moves the
    crossing to the other side of it. -/
def flypes (D : Diagram) : Array Diagram := Id.run do
  let m := D.adj.size
  let (face, count) := D.faces
  let mut onFace := Array.replicate count #[]
  for d in [0:m] do onFace := onFace.modify face[d]! (·.push d)
  let mut out := #[]
  for p in [0:m] do
    let q := rot p 1
    let r := rot p 2
    let s := rot p 3
    let a1 := D.adj[p]!
    let a2 := D.adj[q]!
    if a1 / 4 == p / 4 || a2 / 4 == p / 4 || a1 / 4 == a2 / 4 && a1 == rot a2 1 then continue
    for x in onFace[face[s]!]! do
      if x == s || x == D.adj[s]! || x == p || x == a1 then continue
      for y in onFace[face[q]!]! do
        if y == q || y == a2 || y == r || y == D.adj[r]! then continue
        if face[D.adj[x]!]! != face[D.adj[y]!]! then continue
        if x == D.adj[y]! || x == y then continue
        -- the crossings of the tangle
        let cut d := d == x || d == y || d == D.adj[x]! || d == D.adj[y]!
        let mut inT := (Array.replicate D.size false).set! (a1 / 4) true
        let mut stack := #[a1 / 4]
        for _ in [0:D.size] do
          let some c := stack.back? | break
          stack := stack.pop
          for i in [0:4] do
            let d := 4 * c + i
            let k := D.adj[d]! / 4
            unless cut d || k == p / 4 || inT[k]! do
              inT := inT.set! k true
              stack := stack.push k
        let t1 := if inT[x / 4]! then x else D.adj[x]!
        let t2 := if inT[y / 4]! then y else D.adj[y]!
        let u1 := D.adj[t1]!
        let u2 := D.adj[t2]!
        if !inT[a2 / 4]! || !inT[t1 / 4]! || !inT[t2 / 4]! || inT[u1 / 4]! || inT[u2 / 4]! then
          continue
        let tangle := inT
        let turn d := if tangle[d / 4]! then d / 4 * 4 + (5 - d % 4) % 4 else d
        let mut adj := Array.replicate m 0
        for d in [0:m] do adj := adj.set! (turn d) (turn D.adj[d]!)
        let os := D.adj[s]!
        let or := D.adj[r]!
        for (a, b) in [(os, turn a2), (or, turn a1), (s, turn t2), (r, turn t1), (p, u1), (q, u2)] do
          adj := (adj.set! a b).set! b a
        out := out.push ⟨adj⟩
  return out

/-- Pass moves. A strand that goes over (or under) `k` crossings in a row can take any other
    path with the same ends, over (or under) all that it meets. The result is `none` if some
    path meets fewer than `k` edges: then the link has a diagram with fewer crossings, or is
    split. If not, the result has the diagrams for the paths that meet exactly `k` edges.
    Reidemeister III is the case `k = 2`. -/
def passMoves (D : Diagram) : Option (Array Diagram) := Id.run do
  let m := D.adj.size
  let (face, count) := D.faces
  -- a component that is over (or under) everything can be lifted off
  if D.components.any fun comp => comp.all fun d => (D.adj[d]! + comp[0]!) % 2 == 0 && (d + comp[0]!) % 2 == 0 then
    return none
  let mut out := #[]
  for start in [0:m] do
    let level := D.adj[start]! % 2
    if start % 2 == level then continue
    -- The run goes from the middle of the edge of `start` to the middle of the edge that
    -- ends at `stop`. Without it, the two faces beside each of its edges are one face.
    let mut group := Array.range count
    let mut removed := Array.replicate D.size false
    let mut onRun := Array.replicate m false
    let mut ids := #[]
    let mut x := start
    for _ in [0:m] do
      let e := D.adj[x]!
      let a := group[face[x]!]!
      let b := group[face[e]!]!
      group := group.map fun g => if g == a then b else g
      onRun := (onRun.set! x true).set! e true
      if e % 2 != level then break
      removed := removed.set! (e / 4) true
      ids := ids.push (e / 4)
      x := rot e 2
    let k := ids.size
    let stop := D.adj[x]!
    let goal := group[face[x]!]!
    -- all shortest paths, as lists of darts whose left face the path leaves
    let mut paths : Array (Array Nat × Nat) := #[(#[], group[face[start]!]!)]
    let mut seen := (Array.replicate count false).set! paths[0]!.2 true
    for len in [0:k + 1] do
      if paths.any (·.2 == goal) then
        if len < k then return none
        break
      if len == k then break
      let mut next := #[]
      for (path, f) in paths do
        for d in [0:m] do
          if !onRun[d]! && group[face[d]!]! == f then
            let g := group[face[D.adj[d]!]!]!
            unless seen[g]! do next := next.push (path.push d, g)
      for (_, g) in next do seen := seen.set! g true
      paths := next
    let gone := removed
    -- follow a strand through the crossings that are gone
    let resolve (d : Nat) : Nat := Id.run do
      let mut d := d
      for _ in [0:m] do
        if !gone[d / 4]! then break
        d := D.adj[rot d 2]!
      return d
    if gone[resolve start / 4]! || gone[resolve stop / 4]! then continue
    for (path, f) in paths do
      if f != goal then continue
      if path.any fun d => gone[resolve d / 4]! || gone[resolve D.adj[d]! / 4]! then continue
      let mut adj := D.adj
      -- first close the strands under the run, then cut them again where the new path goes
      for d in [0:m] do
        unless gone[d / 4]! do adj := adj.set! d (resolve D.adj[d]!)
      let shift := if level == 1 then 0 else 1
      let mut last := resolve start
      for d in path, c in ids do
        let z := resolve d
        let z' := resolve D.adj[d]!
        let end' i := 4 * c + (i + shift) % 4
        for (a, b) in [(end' 0, z), (end' 2, z'), (end' 3, last)] do
          adj := (adj.set! a b).set! b a
        last := end' 1
      let z := resolve stop
      out := out.push ⟨(adj.set! last z).set! z last⟩
  return some out

/-- The unknot, with one kink. -/
def unknot : Diagram := ⟨#[1, 0, 3, 2]⟩

/-- Put `E` beside `D` and join them at dart `d` of `D` and dart `e` of `E`: cut the two
    edges and connect the four ends. -/
def connect (D E : Diagram) (d e : Nat) : Diagram :=
  let m := D.adj.size
  let d' := D.adj[d]!
  let e' := E.adj[e]! + m
  let adj := D.adj ++ E.adj.map (· + m)
  ⟨(((adj.set! d e').set! e' d).set! d' (e + m)).set! (e + m) d'⟩

/-- All connected sums of the links of `D` and `E`: each choice of components, of
    direction, and of the mirror image of `E`. -/
def connectedSums (D E : Diagram) : Array Diagram := Id.run do
  let mut out := #[]
  for F in [E, E.mirror] do
    for a in D.components do
      for b in F.components do
        let d := a[0]!
        let e := b[0]!
        out := (out.push (D.connect F d e)).push (D.connect F d F.adj[e]!)
  return out

/-- `D` and `E` side by side as a split link. A diagram must be connected, so one edge of
    `E` lies over one edge of `D`. -/
def splitUnion (D E : Diagram) : Diagram :=
  let m := D.adj.size
  let c := m + E.adj.size
  let d' := D.adj[0]!
  let e' := E.adj[0]! + m
  -- crossings `c` and `c + 4`: the edge of `D` goes under both, the edge of `E` over both
  let adj := D.adj ++ E.adj.map (· + m) ++ Array.replicate 8 0
  ⟨#[(0, c), (c + 2, c + 4), (c + 6, d'), (m, c + 1), (c + 3, c + 7), (c + 5, e')].foldl
    (fun adj (a, b) => (adj.set! a b).set! b a) adj⟩

/-- A PD code: one `[a, b, c, d]` for each crossing, counterclockwise from an under end. The
    result is `none` if this is not a connected diagram on the sphere. -/
def ofPD (pd : Array (Array Nat)) : Option Diagram := Id.run do
  let ends := pd.flatten
  if pd.any (·.size != 4) then return none
  let mut adj := #[]
  for d in [0:ends.size] do
    let hits := (Array.range ends.size).filter fun e => e != d && ends[e]! == ends[d]!
    if hits.size != 1 then return none
    adj := adj.push hits[0]!
  let D : Diagram := ⟨adj⟩
  return if D.isSpherical then some D else none

/-- The PD code of a diagram: edges are numbered along the components, and each crossing
    starts at the end where the under strand comes in. -/
def toPD (D : Diagram) : Array (Array Nat) := Id.run do
  let mut label := Array.replicate D.adj.size 0
  let mut start := Array.replicate D.size 0
  let mut k := 1
  for comp in D.components do
    for d in comp do
      let e := D.adj[d]!
      label := (label.set! d k).set! e k
      if e % 2 == 0 then start := start.set! (e / 4) e
      k := k + 1
  let number := label
  return start.map fun e => #[0, 1, 2, 3].map fun i => number[rot e i]!

end Diagram

end ConwayEnumeration
