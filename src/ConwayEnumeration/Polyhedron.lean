/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration.Diagram
import Std.Data.HashSet

/-!
# Basic polyhedra

A basic polyhedron is a prime 4-valent plane shadow with no bigon. This file derives
them; there is no table.

The Tait graph of a prime shadow is 2-connected. For each edge of a 2-connected graph,
deletion or contraction gives a 2-connected graph (Tutte). So each prime shadow with
`n + 1` crossings comes from a prime shadow with `n` crossings: pinch two edges of one
face together to make a crossing.
-/

namespace ConwayEnumeration

/-- Make a crossing from the edges of darts `x` and `y`, which have the same left face. -/
def Diagram.pinch (D : Diagram) (x y : Nat) : Diagram :=
  let m := D.adj.size
  let x' := D.adj[x]!
  let y' := D.adj[y]!
  let adj := D.adj ++ #[x, x', y, y']
  ⟨(((adj.set! x m).set! x' (m + 1)).set! y (m + 2)).set! y' (m + 3)⟩

/-- The prime shadows with one more crossing, without repeats up to homeomorphism. -/
def nextShadows (shadows : Array Diagram) (keep : Diagram → Bool := fun _ => true) :
    Array Diagram := Id.run do
  let mut seen : Std.HashSet (Array Nat) := {}
  let mut out := #[]
  for D in shadows do
    let (face, _) := D.faces
    for x in [0:D.adj.size] do
      for y in [x + 1:D.adj.size] do
        if face[x]! == face[y]! && D.adj[x]! != y then
          let E := D.pinch x y
          if keep E && E.isPrime then
            let k := E.code (signs := false)
            unless seen.contains k do
              seen := seen.insert k
              out := out.push E
  return out

/-- The shadow of the Hopf link, the only prime shadow with two crossings. -/
def hopfShadow : Diagram := ⟨#[5, 4, 7, 6, 1, 0, 3, 2]⟩

/-- `primeShadows n` has at place `c` the prime shadows with `c` crossings, for `2 ≤ c ≤ n`. -/
def primeShadows (n : Nat) : Array (Array Diagram) := Id.run do
  let mut out := #[#[], #[], #[hopfShadow]]
  for c in [3:n + 1] do out := out.push (nextShadows out[c - 1]!)
  return out

/-- At place `c`, the basic polyhedra with `c` vertices, for `2 ≤ c ≤ n`. -/
def basicPolyhedra (n : Nat) : Array (Array Diagram) :=
  let shadows := primeShadows (n - 1)
  let last := nextShadows (shadows.back?.getD #[]) (fun D => !D.hasBigon)
  (shadows.map (·.filter fun D => !D.hasBigon)).push last

/-- The label of polyhedron number `i` with `c` vertices: `6*`, `10*`, `10**`, ... The
    order of the stars and of the vertices is our own, not Conway's. -/
def polyhedronLabel (c i : Nat) : String :=
  s!"{c}{String.ofList (List.replicate (i + 1) '*')}"

end ConwayEnumeration
