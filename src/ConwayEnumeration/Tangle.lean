/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration.Diagram

/-!
# Algebraic tangles

A tangle here is a shadow with four free ends. `Tangle.enumerate` lists the
algebraic tangles with a given number of crossings, with their Conway notation.

* `k` is a row of `k` crossings.
* `t u` is the product: reflect `t`, then add `u` on the right.
* `(t, u, ...)` is the ramification `t 0 + u 0 + ...`; `+` marks after it are added
  crossings.
* `t 0` is the reflection of `t`.

By flypes, the single crossings in a row can always be moved to its right end, so a row
is one or more vertical tangles and then `k` crossings.

Each crossing also has a *piece* number. A piece is a rational tangle, a run of twists,
or a single crossing. A rational tangle that is not alternating can be simplified, so one
sign for each piece is enough for the diagrams that are not alternating.
-/

namespace ConwayEnumeration

/-- A part of a notation. -/
inductive Token where
  | text (s : String)
  /-- The place for the sign of a piece. -/
  | sign (piece : Nat)
  /-- `k` marks `+` (or `-`) for a piece of `k` crossings that is added to a ramification. -/
  | marks (piece k : Nat)
  deriving Inhabited

/-- A tangle shadow. A dart `d` with `adj[d] = free` is one of the four `ends`, which are
    in cyclic order NW, SW, SE, NE. -/
structure Tangle where
  adj : Array Nat
  ends : Array Nat
  /-- The piece of each crossing. -/
  piece : Array Nat
  pieces : Nat
  /-- Conway notation. -/
  name : Array Token
  /-- Is the whole tangle one rational piece? -/
  rational : Bool
  deriving Inhabited

namespace Tangle

/-- Marks a free end. -/
def free : Nat := 1000000

/-- One crossing. -/
def crossing : Tangle where
  adj := #[free, free, free, free]
  ends := #[0, 1, 2, 3]
  piece := #[0]
  pieces := 1
  name := #[.sign 0, .text "1"]
  rational := true

/-- Reflection in the NW-SE axis. A shadow has no over or under, and we keep the
    counterclockwise order of ends by reading each crossing in the reverse order. -/
def reflect (t : Tangle) : Tangle :=
  let f d := if d == free then free else d / 4 * 4 + (4 - d % 4) % 4
  { t with
    adj := (Array.range t.adj.size).map fun d => f t.adj[f d]!
    ends := #[f t.ends[0]!, f t.ends[3]!, f t.ends[2]!, f t.ends[1]!] }

/-- Put `u` after `t` in one array, with no new edge. If `merge`, all crossings are one piece. -/
def shift (t u : Tangle) (merge : Bool) : Array Nat × Array Nat × Array Nat :=
  let k := t.adj.size
  let f d := if d == free then free else d + k
  (t.adj ++ u.adj.map f, u.ends.map f,
    if merge then Array.replicate (t.piece.size + u.piece.size) 0
    else t.piece ++ u.piece.map (· + t.pieces))

/-- Horizontal sum. The caller gives the notation. -/
def add (t u : Tangle) (merge : Bool) (name : Array Token) : Tangle :=
  let (adj, e, piece) := shift t u merge
  let join (adj : Array Nat) (a b : Nat) := (adj.set! a b).set! b a
  { adj := join (join adj t.ends[3]! e[0]!) t.ends[2]! e[1]!
    ends := #[t.ends[0]!, t.ends[1]!, e[2]!, e[3]!]
    piece, name
    pieces := if merge then 1 else t.pieces + u.pieces
    rational := merge }

/-- A digit of Conway notation; a number of 10 or more is in parentheses. -/
def digit (k : Nat) : String := if k < 10 then s!"{k}" else s!"({k})"

/-- A row of `k ≥ 1` crossings. -/
def twists (k : Nat) : Tangle :=
  let t := (List.range (k - 1)).foldl (fun t _ => t.add crossing true #[]) crossing
  { t with name := #[.sign 0, .text (digit k)] }

/-- Add `k` to every piece number in a notation. -/
def shiftName (k : Nat) (name : Array Token) : Array Token :=
  name.map fun
    | .text s => .text s
    | .sign p => .sign (p + k)
    | .marks p m => .marks (p + k) m

/-- `h k`: the product of a row `h` and `k` crossings. -/
def mulTwists (h : Tangle) (k : Nat) : Tangle :=
  let v := h.reflect
  if h.rational then v.add (twists k) true (h.name.push (.text (digit k)))
  else v.add (twists k) false (h.name ++ shiftName h.pieces (twists k).name)

/-- `(h₁, h₂, ...)` and `k` extra crossings. -/
def ramify (hs : List Tangle) (k : Nat) : Tangle :=
  match hs with
  | [] => crossing
  | h :: rest =>
    let t := rest.foldl (fun t u =>
      t.add u.reflect false (t.name ++ #[.text ","] ++ shiftName t.pieces u.name)) h.reflect
    if k = 0 then { t with name := #[.text "("] ++ t.name ++ #[.text ")"] }
    else
      t.add (twists k) false
        (#[.text "("] ++ t.name ++ #[.marks t.pieces k, .text ")"])

/-- Sequences of at least `least` tangles from `rows` with `c` crossings in total. -/
partial def sequences (rows : Array (Array Tangle)) (c least : Nat) : List (List Tangle) :=
  if c = 0 then (if least = 0 then [[]] else [])
  else (List.range c).flatMap fun i =>
    if i = 0 then []   -- a row has at least two crossings
    else
      let tails := sequences rows (c - i - 1) (least - 1)
      if tails.isEmpty then []
      else rows[i + 1]!.toList.flatMap fun t => tails.map (t :: ·)

/-- `rows[c]`: the rows (horizontal tangles) with `c` crossings, for `2 ≤ c ≤ n`. Each
    vertical tangle is the reflection of a row. -/
def rows (n : Nat) : Array (Array Tangle) := Id.run do
  let mut out : Array (Array Tangle) := #[#[], #[]]
  for c in [2:n + 1] do
    let mut here := #[twists c]
    for k in [1:c - 1] do
      for h in out[c - k]! do here := here.push (h.mulTwists k)
    for k in [0:c - 1] do
      for hs in sequences out (c - k) 2 do here := here.push (ramify hs k)
    out := out.push here
  return out

/-- All tangles with `c` crossings: one crossing, a row, or a reflected row (`t 0`). -/
def withCrossings (rows : Array (Array Tangle)) (c : Nat) : Array Tangle :=
  if c = 1 then #[crossing]
  else rows[c]! ++ rows[c]!.map fun t => { t.reflect with name := t.name.push (.text "0") }

/-- Numerator closure, as a shadow. -/
def close (t : Tangle) : Diagram :=
  let join (adj : Array Nat) (a b : Nat) := (adj.set! a b).set! b a
  ⟨join (join t.adj t.ends[0]! t.ends[3]!) t.ends[1]! t.ends[2]!⟩

end Tangle

/-- A shadow made from tangles, with its pieces and notation. -/
structure Assembly where
  shadow : Diagram
  piece : Array Nat
  pieces : Nat
  name : Array Token
  deriving Inhabited

/-- Closed algebraic tangles (polyhedron `1*`) with `n` crossings. -/
def Assembly.algebraic (rows : Array (Array Tangle)) (n : Nat) : Array Assembly :=
  rows[n]!.map fun t => ⟨t.close, t.piece, t.pieces, dropParens t.name⟩
where
  /-- Conway writes `a,b,c` for the closure of `(a,b,c)`. -/
  dropParens (name : Array Token) : Array Token := Id.run do
    let mut depth := 0
    for t in name, i in [0:name.size] do
      if let .text s := t then
        if s == "(" then depth := depth + 1
        if s == ")" then depth := depth - 1
      if depth == 0 && i + 1 < name.size then return name
    return name.extract 1 (name.size - 1)

/-- Put one tangle at each vertex of the basic polyhedron `P`. -/
def Assembly.substitute (label : String) (P : Diagram) (ts : Array Tangle) : Assembly := Id.run do
  let mut adj := #[]
  let mut piece := #[]
  let mut pieces := 0
  let mut name := #[.text label]
  let mut ends : Array Nat := #[]
  let mut first := true
  for t in ts do
    let k := adj.size
    adj := adj ++ t.adj.map fun d => if d == Tangle.free then d else d + k
    ends := ends ++ t.ends.map (· + k)
    let p := pieces
    piece := piece ++ t.piece.map (· + p)
    unless first do name := name.push (.text ".")
    name := name ++ Tangle.shiftName p t.name
    pieces := pieces + t.pieces
    first := false
  for d in [0:P.adj.size] do adj := adj.set! ends[d]! ends[P.adj[d]!]!
  return ⟨⟨adj⟩, piece, pieces, name⟩

/-- Print the notation; `negative p` puts a minus sign on piece `p`. -/
def Assembly.notation (a : Assembly) (negative : Nat → Bool) : String :=
  String.join (a.name.toList.map fun
    | .text s => s
    | .sign p => if negative p then "-" else ""
    | .marks p k => String.ofList (List.replicate k (if negative p then '-' else '+')))

end ConwayEnumeration
