/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration.Diagram
import Std.Data.HashMap

/-!
# Invariants of links

`Profile` holds an invariant of links without orientation. It has two parts.

* The Kauffman bracket, up to a unit `± A ^ k`. This is the Jones polynomial up to a unit.
* For some finite groups `G`: the homomorphisms from the link group to `G` that send
  meridians into one conjugacy class, sorted by the images of the meridian-longitude pairs
  (the colouring polynomial of Eisermann). These numbers can separate mutants.

If two links have different invariants, they are different links. The converse is not claimed.
-/

namespace ConwayEnumeration

/-! ## Kauffman bracket -/

/-- The bracket as coefficients of `A ^ (4 k)`, up to a unit, from the lowest term. -/
def bracket (D : Diagram) : Array Int := Id.run do
  let n := D.size
  let m := D.adj.size
  -- `hist[a * (n + 2) + l]`: states with `a` smoothings of type A and `l` loops
  let mut hist := Array.replicate ((n + 1) * (n + 2)) (0 : Int)
  for state in [0:2 ^ n] do
    let mut seen := 0
    let mut loops := 0
    for d in [0:m] do
      if seen.testBit d then continue
      loops := loops + 1
      let mut x := d
      for _ in [0:m] do
        if seen.testBit x then break
        let i := x % 4
        -- A joins ends 0-1 and 2-3; B joins ends 1-2 and 3-0
        let y := if state.testBit (x / 4) then x / 4 * 4 + (i ^^^ 1) else x / 4 * 4 + (3 - i)
        seen := seen ||| (1 <<< x) ||| (1 <<< y)
        x := D.adj[y]!
    let mut a := 0
    for c in [0:n] do if state.testBit c then a := a + 1
    hist := hist.modify (a * (n + 2) + loops) (· + 1)
  -- exponent `2 a - n + 2 (l - 1)` and below, in steps of 4; shift so that all are natural
  let width := 2 * n + 4
  let mut poly := Array.replicate (2 * width) (0 : Int)
  for a in [0:n + 1] do
    for l in [1:n + 2] do
      let h := hist[a * (n + 2) + l]!
      if h != 0 then
        -- `(-1)^(l-1) (A^2 + A^-2)^(l-1)`, terms `A^(2(l-1) - 4 j)`
        let mut binom : Int := if l % 2 == 1 then h else -h
        for j in [0:l] do
          -- half of the exponent, plus `n + 1`
          let e := a + (l - 1) + (n + 1) - 2 * j
          poly := poly.modify e (· + binom)
          binom := binom * ((l - 1 - j : Nat) : Int) / ((j + 1 : Nat) : Int)
  let nonzero := (List.range poly.size).filter fun i => poly[i]! != 0
  let some lo := nonzero.head? | return #[]
  let hi := nonzero.getLast!
  let sign : Int := if poly[lo]! < 0 then -1 else 1
  return (Array.range ((hi - lo) / 2 + 1)).map fun i => sign * poly[lo + 2 * i]!

/-! ## Finite groups -/

/-- A finite group as a multiplication table on `0, ..., order - 1`; the identity is `0`. -/
structure Group where
  order : Nat
  mul : Array Nat
  inv : Array Nat
  /-- For commuting `a, b`: a number for the pair up to conjugation and up to
      `(a, b) ↦ (a⁻¹, b⁻¹)`. -/
  pairClass : Array Nat
  /-- One element of each class (closed under inverses), and all its elements. -/
  classes : Array (Nat × Array Nat)
  deriving Inhabited

namespace Group

/-- The group that permutations of `0, ..., k - 1` generate. -/
def generate (gens : Array (Array Nat)) : Group := Id.run do
  let k := gens[0]!.size
  let comp (p q : Array Nat) := p.map fun i => q[i]!   -- first `p`, then `q`
  let one := Array.range k
  let mut index : Std.HashMap (Array Nat) Nat := {(one, 0)}
  let mut elems := #[one]
  let mut i := 0
  while i < elems.size do
    for g in gens do
      let h := comp elems[i]! g
      unless index.contains h do
        index := index.insert h elems.size
        elems := elems.push h
    i := i + 1
  let n := elems.size
  let mut mul := Array.mkEmpty (n * n)
  for a in elems do for b in elems do mul := mul.push index[comp a b]!
  let mut inv := Array.replicate n 0
  for a in [0:n] do for b in [0:n] do
    if mul[a * n + b]! == 0 then inv := inv.set! a b
  let mut pairClass := Array.replicate (n * n) 0
  let mut count := 0
  for a in [0:n] do for b in [0:n] do
    if pairClass[a * n + b]! == 0 && mul[a * n + b]! == mul[b * n + a]! then
      count := count + 1
      for g in [0:n] do
        let conj x := mul[mul[inv[g]! * n + x]! * n + g]!
        pairClass := (pairClass.set! (conj a * n + conj b) count).set!
          (conj inv[a]! * n + conj inv[b]!) count
  let mut classes := #[]
  let mut done := (Array.replicate n false).set! 0 true
  for a in [0:n] do
    unless done[a]! do
      let mut c := #[]
      for g in [0:n] do
        let x := mul[mul[inv[g]! * n + a]! * n + g]!
        for y in [x, inv[x]!] do
          unless done[y]! do
            done := done.set! y true
            c := c.push y
      classes := classes.push (a, c)
  return { order := n, mul, inv, pairClass, classes }

/-- `PSL(2, p)` on the projective line. The point at infinity is `p`. -/
def psl2 (p : Nat) : Group :=
  let inverse x := ((List.range p).find? fun y => x * y % p == 1).getD 0
  generate #[
    (Array.range (p + 1)).map fun x => if x == p then p else (x + 1) % p,
    (Array.range (p + 1)).map fun x =>
      if x == p then 0 else if x == 0 then p else (p - inverse x) % p]

/-- The symmetric group on `k` points. -/
def symmetric (k : Nat) : Group :=
  generate #[(Array.range k).map fun x => (x + 1) % k,
    (Array.range k).map fun x => if x == 0 then 1 else if x == 1 then 0 else x]

end Group

/-! ## Colourings -/

/-- One crossing for the Wirtinger presentation: `out = over⁻ᵉ * in * over ᵉ`. -/
structure Wirtinger where
  over : Nat
  into : Nat
  out : Nat
  positive : Bool
  deriving Inhabited

/-- What the colouring count needs from an oriented diagram. -/
structure Presentation where
  arcs : Nat
  relations : Array Wirtinger
  /-- For each component: its first arc, and the relations it passes under, in order. -/
  longitudes : Array (Nat × Array Nat)
  /-- For each component, its self-writhe. -/
  writhe : Array Int
  /-- Arcs to choose freely. The steps give all other arcs or check a relation. -/
  seeds : Array Nat
  steps : Array (Nat × Nat)   -- (relation, 0: compute `out`, 1: compute `into`, 2: check)

/-- The Wirtinger presentation, with the fewest seeds. -/
def Presentation.ofDiagram (D : Diagram) : Presentation := Id.run do
  let n := D.size
  let comps := D.components
  -- arc of each dart; an arc starts where a component leaves an undercrossing
  let mut arc := Array.replicate D.adj.size 0
  let mut arcs := 0
  let mut heads := #[]
  let mut leaves := Array.replicate D.adj.size false   -- darts at which the traveller leaves
  let mut compOf := Array.replicate D.adj.size 0
  let mut unders : Array (Array Nat) := #[]
  for comp in comps, ci in [0:comps.size] do
    -- start just after an undercrossing, if there is one
    let k := (comp.findIdx? fun d => d % 2 == 0).getD 0
    let first := arcs
    let mut us := #[]
    for j in [0:comp.size] do
      let d := comp[(k + j) % comp.size]!
      if j != 0 && d % 2 == 0 then arcs := arcs + 1
      let e := D.adj[d]!
      arc := (arc.set! d arcs).set! e arcs
      leaves := leaves.set! d true
      compOf := (compOf.set! d ci).set! e ci
      if e % 2 == 0 then us := us.push (e / 4)
    arcs := arcs + 1
    heads := heads.push first
    unders := unders.push us
  let mut relations := #[]
  let mut writhe := Array.replicate comps.size (0 : Int)
  for c in [0:n] do
    let i := if leaves[4 * c]! then 4 * c + 2 else 4 * c      -- under strand comes in
    let o := Diagram.rot i 2
    -- the over strand goes from right to left of the under strand, or left to right
    let positive := leaves[Diagram.rot i 3]!
    relations := relations.push ⟨arc[4 * c + 1]!, arc[i]!, arc[o]!, positive⟩
    if compOf[i]! == compOf[4 * c + 1]! then
      writhe := writhe.modify compOf[i]! (· + if positive then 1 else -1)
  -- the smallest set of seeds
  let close (seeds : Array Nat) : Option (Array (Nat × Nat)) := Id.run do
    let mut known := Array.replicate arcs false
    for s in seeds do known := known.set! s true
    let mut used := Array.replicate n false
    let mut steps := #[]
    for _ in [0:n + 1] do
      for c in [0:n] do
        let r := relations[c]!
        if used[c]! || !known[r.over]! then continue
        if known[r.into]! || known[r.out]! then
          used := used.set! c true
          steps := steps.push (c, if !known[r.out]! then 0 else if !known[r.into]! then 1 else 2)
          known := (known.set! r.into true).set! r.out true
    return if known.all id then some steps else none
  let mut sets : List (Array Nat) := [#[]]
  let mut found := none
  for _ in [0:arcs] do
    sets := sets.flatMap fun s =>
      (List.range arcs).filterMap fun a => if s.all (· < a) then some (s.push a) else none
    found := sets.findSome? fun s => (close s).map fun steps => (s, steps)
    if found.isSome then break
  let (seeds, steps) := found.getD (Array.range arcs, #[])
  return { arcs, relations, writhe, seeds, steps, longitudes := heads.zip unders }

/-- Count the colourings of the arcs by one class of `G`, sorted by their peripheral
    values. The first seed is fixed, because conjugation does not change the values. -/
def colourings (P : Presentation) (G : Group) (rep : Nat) (cls : Array Nat) :
    Array (Nat × Nat) := Id.run do
  let n := G.order
  let mul a b := G.mul[a * n + b]!
  let conj (x a : Nat) (e : Bool) :=   -- `aᵉ⁻¹ x aᵉ`
    if e then mul (mul G.inv[a]! x) a else mul (mul a x) G.inv[a]!
  let free := P.seeds.size - 1
  let mut hist : Std.HashMap Nat Nat := {}
  let mut value := Array.replicate P.arcs 0
  for choice in [0:cls.size ^ free] do
    value := value.set! P.seeds[0]! rep
    let mut rest := choice
    for i in [0:free] do
      value := value.set! P.seeds[i + 1]! cls[rest % cls.size]!
      rest := rest / cls.size
    let mut ok := true
    for (c, how) in P.steps do
      let r := P.relations[c]!
      if how == 1 then value := value.set! r.into (conj value[r.out]! value[r.over]! !r.positive)
      else
        let v := conj value[r.into]! value[r.over]! r.positive
        if how == 0 then value := value.set! r.out v
        else if value[r.out]! != v then
          ok := false
          break
    if ok then
      let mut ids := #[]
      for (head, unders) in P.longitudes, w in P.writhe do
        let mer := value[head]!
        let mut l := 0
        for c in unders do
          let r := P.relations[c]!
          l := mul l (if r.positive then value[r.over]! else G.inv[value[r.over]!]!)
        for _ in [0:w.natAbs] do l := mul l (if w > 0 then G.inv[mer]! else mer)
        ids := ids.push G.pairClass[mer * n + l]!
      let key := (ids.qsort (· < ·)).foldl (fun k i => k * (n * n + 1) + i) 0
      hist := hist.alter key fun c => some (c.getD 0 + 1)
  return hist.toArray.qsort fun a b => a.1 < b.1

/-- The groups in use, from fast to slow. With the bracket they separate all prime knots with
    at most 11 crossings and all prime links with at most 10. -/
def invariantGroups : Array Group :=
  #[Group.psl2 5, Group.psl2 7, Group.symmetric 5, Group.psl2 13]

/-- Is the first list smaller, in dictionary order? -/
def lexLT (a b : Array Int) : Bool := Id.run do
  for x in a, y in b do
    if x < y then return true
    if y < x then return false
  return a.size < b.size

/-- Divide out the unit: the first coefficient is made positive. -/
def normalizeSign (p : Array Int) : Array Int :=
  if p.getD 0 0 < 0 then p.map (- ·) else p

/-- The bracket of the mirror image. -/
def mirrorBracket (p : Array Int) : Array Int := normalizeSign p.reverse

/-- The bracket up to mirror image. -/
def bracketKey (p : Array Int) : Array Int :=
  let q := mirrorBracket p
  if lexLT q p then q else p

/-- The product of two polynomials. -/
def polyMul (p q : Array Int) : Array Int := Id.run do
  let mut out := Array.replicate (p.size + q.size - 1) 0
  for i in [0:p.size] do for j in [0:q.size] do
    out := out.modify (i + j) (· + p[i]! * q[j]!)
  return out

/-- A diagram with the parts of its invariant that are already known. -/
structure Profile where
  diagram : Diagram
  components : Nat
  bracket : Array Int
  /-- `values[i]`: the colourings by group number `i`, for each class. -/
  values : Thunk (Array (Thunk (Array (Array (Nat × Nat)))))
  /-- The same for the mirror image. -/
  mirrorValues : Thunk (Array (Thunk (Array (Array (Nat × Nat)))))
  deriving Inhabited

/-- The invariant of a diagram whose bracket is known. The colourings are computed only
    when they are needed. -/
def Profile.ofBracket (groups : Array Group) (D : Diagram) (b : Array Int) : Profile :=
  let values (D : Diagram) : Thunk (Array (Thunk (Array (Array (Nat × Nat))))) := .mk fun _ =>
    let P := Presentation.ofDiagram D
    groups.map fun G => .mk fun _ => G.classes.map fun (rep, cls) => colourings P G rep cls
  { diagram := D, components := D.components.size, bracket := b
    values := values D, mirrorValues := values D.mirror }

/-- The invariant of a diagram. -/
def Profile.of (groups : Array Group) (D : Diagram) : Profile :=
  .ofBracket groups D (ConwayEnumeration.bracket D)

/-- Do the invariants agree, for the links or for one link and the mirror image of the
    other? If this is false, the links are different, also up to mirror image. -/
def Profile.agree (P Q : Profile) : Bool :=
  let same (vs ws : Thunk (Array (Thunk (Array (Array (Nat × Nat)))))) :=
    (List.range vs.get.size).all fun i => vs.get[i]!.get == ws.get[i]!.get
  P.components == Q.components &&
    (P.bracket == Q.bracket && same P.values Q.values ||
     P.bracket == mirrorBracket Q.bracket && same P.values Q.mirrorValues)

end ConwayEnumeration
