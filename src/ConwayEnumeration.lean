/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration.Fraction
import ConwayEnumeration.RationalKnot
import ConwayEnumeration.Diagram
import ConwayEnumeration.Tangle
import ConwayEnumeration.Polyhedron
import ConwayEnumeration.Invariant
import ConwayEnumeration.Census

/-!
# Conway's enumeration of knots and links

An executable census of prime knots and links by the method of Conway (1970): algebraic
tangles, substituted into basic polyhedra. It covers the range of his tables: knots with at
most 11 crossings and links with at most 10.

See `ConwayEnumeration.Census` for the method, and for what is proved and what is not.
`ConwayEnumeration.RationalKnot` is a separate, faster list of the rational (2-bridge)
knots by continued fractions.
-/
