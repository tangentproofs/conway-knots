/-
Copyright (c) 2026 Michal Wallace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Wallace
-/

import ConwayEnumeration

/-!
# Tests for the rational-knot enumerator

Each `#guard` runs at build time. Run them with `lake test`.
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
