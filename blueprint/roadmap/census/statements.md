# Census completeness and distinctness: proposal for review

Status: partial, specification only; no census theorem is proved or assumed here.
Issue #6 requires review of the exact statements before proof work. The names
below are proposed mathematical declarations, not existing Lean declarations.
Approval of this document does not constitute a proof.

## Model and equivalence

Use tame unoriented, unlabelled links in the oriented 3-sphere, represented by
piecewise-linear embeddings of a finite nonempty disjoint union of circles.
Component parametrizations, component order, and component orientations are
forgotten. A knot has exactly one component.

Write `AmbientIsotopic(K, L)` when an ambient isotopy of the 3-sphere, starting
at the identity, takes the image of K to the image of L. Fix a reflection `r`
of the 3-sphere and define

    CensusEquivalent(K, L) :=
      AmbientIsotopic(K, L) or AmbientIsotopic(K, r(L)).

Thus mirrors are identified, as they are by the executable. Ordinary ambient
isotopy alone would demand a different census. No mutation equivalence is
included. The choice to identify mirrors needs explicit reviewer approval.

`crossingNumber(K)` is the minimum number of crossings over all regular
sphere diagrams representing K, not the size of the supplied diagram and not
the stored `Link.crossings` field. `componentCount(K)` counts circles.
`Prime(K)` means K is nontrivial, nonsplit, and every connected-sum
decomposition of K along a sphere meeting K in two points has an unknot
factor. Nontrivial excludes the unknot; nonsplit excludes a sphere disjoint
from K separating nonempty sublinks. This definition applies to knots and
multicomponent links. It is not the Boolean `Diagram.isPrime` test.

A verified interpretation `realize(D)` is needed for valid sphere diagrams.
Validity must include: the adjacency length is four times the crossing count;
all adjacency values are in range; adjacency is a fixed-point-free involution;
and the rotation system is connected and spherical. The current raw `Diagram`
structure imposes none of these conditions. Its `isSpherical` Boolean alone
must not silently replace validity. The interpretation must agree with the
PD convention (even darts under, odd darts over). A diagram model adequate
for arbitrary links must also support crossing-free components and
disconnected diagrams, even though census entries use connected diagrams.

## Exact target lists

Use the existing executable's computation, with a report callback that does
nothing, in the identity monad:

    S_knots := census (m := Id) true 11 (fun _ _ => pure ())
    S_links := census (m := Id) false 10 (fun _ _ => pure ())
    KEntries := S_knots.links.filter (fun e => e.profile.components == 1)
    LEntries := S_links.links.filter (fun e => e.profile.components != 1)

These expressions specify the final arrays, in their actual order. The link
filter matches `runCensus`; the soundness target below must prove it selects
at least two components. Entry interpretation is
`realize(e.profile.diagram)`, after proving validity. The stored component
count must be proved equal to the interpreted component count. Neither a
replacement generator nor a table of expected counts defines these lists.

## Proposed theorem statements

All quantifiers over K below range over the geometric link model just fixed.
There are no classification, invariant-separation, or completeness hypotheses
in these final targets.

1. `census_knots_complete`: for every K, if `Prime(K)`,
   `componentCount(K) = 1`, and `crossingNumber(K) <= 11`, there exists
   `i : Fin KEntries.size` such that
   `CensusEquivalent(K, realize(KEntries[i].profile.diagram))`.
2. `census_links_complete`: for every K, if `Prime(K)`,
   `2 <= componentCount(K)`, and `crossingNumber(K) <= 10`, there exists
   `i : Fin LEntries.size` such that
   `CensusEquivalent(K, realize(LEntries[i].profile.diagram))`.
3. `census_knots_distinct`: for all `i j : Fin KEntries.size`,
   `CensusEquivalent(realize(KEntries[i].profile.diagram),
   realize(KEntries[j].profile.diagram))` implies `i = j`.
4. `census_links_distinct`: the same implication for all
   `i j : Fin LEntries.size` using LEntries.
5. `census_entries_sound`: every entry of each list has a valid diagram,
   represents a prime link, has crossing number equal to `e.crossings`, and
   has component count equal to `e.profile.components`; entries of KEntries
   have one component and crossing number at most 11, and entries of LEntries
   have at least two components and crossing number at most 10.

The last target prevents completeness and distinctness from concealing
extraneous, composite, split, or incorrectly graded entries. Distinctness
quantifies over indices, so identical records at different indices are
also forbidden. It makes no claim that agreeing invariant profiles imply
isotopy outside these lists.

## Proof obligations and separately labelled inputs

No new axioms are proposed. Before any conditional intermediate theorem is
used, its inputs must be explicit, individually named, and tracked as
unproved until discharged. Such a theorem must be labelled conditional and
must not be reported as one of the unconditional targets above.

- `DiagramRealization`: construct the geometric model, validity predicate,
  realization, component correspondence, and Reidemeister correspondence.
- `AssemblyCoverage`: prove the required algebraic/polyhedral shadow
  coverage in these bounds, including the basic-polyhedron generator.
- `AlternatingFlyping`: the Tait flyping theorem of Menasco and
  Thistlethwaite, with its reduced, prime alternating hypotheses explicitly
  stated; also prove minimal crossing number for reduced alternating
  diagrams. This does not classify nonalternating links.
- `RationalPieceReduction`: justify the sign-per-piece enumeration and all
  reductions used to cover nonalternating diagrams.
- `MoveSoundness`: prove canonical-code identifications, flypes, pass moves,
  mirror handling, and every discarded-diagram criterion are sound.
- `ProfileInvariance`: prove invariance of each computed bracket and finite
  group peripheral-data invariant under the chosen equivalence, including
  component choices and mirror normalization.
- `ProfileMergeCertificates`: supply actual equivalence witnesses for each
  discarded candidate merged by `Profile.agree`, including matches against
  smaller, composite, and split links. Equality of profiles is not such a
  witness. Invariance only proves separation when profiles differ.
- `FiniteExecution`: connect verified finite execution to the actual census
  arrays, including termination, indexing safety, and the recursive
  composite/split bookkeeping. Matching expected counts is insufficient.

These are obligations, not assumed literature theorems packaged as axioms.
The current census documentation explicitly leaves coverage unformalized and
notes that profile merging can hide links. The rational-tangle track does
not by itself supply a classification of closed knots or all prime links.

## Review gate

Please review the geometric model, mirror convention, primality definition,
exact list expressions, and five targets before proof development. After
approval, encode the agreed definitions and propositions in Lean on the
pinned Lean and Mathlib v4.35.0-rc1 versions. This proposal introduces no
`axiom`, `sorry`, proof stub, or weakened substitute theorem. Issue #6 remains
open until the full proof obligations are discharged.
