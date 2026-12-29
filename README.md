# Rational tangles

A Lean 4 + Autoform project whose first milestone is Conway's classification
of rational tangles:

> Two rational tangles are isotopic if and only if they have the same fraction.

**Origin.** J.H. Conway, “An Enumeration of Knots and Some of Their Algebraic
Properties”, in Leech (ed.), *Computational Problems in Abstract Algebra*,
Pergamon, 1970, pp. 329–358. Cited only; the 1970 PDF is not in this
repository.

**Working source.** Louis H. Kauffman and Sofia Lambropoulou, “On the
classification of rational tangles”, *Adv. Appl. Math.* **33** (2004) 199–237,
[arXiv:math/0311499](https://arxiv.org/abs/math/0311499). The adopted PDF is
at `blueprint/sources/kauffman-lambropoulou-2004.pdf`.

**Blueprint:** [Browse the formalization blueprint](blueprint/README.md).

**Plain-English explainer:** <https://tangentproofs.github.io/conway-knots/learn/>. Every headline statement read back into English, with proof outlines, quizzes, an honest review of what is and isn't proved, and browsable source (sources in `learn/`).

Developed with [AutoformBot](https://github.com/facebookresearch/autoform-bot).

- `lean-toolchain` and `lakefile.toml` pin Lean and Mathlib `v4.35.0-rc1`.
  Prefer `lake exe cache get` before building Mathlib targets.
- Classification is proved via the integral coloring of Kauffman–Lambropoulou
  §5 (Theorem 4), not via Tait flyping.

## Knot enumeration (Conway's census)

`enumerate_knots` lists prime knots and links by Conway's method: algebraic tangles,
substituted into basic polyhedra. It covers the range of his 1970 tables.

```sh
lake build enumerate_knots
lake exe enumerate_knots 11 --check           # knots, about 1 minute
lake exe enumerate_knots 10 --links --check   # links with 2 or more components
lake exe enumerate_knots 7 --rational         # only rational (2-bridge) knots
lake test
```

| crossings | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| knots, alternating | 1 | 1 | 2 | 3 | 7 | 18 | 41 | 123 | 367 |
| knots, non-alternating | 0 | 0 | 0 | 0 | 0 | 3 | 8 | 42 | 185 |
| links, alternating | 0 | 1 | 1 | 5 | 7 | 21 | 55 | 174 | |
| links, non-alternating | 0 | 0 | 0 | 1 | 2 | 8 | 28 | 113 | |

There is also one link with 2 crossings, the Hopf link. Links are counted without
orientation, and all entries are up to mirror image.

**What this shows.** The program is not a formal proof. The alternating lists use the Tait
flyping theorem, which is not formalized here. Entries of the non-alternating lists are
different because their invariants differ. If two diagrams have the same invariants, the
program takes them as one link, so these counts are lower bounds; they are equal to the
known counts. See `src/ConwayEnumeration/Census.lean`.

**Outside check.** `--match FILE` compares the list with named PD codes. In December 2026,
all 801 knots of KnotInfo with at most 11 crossings and all 417 links of LinkInfo with at
most 10 crossings matched one-to-one. The data is not in this repository because of its
license (GPL); it is in the Python package `database_knotinfo`. Each line of FILE is a name,
a space and a PD code.

**Limits.**

- The comparison is with the modern, corrected tables, not with the printed pages of 1970.
  Conway's table lists the Perko pair as two knots; here it is one.
- The order of polyhedron vertices, and of `10*`, `10**`, `10***`, is our own. So a notation
  such as `6*1.1.2.2.1.-2` is not always spelled as in Conway's table. A minus sign marks a
  piece that is reversed from the alternating diagram.
- For links with 11 crossings, which Conway did not list, the match with LinkInfo is not
  one-to-one. `--check` stops at 10 for links.

The enumerator does not import Mathlib or `RationalTangles`. `lake build` builds both; run
`lake exe cache get` first.
