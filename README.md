# Finite Tests for Pattern Avoidance in Powers of Permutations

Proof snapshot for [Jin Xu, preprint v1](https://doi.org/10.5281/zenodo.25646111).
The associated series is [10.5281/zenodo.25646110](https://doi.org/10.5281/zenodo.25646110).

The computation of powers uses zero-based positions. The first positive exponent
is counted from one. A progression starts at index zero and its window counts
terms. This distinction is essential for the Jacobsthal and spacing statements.

## Verification scope

Use Lean 4.37.1 and its bundled Std. Run `lake build` to build the two
independent statements and their solutions. The declarations with proof
placeholders in Statements/ are the input specifications to Comparator.
The proved declarations in PowerTests.lean are imported by Proofs/ without
any such placeholders. The solution is assembled in topological order from
the v1 archive with module syntax, explicit exposure of definitions and
separate sections to preserve namespace scope. A small number of auxiliary
definitions and the existence proof for Landau's maximum are made public.
This preserves generated pattern-matching declarations across the two sides.

The two configurations in checks/ cover 305 public theorems and the shared
existence lemmas used in definitions. The name Windows refers to the
mathematical windows. The index maps theorem names to original source files
and individual claims. It records local coverage, not an outcome of a registry
submission. The MIT license covers this proof development.

## Boundaries

This is a partial formalization of the article. At release, 27 of 33 groups
had complete local proofs. The remaining six groups only have the indicated
component results. They comprise the analytic application in Corollary 4.7,
the global estimates in Theorem 5.1, the analytic extraction in Corollaries
B.2 and C.3, the specific rational simplification and pole of Example C.4,
and the exhaustive computations in Section 6. Neither the standalone checks
nor a successful mechanical preflight for these declarations would certify
the outstanding assertions. Code and evidence for the independent numerical
tests are in the preprint's companion archive.
