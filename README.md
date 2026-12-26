# Finite Tests for Pattern Avoidance in Powers of Permutations

Proof snapshot for [Jin Xu, preprint v1](https://doi.org/10.5281/zenodo.25646111).
The associated series is [10.5281/zenodo.25646110](https://doi.org/10.5281/zenodo.25646110).

The computation of powers uses zero-based positions. The first positive exponent
is counted from one. A progression starts at index zero and its window counts
terms. This distinction is essential for the Jacobsthal and spacing statements.

## Current verification

[Results, configurations and run links](VERIFICATION.md) · [Declaration index](verification-index.json)

The checks cover all 33 groups of mathematical results in preprint v1.
Start with the index for the exact revision of each proof. The 36 full
mechanical preflights include the analytic bounds, growth and table checks.
The verification notes below follow the development in chronological order.
The proof source is unchanged from [the last proof commit](https://github.com/XenoAmess/permutation-powers-palomar/tree/8092128f0d020587b460a4b63d19299f25caf5e2).

## Original verification scope

Use Lean 4.37.1 and its bundled Std. Run `lake build` to build the two
independent statements and their solutions. The declarations with proof
placeholders in Statements/ are the input specifications to Comparator.
The proved declarations in PowerTests.lean are imported by Proofs/ without
any such placeholders. The solution is assembled in topological order from
the v1 archive with module syntax, explicit exposure of definitions and
separate sections to preserve namespace scope. A small number of auxiliary
definitions and the existence proof for Landau's maximum are made public.
This preserves generated pattern-matching declarations across the two sides.

The two initial configurations in checks/ cover 305 public theorems and the shared
existence lemmas used in definitions. The name Windows refers to the
mathematical windows. The index maps theorem names to original source files
and individual claims. It records local coverage, not an outcome of a registry
submission. The original code uses the MIT license. Later third-party contributions retain their own licenses.

## Scope at the original release

At the original release, 27 of 33 groups
had complete local proofs. The remaining six groups then had the indicated
component results. They comprise the analytic application in Corollary 4.7,
the global estimates in Theorem 5.1, the analytic extraction in Corollaries
B.2 and C.3, the specific rational simplification and pole of Example C.4,
and the exhaustive computations in Section 6. Subsequent checks cover these six groups. Code and evidence for the independent numerical
tests are in the preprint's companion archive.

## Additional checks for Example C.4

The initial archive and proof-index.json describe the original proof snapshot
at b7bf5956d798641e07c0a69898af456dd721f67c. The supplements concern the same
published example. They leave the paper and the archived source files intact.

* Formula compares the two state equations and their elimination with the
  permutation counts in every bidegree. The polynomial operator Q acts by
  multiplication by 1 - y(x + x^2 + x^5). Three shared existence statements
  support choice.
* The separate project in Analytic uses Lean and Mathlib v4.37.1. Run
  lake exe cache get and lake build there. Challenge.lean is the input
  specification. PowerAnalysis.lean proves that the specialization at y = 1
  has meromorphic order -2 at a positive real root in (0,1).
  This check includes no asymptotic coefficient estimates.

## Section 6

The Scan configuration proves correctness of the longest-prefix scan and
a necessary condition for a first hit. For every occurrence the length sum,
product bound and cap on candidate block sizes hold for the same partition.
Replacing masks by maximal supersets preserves a cover. The branching
equivalence holds for any uncovered exponent, with multiplicities retained.
No computation of all entries of Table 1 is asserted by this check.

## Loop polynomials

The Rates check in Analytic establishes the unique positive root for
nontrivial alphabets containing one, strict comparison under inclusion,
the closed disk exclusion over the complex numbers, simplicity at the
real root, and order exactly h for the pole in (9) at y = 1. RateStatement
is the input specification and Rates is the solution. General path sums,
coefficient asymptotics and the full growth spectrum remain outside this
check.

## Table 1, partition maxima and lower bounds

The Rows configuration checks both partition maxima for every size from
1 through 15. It proves the correctness of executable longest-prefix
matching against classical pattern containment, and checks the displayed
lower bounds on H by testing each witness at every earlier positive exponent
and at the claimed first hit. The individual exclusions required for the
middle row's upper bounds are a separate verification task.

## Exact table values

The Table configuration extends Rows and proves the three displayed
quantities jointly at every length from 1 to 15, and the three candidates
and residues for the length-15 example. It uses the same implication
from first hits to covering assignments as the scan check.

Each mask stores successful exponents in bits 0 to 255. At a node we
select a surviving exponent z no greater than the proposed bound B.
It is large enough that a block of selected size k failing at z must
have length less than k+z. All such choices are tested. Intersecting
masks keeps every possible later first hit and every earlier exponent
still in need of exclusion. The proof verifies the bit operations,
bounds, branch rule and all finite checks in the kernel. No correctness
assumption on a Python implementation or a native evaluator is used.

## Realization series

The Sum configuration checks equation (9) coefficient by coefficient, for
both size and number of cycles. Y(A) is multiplication by the sum of y x^d
over positive lengths d in A. The j-th summand is uniquely characterized
by multiplying by (1 - Y(D))^(j+1). The exceptional alphabet may be
infinite. The result applies uniformly to every h in the realizing family.
This is a formal power series identity, independent of the asymptotic step.

## Admissible exceptional alphabets

The Series check in Analytic proves convergence and positivity of the
exceptional-letter series for every admissible alphabet, including the
infinite complement case. At the positive real root the sum in (9)
has pole order h for every positive h. This extends the finite-alphabet
pole computation. Coefficient asymptotics require a further argument.

## Primorial intervals and local comparison

Primes proves the exact translation between one-class covers and
primorial gaps, the connection to Jacobsthal's function, the elementary
lower bound, and the finite transfer with its size condition. Each
residue class is written as p dividing r(p) + j.

Benefit checks the local comparison given the explicit benefit bounds
and estimates in its hypotheses. These are conditional inequalities.
The external asymptotic estimates in Corollary 4.7 remain open here.

## Interval estimates

IntervalSieve.uniform proves both bounds in the truncated sieve of
Section 5 for arbitrary finite lists of pairwise coprime moduli and a
coprime progression. The proof uses a bound for the difference of
adjacent truncations weighted by a power of two. It proves the constants
7/8 and 9/8 without an estimate for factorials. The global construction
of the list and the asymptotic conclusion require additional steps.

## Remaining large classes

LargeClasses.survivor proves the existence of a surviving index below
the stated power of m+1. It allows at most m further forbidden residue
classes of moduli greater than 16m². Each class is charged only after
the noncoprime sieve primes have been removed. This is the finite sieve
step of Theorem 5.1, conditional on its list and parameter hypotheses.

## Prime selection and parameter bounds

PrimeBudget.select proves the finite selection and growth budget for
large tests with m at least 256. It bounds the number of added primes,
prescribes the prime-power levels, and proves the explicit exponential
bound for the search length. It handles any residual integer having
exactly the prime support outside U. The construction of compatible
residues and the passage from the original permutation to these
arithmetic inputs remain separate obligations.

## Logarithmic growth of the two optimal windows

The Scale configuration checks the original permutation predicates and
both least windows. For m at least 2^56 the two logarithms lie between
sqrt(m log m)/64 and 701 sqrt(m log m). The realization of the lower
estimate uses a primorial and an explicit bound for Chebyshev's theta.
The constants suffice for the asymptotic assertion and are not optimized.

The Reduction configuration covers the simultaneous congruences,
aggregation by prime and the transfer to the original forbidden lists.
The PowerTests module under Analytic copies the original standard
library proof bundle byte for byte. The two proofs use the same
pinned Lean compiler.

## Binomial proof

The Middle check covers the proof using the maximal prime powers up
to n. It gives their cost, the least common multiple characterization,
divisibility of the binomial coefficients, and the middle coefficient
lower bound. It includes the dyadic product estimate and applies the
construction at n = floor(K/16) for m at least 2^56.

## Signed shifts

SignedWindow.first covers arbitrary finite sets of integer shifts in
the open interval (-k,k), including empty sets and sets of size k.
The proof translates negative residues and pads each nonempty list
by duplicate tests. This gives a total cost at most 2m and proves
the claimed order of growth with explicit constant 1400.

## Leading coefficients and coefficient transfer

Leading checks the pole order of a finite sum of strict path weights.
The hypotheses allow an empty loop alphabet and a finite or infinite
edge alphabet. The maximum counts critical loops and critical tails.
Transfer proves coefficient asymptotics for any formal series satisfying
a polynomial identity with a power of 1-X and a denominator nonzero
on the closed unit disk. It also gives the exact eventual polynomial
when the extra denominator is one. These are general lemmas for
Appendices B and C.

## Factors of the path expansion

The Factors configuration verifies the rescaled loop and edge series,
their products and sums, and the three coefficient regimes. It proves
the positive leading asymptotic for the generating series in equation
(9) at y = 1, including finite exceptions and exceptions with a tail.
The inputs at this stage are formal power series.

## Growth and the spectrum of rates

The Spectrum check starts with the original enumeration of permutations
by size and cycles. It sums over the cycle count and eliminates the
self-loops by a formal power series identity. The recursion uses the
rank of the reachable accepting state. Best specifies a maximum over
all strict paths and requires that it be attained.

Growth.exponential and Growth.remaining prove the three cases in
Corollary B.2. SpectrumLimit.spectrum characterizes the limits of the
nth roots above one. SpectrumLimit.arbitrary gives each specified
power of n for the original counts. The family in the construction
satisfies the exponent bound and is effective. The normalization in
Attain.Growth is r^n a_n / n^h, so h there corresponds to h+1 layers
in equation (9).

## Conditional transfer for Corollary 4.7

The Gain configuration proves the changes of scale and the transfer
from four groups of explicit hypotheses. These are the prime number
theorem for theta and the prime count, the asymptotic for Landau's
function, the uniform benefit inequalities, and the full residue-class
covering bound. The hypotheses remain open in this proof package.
PrimeInputs.full gives both lower bounds conditional on these inputs.

## Prime number theorem inputs

Pnt discharges the two prime number theorem limits using the pinned
Mathlib version. Assembled.corollary_reduction retains three hypotheses
about Landau's function, the local bound and full residue coverage.

## Full interval coverage

Coverage proves a uniform lower bound with no exceptional integers,
converts it to the exact residue convention of PrimeInputs.Covered and
reduces Corollary 4.7 to two remaining estimates for Landau's function.

The files FullCoverBase, FullCoverH1 to FullCoverH4 and their
statement extracts in FgkmtStatement and CoverageStatement are adapted from the
[Left to Solve contributors](https://github.com/lefttosolve2/open-math-agents/tree/b8874927eda292dcb6dfefe1f74c44821ac5c4b3). See the source headers
for file links and credits. They are provided under the
[Apache License 2.0](Analytic/LICENSE.oma) with the
[upstream notices](Analytic/NOTICE.oma). The repository's MIT
license continues to cover the original code for the paper.

## Landau asymptotic

Order proves the prime-power cost characterization of the original
cycle-order maximum, the asymptotic mass of the primes up to a cutoff,
and the upper and lower bounds giving log g(m) ~ sqrt(m log m).
The local estimate is a separate question.

## Primes on both sides of a threshold

Short proves that for all sufficiently large real x one can choose
at least 200 log x primes in each of two intervals just below and
above x. The proof uses the bound for the Chebyshev psi error with
logarithm exponent 45. StrongTheta adapts the
[Left to Solve proof for Erdos67](https://github.com/lefttosolve2/open-math-agents/tree/b8874927eda292dcb6dfefe1f74c44821ac5c4b3)
identified in its header, under the [Apache License 2.0](Analytic/LICENSE.oma)
and [upstream notices](Analytic/NOTICE.oma).

## Local comparison and the unconditional gain

LocalBound derives the local comparison from an explicit supply of primes.
At the critical slope we exchange two second powers for one new prime.
The iteration bounds the benefit plus slack by 33 times the slope.
Final also proves the logarithmic limit 3/4 and the finite gain.

Final supplies the primes and the covered intervals by proved theorems.
JacobsthalGain.nearby gives the comparison with factor exp(41).
JacobsthalGain.corollary uses the original definitions of H, g and Y
and has no hypotheses. Earlier scope notes describe the individual
intermediate checks, including the conditional reductions.

## Roots of unity in the grouped window

Unity supplements the integer proof of Lemma 3.2 with the proof in the
paper. The product detects successful indices. Its bases are collected
in a finite set with cardinality at most the product of the individual
budgets. The Vandermonde argument proves that vanishing on the initial
window forces every collected coefficient to vanish.

## Size of the explicit factor

Afterword proves the observation at the end of Section 6. The factor
in the second lower bound of Corollary 4.7 tends to infinity, while
its logarithm divided by sqrt(m log m) tends to zero. The questions
about the leading constants remain open.

## Single cycles and ultimately periodic sets

Batches checks the order of a single block and constructs a finite list
of exponents for any finite union of progressions with finitely many
exceptions. For ultimately periodic sets it derives such a decomposition
from a period and a starting threshold. The list works uniformly for
all roots and targets of the prescribed target length.

## Theorem A.1 as a real inequality

FourthRoot specializes the integer threshold of PowerTests.quartic.
With c = 1/256 it gives the real fourth-root lower bound on H and
the simultaneous upper bound by the maximal partition product.
The ratio tends to infinity without any input from Corollary 4.7.

## Theorem 4.4 of preprint v1

The original Windows check exports an existential phase for the ordinary
progression. The Phase supplement makes the choice explicit.
Transfer.representative proves existence and uniqueness in [1,P].
Transfer.prescribed takes the representative of Rb modulo P and proves
the first occurrence at Qz + Ly, its bound by H(n+2r), and strict gain
over Ly. A zero residue is represented by P.
