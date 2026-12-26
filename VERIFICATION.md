# Verification of the preprint

[Preprint v1](https://doi.org/10.5281/zenodo.25646111) · [Theorem index](verification-index.json)

The frozen preprint describes the verification available when it was posted.
The proof development continued after publication. The table below links the
33 groups of results to the corresponding full Palomar mechanical preflights.
The links identify exact commits. The scope includes the three appendices
and all 45 entries of Table 1. The leading-constant questions remain open.

The correspondence between the prose and Lean was checked with AI assistance.
Independent human review remains pending.
The mechanical checks concern the formal statements and proofs. They use the
standard Lean kernel, con-ron and NanoDa with Lean 4.37.1. The results are
preflight checks. They do not constitute registry entries or peer review.

## Finding a proof

The lines refer to main.tex in the v1 source archive. Each row in the
JSON index lists its declarations. A declaration may occur in several checks.
For a specific check, use the configuration at its linked commit.
The challenge files specify propositions and may contain proof placeholders.
The solutions contain the proofs.

|Preprint location|Source lines|Checks|
|---|---|---|
|§1, opening example|57–62|[Enumeration](#enumeration)|
|Lemma 2.1|65–67, 133–157, 864–867|[Batches](#batches), [Enumeration](#enumeration), [Windows](#windows)|
|(1)–(3), block selection|145–147, 159–173|[Windows](#windows)|
|Theorem 2.2, positive direction|175–186, 215–224|[Windows](#windows)|
|Theorem 2.2, negative direction|175–186, 226–248|[Windows](#windows)|
|Lemma 2.3|188–213|[Windows](#windows)|
|Theorem 3.1|250–260, 269–272, 299–309|[Batches](#batches), [Windows](#windows)|
|§3, membership queries|262–267|[Enumeration](#enumeration)|
|Lemma 3.2|274–297|[Unity](#unity), [Windows](#windows)|
|§4, truncation|312–320|[Enumeration](#enumeration), [Windows](#windows)|
|Theorem 4.1, sharpness|322–369|[Enumeration](#enumeration), [Windows](#windows)|
|Theorem 4.1|322–369|[Enumeration](#enumeration), [Windows](#windows)|
|Theorem 4.2|371–410|[Enumeration](#enumeration), [Formula](#formula), [Primes](#primes), [Sum](#sum), [Windows](#windows)|
|Lemma 4.3|412–440|[Windows](#windows)|
|Theorem 4.4 and the following inequality|442–477|[Windows](#windows), [Phase](#phase)|
|Example 4.5|478–487|[Windows](#windows)|
|Corollary 4.6|488–497|[Windows](#windows)|
|Corollary 4.7|499–556, 769–772|[Afterword](#afterword), [Benefit](#benefit), [Coverage](#coverage), [Fgkmt](#fgkmt), [Final](#final), [Gain](#gain), [LocalBound](#localbound), [Order](#order), [Pnt](#pnt), [Primes](#primes), [Short](#short), [Windows](#windows)|
|Theorem 5.1|558–692|[Enumeration](#enumeration), [IntervalSieve](#intervalsieve), [LargeClasses](#largeclasses), [Middle](#middle), [PrimeBudget](#primebudget), [Reduction](#reduction), [Scale](#scale), [Signed](#signed), [Windows](#windows)|
|Theorem 5.1, centered reduction and local congruences|570–598, 615–656|[Windows](#windows)|
|§6, Table 1, scan and numerical checks|694–755|[Enumeration](#enumeration), [Rows](#rows), [Scan](#scan), [Table](#table), [Windows](#windows)|
|Theorem A.1|776–789, 851–862|[FourthRoot](#fourthroot), [Windows](#windows)|
|Lemma A.2|791–815|[Windows](#windows)|
|Lemma A.3|817–849|[Windows](#windows)|
|Theorem B.1, (4)|864–912|[Enumeration](#enumeration)|
|Theorem B.1, automaton|868–901|[Enumeration](#enumeration)|
|Appendix B, (5)|913–944|[Enumeration](#enumeration)|
|Corollary B.2|945–969|[Enumeration](#enumeration), [Factors](#factors), [Leading](#leading), [Rates](#rates), [Spectrum](#spectrum), [Transfer](#transfer)|
|Lemma C.1|971–994|[Enumeration](#enumeration)|
|Theorem C.2, (6)–(8)|995–1060|[Enumeration](#enumeration)|
|Appendix C, divisor obstruction|1062–1070|[Enumeration](#enumeration)|
|Corollary C.3, (9)|1072–1092|[Enumeration](#enumeration), [Factors](#factors), [Rates](#rates), [Series](#series), [Spectrum](#spectrum), [Sum](#sum), [Transfer](#transfer)|
|Example C.4|1094–1109|[Enumeration](#enumeration), [Formula](#formula), [Pole](#pole)|

The observation in Section 6 on the size of the explicit factor is grouped
with Corollary 4.7. The single cycle in the introduction is grouped with
Lemma 2.1. Theorem 3.1 includes the reduction for ultimately periodic sets.

## Full mechanical checks

Each run below returned pass. The 36 configurations name 759 distinct targets,
including the existence lemma used to define the order maximum. The index gives
the SHA-256 digest of each mechanical report and the exact source revision.
Six passing reports flagged the preferred challenge size of 32 KiB or 300
lines. These review-size warnings are recorded in the index.

|Group|Checked configuration|Targets|Run|
|---|---|---:|---|
|<a id="windows"></a>Windows|[b7bf5956](https://github.com/XenoAmess/permutation-powers-palomar/blob/b7bf5956d798641e07c0a69898af456dd721f67c/checks/Windows.json)|127|[51890916234](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51890916234)|
|<a id="enumeration"></a>Enumeration|[b7bf5956](https://github.com/XenoAmess/permutation-powers-palomar/blob/b7bf5956d798641e07c0a69898af456dd721f67c/checks/Enumeration.json)|182|[51890922192](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51890922192)|
|<a id="formula"></a>Formula|[9affce15](https://github.com/XenoAmess/permutation-powers-palomar/blob/9affce1562746ae422f3264e330c152f474997d5/checks/Formula.json)|6|[51892445793](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51892445793)|
|<a id="pole"></a>Pole|[9affce15](https://github.com/XenoAmess/permutation-powers-palomar/blob/9affce1562746ae422f3264e330c152f474997d5/Analytic/comparator.json)|4|[51892450122](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51892450122)|
|<a id="scan"></a>Scan|[75ee9bee](https://github.com/XenoAmess/permutation-powers-palomar/blob/75ee9beefc1862f56b997dbe54701300f74ca4cd/checks/Scan.json)|11|[51893171007](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51893171007)|
|<a id="rates"></a>Rates|[6ac2770e](https://github.com/XenoAmess/permutation-powers-palomar/blob/6ac2770e0a968d3704609a95810cef699b7af377/Analytic/rates.json)|6|[51893689296](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51893689296)|
|<a id="rows"></a>Rows|[c3289661](https://github.com/XenoAmess/permutation-powers-palomar/blob/c3289661fed9d6257af5acd24e76c69b98a6dd3e/checks/Rows.json)|43|[51898619194](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51898619194)|
|<a id="table"></a>Table|[b3004922](https://github.com/XenoAmess/permutation-powers-palomar/blob/b3004922804235f4eefc7153ec3cc645cce16b25/checks/Table.json)|28|[51900140791](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51900140791)|
|<a id="sum"></a>Sum|[86cee7b8](https://github.com/XenoAmess/permutation-powers-palomar/blob/86cee7b854b132ca0fbee83dff40b05173d43c0e/checks/Sum.json)|10|[51901553841](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51901553841)|
|<a id="series"></a>Series|[256ac969](https://github.com/XenoAmess/permutation-powers-palomar/blob/256ac969ad17b211992614fdb6f33a6cb9e47ef5/Analytic/series.json)|3|[51900445467](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51900445467)|
|<a id="primes"></a>Primes|[88360af2](https://github.com/XenoAmess/permutation-powers-palomar/blob/88360af2ba5a34167a9eb9c2f53ee3601d29bd53/checks/Primes.json)|12|[51902375444](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51902375444)|
|<a id="benefit"></a>Benefit|[88360af2](https://github.com/XenoAmess/permutation-powers-palomar/blob/88360af2ba5a34167a9eb9c2f53ee3601d29bd53/Analytic/benefit.json)|5|[51902380011](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51902380011)|
|<a id="intervalsieve"></a>IntervalSieve|[4bd73a61](https://github.com/XenoAmess/permutation-powers-palomar/blob/4bd73a61d701ec72fe460e63159ae5e91c103929/Analytic/interval.json)|17|[51903015952](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51903015952)|
|<a id="largeclasses"></a>LargeClasses|[2280d1ae](https://github.com/XenoAmess/permutation-powers-palomar/blob/2280d1aed82892312e9018e1d2b27575d9e3d04e/Analytic/large.json)|8|[51904047394](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51904047394)|
|<a id="primebudget"></a>PrimeBudget|[f10330b2](https://github.com/XenoAmess/permutation-powers-palomar/blob/f10330b287068c6e47d54397cc42d332e26e3cea/Analytic/budget.json)|10|[51904156162](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51904156162)|
|<a id="scale"></a>Scale|[1e1acb6b](https://github.com/XenoAmess/permutation-powers-palomar/blob/1e1acb6b0b751dacceb7610fcfdd6174fcccc9c6/Analytic/scale.json)|9|[51906106517](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51906106517)|
|<a id="reduction"></a>Reduction|[1e1acb6b](https://github.com/XenoAmess/permutation-powers-palomar/blob/1e1acb6b0b751dacceb7610fcfdd6174fcccc9c6/Analytic/reduction.json)|29|[51906110493](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51906110493)|
|<a id="middle"></a>Middle|[0f4e5827](https://github.com/XenoAmess/permutation-powers-palomar/blob/0f4e58273e90055dc9332329774b3ae98c93e309/Analytic/middle.json)|8|[51906373571](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51906373571)|
|<a id="signed"></a>Signed|[6b277808](https://github.com/XenoAmess/permutation-powers-palomar/blob/6b277808fc681366f0cabab5df2697a5cffc6794/Analytic/signed.json)|4|[51906860736](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51906860736)|
|<a id="leading"></a>Leading|[8dc282ff](https://github.com/XenoAmess/permutation-powers-palomar/blob/8dc282ff139d8cc2536ab0d9322c2208c1541585/Analytic/leading.json)|10|[51908305290](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51908305290)|
|<a id="transfer"></a>Transfer|[8dc282ff](https://github.com/XenoAmess/permutation-powers-palomar/blob/8dc282ff139d8cc2536ab0d9322c2208c1541585/Analytic/transfer.json)|9|[51908309323](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51908309323)|
|<a id="factors"></a>Factors|[3a6fd832](https://github.com/XenoAmess/permutation-powers-palomar/blob/3a6fd832f3d9ce6117d0d18d3ddbc4c7fa27d6a5/Analytic/factors.json)|29|[51908981240](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51908981240)|
|<a id="spectrum"></a>Spectrum|[abd88884](https://github.com/XenoAmess/permutation-powers-palomar/blob/abd88884884df00120e5dffc08c42ed6766fc594/Analytic/spectrum.json)|51|[51911102408](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51911102408)|
|<a id="gain"></a>Gain|[8d40a9ca](https://github.com/XenoAmess/permutation-powers-palomar/blob/8d40a9ca0c4991353c70c043715eec133fdab0cb/Analytic/gain.json)|34|[51912314662](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51912314662)|
|<a id="pnt"></a>Pnt|[6f4badea](https://github.com/XenoAmess/permutation-powers-palomar/blob/6f4badea3a17e4c6595aad2d6ab8a27649ba813c/Analytic/pnt.json)|7|[51913363346](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51913363346)|
|<a id="coverage"></a>Coverage|[33cb711b](https://github.com/XenoAmess/permutation-powers-palomar/blob/33cb711b9e7c9d6515d9ae8b4af2a7de9b8f7d65/Analytic/coverage.json)|6|[51916222986](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51916222986)|
|<a id="fgkmt"></a>Fgkmt|[33cb711b](https://github.com/XenoAmess/permutation-powers-palomar/blob/33cb711b9e7c9d6515d9ae8b4af2a7de9b8f7d65/Analytic/fgkmt.json)|5|[51916227819](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51916227819)|
|<a id="order"></a>Order|[fe52bf4d](https://github.com/XenoAmess/permutation-powers-palomar/blob/fe52bf4de4ade3c95d3585ad26798e6235b6330a/Analytic/order.json)|35|[51916716501](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51916716501)|
|<a id="short"></a>Short|[d4efa7a6](https://github.com/XenoAmess/permutation-powers-palomar/blob/d4efa7a656c651054c0901d344b34f57a5c15124/Analytic/short.json)|7|[51921259725](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51921259725)|
|<a id="localbound"></a>LocalBound|[eee63242](https://github.com/XenoAmess/permutation-powers-palomar/blob/eee63242fd3ed746234c4238487241d7dd471ec7/Analytic/localbound.json)|40|[51921306077](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51921306077)|
|<a id="final"></a>Final|[eee63242](https://github.com/XenoAmess/permutation-powers-palomar/blob/eee63242fd3ed746234c4238487241d7dd471ec7/Analytic/final.json)|13|[51921311156](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51921311156)|
|<a id="unity"></a>Unity|[9de08f5c](https://github.com/XenoAmess/permutation-powers-palomar/blob/9de08f5c5738a2dfa536861d432d7d985badaa9e/Analytic/unity.json)|12|[51921862351](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51921862351)|
|<a id="afterword"></a>Afterword|[db97c56a](https://github.com/XenoAmess/permutation-powers-palomar/blob/db97c56a9d430e8e0f3e4f5334f0476fc67907c7/Analytic/afterword.json)|3|[51922290329](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51922290329)|
|<a id="batches"></a>Batches|[8bc22cb9](https://github.com/XenoAmess/permutation-powers-palomar/blob/8bc22cb9c1f984e91970433cd54c48a9cc119c2c/Analytic/batches.json)|5|[51922539134](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51922539134)|
|<a id="fourthroot"></a>FourthRoot|[e3d2e11a](https://github.com/XenoAmess/permutation-powers-palomar/blob/e3d2e11a7bb84d0001f996a8c5145616e4e58f74/Analytic/fourthroot.json)|6|[51922915711](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51922915711)|
|<a id="phase"></a>Phase|[8092128f](https://github.com/XenoAmess/permutation-powers-palomar/blob/8092128f0d020587b460a4b63d19299f25caf5e2/checks/Phase.json)|3|[51927083282](https://github.com/XenoAmess/permutation-powers-palomar/actions/runs/51927083282)|

The Phase check supplements the original Windows check of Theorem 4.4.
The earlier statement exported an existential choice of phase. The new
statements prove uniqueness in [1,P] and the first hit at the prescribed
representative of Rb modulo P, with the resulting lower bound for H.

The local grouping covers mathematical results. Timings, statements about
software use, historical attributions and open questions are outside it.
For license information on third-party proofs see the source headers,
[notice](Analytic/NOTICE.oma) and [Apache license](Analytic/LICENSE.oma).
