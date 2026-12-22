# Abbe, Bandeira, Hall 2016, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-abbe2016/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-abbe2016/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Emmanuel Abbe, Afonso S. Bandeira and Georgina Hall (2016), "Exact
Recovery in the Stochastic Block Model", IEEE Transactions on Information Theory 62(1), 471–487,
<https://doi.org/10.1109/TIT.2015.2490670> (arXiv:1405.3267). It belongs to the hub
[lean4-netsci-statistics](https://github.com/formal-network-science/lean4-netsci-statistics) (The
statistics of networks), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A random graph has `n` vertices in two hidden communities of size `n/2`. Two vertices are joined with
probability `α log n / n` inside a community and `β log n / n` across, `α > β ≥ 0`. The paper shows
that the communities can be recovered exactly, with high probability, when
`(α + β)/2 - √(αβ) > 1`, and that no method can do it when the left side is below `1`. It gives two
efficient methods: a semidefinite program, for `(α - β)² > 8(α + β) + (8/3)(α - β)`, and a partial
recovery followed by local improvements, which reaches the threshold.

Every mathematical claim of the paper is formalized and proved, with no assumption: the theorems, the
lemmas, the equations that the proofs use, the claims of the running text, and the claims on running
times, for multitape Turing machines. The results from prior work that the proofs use are proved
too. The claims that are false as printed are proved in corrected form. The numerical experiments
and the comparisons with other work are not formalized ([`REPORT.md`](docs/Abbe2016/REPORT.md),
Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Sections I, III: the model, Theorem 1, Theorem 2, the claims on the threshold | proved; `β > 2` for the bipartite case `α = 0` (E1); failure with probability tending to `1` below the threshold and recovery at it, which the paper states without proof, proved (E2); the constant `31/3` refuted and replaced by `32/3` (E3); NP-hardness of maximum likelihood proved |
| Section V: the lower bound, Lemmas 1–4 | proved; `n ≥ 4` in Lemma 1 |
| Section VI: the upper bound, Lemma 5, Eqs. (11)–(15) | proved |
| Section VII-A: the semidefinite program, Theorem 3, Lemma 6 | proved; the matrix of Lemma 6 corrected (E9); the running time through an approximate solution (E5) |
| Section VII-B: the two-stage algorithm, Theorem 4 | proved, for every partial recovery with the guarantee that the paper takes from the literature, and with no assumption for a spectral partition that has it (E10) |
| Appendix A: the tail estimates, Lemmas 7–9, Eq. (27) | proved; the exponent of Lemma 9 (E17) and a bound on `log k!` (E14) corrected |
| Appendix B: Lemma 10 | proved, for `n` large |
| Appendix C: Theorem 5 (matrix Bernstein), Lemmas 11–13 | proved; Lemma 11 as printed by another argument (E18) |
| Appendix D: Lemma 14 | proved |
| Sections II, IV, VIII, Fig. 4: related work, open problems, experiments | not formalized, except the curves of Fig. 4 and the remark of its caption on condition (21) |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Abbe2016/Challenge.lean`](palomar/Abbe2016/Challenge.lean). Here
`f(α, β) = (α + β)/2 - √(αβ)`.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](Abbe2016/MainResults.lean#L35) ★ | if `f(α, β) < 1`, maximum likelihood fails with probability bounded away from zero |
| Section III | [`theorem1_estimator`](Abbe2016/MainResults.lean#L58) ★ | if `f(α, β) < 1`, so does every estimator |
| Theorem 2 | [`theorem2`](Abbe2016/MainResults.lean#L72) ★ | if `f(α, β) > 1`, maximum likelihood recovers the communities with high probability |
| Section III | [`theorem1_whp`](Abbe2016/MainResults.lean#L47) | if `f(α, β) < 1`, the probability that maximum likelihood fails tends to `1` |
| Section III | [`recovery_at_threshold`](Abbe2016/Discussion.lean#L1043) | for `α > β > 0`, it also does when `f(α, β) = 1` |
| Theorem 3 | [`theorem3`](Abbe2016/MainResults.lean#L83) ★ | if `(α - β)² > 8(α + β) + (8/3)(α - β)`, the semidefinite program (17) has the unique solution `g gᵀ` with high probability |
| Theorem 3, last sentence | [`theorem3_polyTime`](Abbe2016/PolynomialTime/Theorem3.lean#L122) ★ | one estimator, computed in polynomial time, recovers the communities under the same condition |
| Theorem 4 | [`theorem4`](Abbe2016/MainResults.lean#L99) ★ | if `f(α, β) > 1`, the two-stage algorithm recovers the communities with high probability, for every partial recovery with the guarantee of Section VII-B |
| Section VII-B | [`partialRecovery_exists`](Abbe2016/FullRecovery/PartialRecovery.lean#L547) ★, [`theorem4_polyTime`](Abbe2016/PolynomialTime/TwoStage.lean#L196) ★ | a partial recovery with this guarantee exists, computed in polynomial time, and then so is the two-stage algorithm |
| Lemma 6 | [`lemma6`](Abbe2016/SDP/Lemma6.lean#L332) | if `2 L_SBM + 11ᵀ ⪰ 0` with a positive second eigenvalue, `g gᵀ` is the unique solution of (17) |
| Theorem 5 | [`External.Tropp2012.matrixBernstein`](Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) | Tropp's matrix Bernstein inequality |
| Eq. (13) | [`eq13`](Abbe2016/Tail/Lemma8.lean#L427) | a given exchange of `k` vertices of each community does not increase the cut with probability at most `exp(-4k(n/2 - k) f(α, β) log n / n)`, for every `n` |
| Lemma 7, Eq. (27) | [`lemma7_lower`](Abbe2016/Tail/Lemma7.lean#L342), [`lemma7_upper`](Abbe2016/Tail/Lemma7.lean#L548), [`eq27`](Abbe2016/Tail/Lemma8.lean#L442) | the exponent of the largest term, and of the tail of a difference of binomial variables |
| Lemma 11 | [`lemma11`](Abbe2016/SDP/Lemma11.lean#L678), [`lemma11_margin`](Abbe2016/SDP/Lemma11.lean#L575) | condition (21) from the bounds on the projections of `Γ` |
| Section III | [`maximumLikelihood_npHard`](Abbe2016/PolynomialTime/MaximumLikelihood.lean#L115) | every problem in NP reduces in polynomial time to finding a labelling of largest likelihood |
| Beyond the paper | [`sdpEstimator_recovery_of_threshold`](Abbe2016/PolynomialTime/Theorem3.lean#L133) | the semidefinite program succeeds down to the threshold `f(α, β) > 1` (Hajek, Wu and Xu 2016; Bandeira 2018) |
| Compared theorems | [`sbmProb_true`](Abbe2016/MainResults.lean#L124) ★, [`edgeProb_eventually_eq`](Abbe2016/Model/Basic.lean#L539) ★, [`mlFails_iff_cut`](Abbe2016/MainResults.lean#L138) ★, [`threshold_iff`](palomar/Abbe2016/Challenge.lean#L346) ★ | the model is a probability distribution; the edge probabilities; maximum likelihood is the minimum bisection; `f(α, β) > 1` in the form `(α - β)² > 4(α + β) - 4`, `α + β > 2` |

The claims in running text are named by the labels of
[`paper_routes.tsv`](docs/Abbe2016/paper_routes.tsv), and every result with its dependencies is in
[`REPORT.md`](docs/Abbe2016/REPORT.md), Section 8.

## What the audit found

Theorems 1, 2 and 3 are true as stated. Theorem 4 is true for a partial recovery that returns a
balanced partition, which the paper does not ask for (E11).

| | Finding |
| --- | --- |
| E10 | Theorem 4 relies on a partial recovery that is correct on `(1 - δ(C)) n` vertices with `δ(C) → 0`. The main theorem of Massoulié (2014), which it cites, gives only a partition correlated with the communities; the guarantee follows from its details, for independent labels and without balance. It is proved here, with balance, for a spectral partition |
| E18 | The proof of Lemma 11 leaves out the cross terms of a quadratic form. The lemma is true, by another argument, and Theorem 3 follows from a form of it with a margin |
| E9 | The matrix of Lemma 6 is `2 L_SBM + 11ᵀ`; with the printed `2 L_SBM + I + 11ᵀ` the lemma is false |
| E3 | The condition of Theorem 3 is not implied by `(α - β)² > (31/3)(α + β)`; the best constant is `32/3` |
| E1 | For `α = 0`, connectivity needs `β > 2`, not `β > 0` |
| E17 | The exponent of Lemma 9, as printed, is about twice the true one for `δ` small; the proof gives the right one |
| E8, E4 | Eq. (13) does not follow from Lemma 8, whose exponent has an `o(1)`. Chernoff's bound, which the paper says does not give the right answer, proves it |
| E2 | Section III says without proof that maximum likelihood fails with probability tending to `1` below the threshold, and that recovery is possible at the threshold. Both are true |
| E11, E12 | The proof of Theorem 4 does not discuss the rule on the numbers of flips, nor the case `β = 0` |
| E5 | "Any SDP can be solved in polynomial time" is not known; an approximate solution of this one is enough |

The full list is in [`REPORT.md`](docs/Abbe2016/REPORT.md), Sections 3-5. The proofs follow the
paper's, except at the steps that are wrong or missing
([`REPORT.md`](docs/Abbe2016/REPORT.md), Section 7).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of
  the modules it uses from the packages on matrix concentration and complexity, depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that
  the paper's proof cites; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Abbe2016/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against
  the TeX source and the cited sources by AI reviews independent of their writing. No person has
  reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | measure theory, matrices and their spectra, binomial coefficients, graphs |
| [CSLib](https://github.com/leanprover/cslib) (`Cslib`) | multitape Turing machines and encodings, in the statements on polynomial time, those of the Challenge included |
| [cslib-frontier](https://github.com/cslib-community/cslib-frontier) (`CslibFrontier`), through lean4-complexity | functions computed in polynomial time on these machines, and encodings of lists, pairs and integers |
| [lean4-matrix-concentration](https://github.com/vltanh/lean4-matrix-concentration) (`MatrixConcentration`) | Lieb's concavity theorem, Tropp's matrix Bernstein inequality, and the spectral norm of sparse random graphs (Feige and Ofek) |
| [lean4-complexity](https://github.com/vltanh/lean4-complexity) (`Complexity`) | the NP-completeness of minimum bisection, and the semidefinite program (17) solved to a given precision in polynomial time |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-statistics](https://github.com/formal-network-science/lean4-netsci-statistics) (`NetSciStatistics`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Abbe2016/`](palomar/Abbe2016):
[`Challenge.lean`](palomar/Abbe2016/Challenge.lean) states the theorems of record in the vocabulary
of Mathlib and CSLib, [`Solution.lean`](palomar/Abbe2016/Solution.lean) proves them from the
library, and [`comparator.json`](palomar/Abbe2016/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Abbe2016/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Abbe2016/`](Abbe2016) | the paper's library: `Defs` (the definitions of the Challenge), `Model/`, `Thresholds`, `Tail/` (Appendix A), `LowerBound/` (Section V), `UpperBound/` (Section VI), `SDP/` (Section VII-A and Appendix C), `FullRecovery/` (Section VII-B), `PolynomialTime/`, `Discussion` (Section III), `MainResults` |
| [`Abbe2016/Basic/`](Abbe2016/Basic) | general mathematics, in Mathlib's namespaces |
| [`Abbe2016/External/`](Abbe2016/External) | the cited results: Erdős and Rényi, Tropp, Chernoff's bound, Feige and Ofek |
| [`palomar/Abbe2016/`](palomar/Abbe2016) | the Palomar submission |
| [`docs/Abbe2016/`](docs/Abbe2016) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- **The paper**: Abbe, Bandeira and Hall (2016), <https://doi.org/10.1109/TIT.2015.2490670>.
- **Earlier work.** Sufficient conditions with other or unspecified constants, from Boppana (1987) and
  McSherry (2001) on. The paper finds the exact constant.
- **At the same time.** Mossel, Neeman and Sly, <https://doi.org/10.1214/16-EJP4185>, characterize
  exact recovery for all sequences of edge probabilities, the threshold included, with another
  algorithm.
- **Since.** The semidefinite program reaches the threshold (Hajek, Wu and Xu 2016,
  <https://doi.org/10.1109/TIT.2016.2546280>; Bandeira 2018,
  <https://doi.org/10.1007/s10208-016-9341-9>), which is proved here too, and so does the second
  eigenvector of the adjacency matrix (Abbe, Fan, Wang and Zhong 2020,
  <https://doi.org/10.1214/19-AOS1854>). Abbe and Sandon (2015) give the threshold for any fixed
  number of communities, <https://doi.org/10.1109/FOCS.2015.47>.
- **Other formalizations.** Theorem 2 has an earlier Lean proof, for sequences of parameters, by a
  union bound with the Hellinger affinity in place of Lemma 8: the formalization of Kleijn and van Waaij (2023) in Google DeepMind's
  [Formal Papers](https://github.com/google-deepmind/formal-papers-2018/tree/main/arxiv/1810.09533).
  [cslib-frontier](https://github.com/cslib-community/cslib-frontier) has exact recovery for fixed
  edge probabilities, in polynomial time. No formalization of the other results of the paper was found
  (search of 21 December 2026).

The report's Sections 10 and 11 have the full account and the open directions.

- Written by Claude Code (Claude Opus 5.5 and Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Abbe2016/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
