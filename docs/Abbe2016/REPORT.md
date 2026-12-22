# Audit of the paper and the formalization

Paper: Emmanuel Abbe, Afonso S. Bandeira, Georgina Hall, *Exact Recovery in the Stochastic Block
Model*, IEEE Transactions on Information Theory 62(1), 471–487 (2016),
[doi:10.1109/TIT.2015.2490670](https://doi.org/10.1109/TIT.2015.2490670),
[arXiv:1405.3267](https://arxiv.org/abs/1405.3267). The audit was made against the published article
and the arXiv LaTeX source of version 4, the last one. Section, result and equation numbers are those
of the published article; line numbers are those of the LaTeX source. Where the two texts differ, the
published one is meant, unless the report says otherwise.

The paper studies a random graph on `n` vertices with two hidden communities of size `n/2`, with
edges of probability `p = α log n / n` inside a community and `q = β log n / n` across. It finds when
the communities can be recovered exactly. Throughout, `f(α, β) = (α + β)/2 - √(αβ)`.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: its theorems, its lemmas, the
  displayed equations that its proofs use, and the claims of its running text. The claims that are
  false as printed are proved in corrected form, with a theorem that refutes the printed form of
  Lemma 6 and of the comparison with the constant `31/3`.
- The results from prior work that the proofs use are proved (Section 2), some of them in packages
  of their own:
  [lean4-matrix-concentration](https://github.com/vltanh/lean4-matrix-concentration) and
  [lean4-complexity](https://github.com/vltanh/lean4-complexity).
- The claims on running times are proved in a model of computation: multitape Turing machines, from
  CSLib.
- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library
  depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts [`Solution.lean`](../../palomar/Abbe2016/Solution.lean) against
  [`Challenge.lean`](../../palomar/Abbe2016/Challenge.lean).
- The proofs follow the paper's, except at the steps listed in Section 7. Lemma 11 is the
  only lemma whose argument is replaced as a whole.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Statements false as printed | Lemma 6's matrix, a misprint (E9); the comparison `(α - β)² > (31/3)(α + β)`, where the constant is `32/3` (E3); connectivity for `α = 0` and every `β > 0`, where `β > 2` is needed (E1); the exponent of Lemma 9 (E17); a bound on `log k!`, false for `k ≤ 5` (E14) |
| Gaps that the formalization fills by another argument | Lemma 11 leaves out the cross terms of a quadratic form (E18); Theorem 4 takes from Massoulié (2014) a partial recovery that his main theorem does not state, for another law of the labels and without balance (E10); Eq. (13) does not follow from Lemma 8 (E8); two claims of Section III, on failure with probability tending to `1` and on recovery at the threshold, have no proof (E2) |
| Gaps repaired along the paper's lines | Lemma 3 (E7), Theorem 4's counts, balance and the case `β = 0` (E11, E12), Lemma 7's uniformity (E13), the end of Lemma 8 (E16), two steps of Lemma 9 (E17) |
| Remarks that are not exact | Chernoff's bound does give the exponent of the upper bound (E4); "any SDP can be solved in polynomial time" (E5); isolated vertices for `β = 0` (E6); the equation of a curve in Fig. 4 (E19) |
| Missing hypotheses | Section 4: `n ≥ 4` in Lemma 1, `n` large in Lemmas 2 and 10, `δ` small in Lemma 9, a balanced partial recovery in Theorem 4 |
| Redundant hypotheses | Section 5: the first hypothesis of Lemma 11, `β ≤ α` for the constant `32/3` |
| Use of cited results | correct in the proofs; McSherry (2001), in a comparison, does not have the constant `64` (E3); for Massoulié (2014) in Theorem 4 the guarantee is in the details of the source, and without balance (E10) |

Theorems 1, 2 and 3 are true as stated. Theorem 4 is true for a partial recovery that returns a
balanced partition, which the paper does not ask for (E11).

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Isolated vertices of `G(N, p)` below the connectivity threshold | Theorem 1 for `β = 0` | Erdős and Rényi (1959, 1960), the paper's [17], [18] | [`External.ErdosRenyi1959.tendsto_erProb_exists_isolated`](../../Abbe2016/External/ErdosRenyi1959/Isolated.lean#L581) | second moment method |
| Connectivity of `G(N, p)` above the threshold | Theorem 2 for `β = 0`; Section III | the same | [`External.ErdosRenyi1959.tendsto_erProb_connected`](../../Abbe2016/External/ErdosRenyi1959/Isolated.lean#L688) | union bound over the cuts |
| Matrix Bernstein inequality (Theorem 5) | Lemmas 12, 13 | Tropp (2012), the paper's [36], Theorem 1.4 | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) | Tropp's: Lieb's concavity theorem, the master tail bound and the bound on the matrix moment generating function; from lean4-matrix-concentration |
| Bernstein inequality | Lemmas 8, 9 | no reference in the paper; Tropp (2012), Theorem 1.4 in dimension `1` | [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) | Chernoff's method |
| Multiplicative Chernoff bound | Lemmas 9, 10, 14 | no reference in the paper; Mitzenmacher and Upfal (2005), Theorem 4.4 | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) | the source's |
| Spectral norm of a sparse random graph | not cited; used in the repairs of E10 and E18 | Feige and Ofek (2005), as given by Chin, Rao and Vu (2015) | [`External.FeigeOfek2005.opNorm_restrict_sub_le`](../../Abbe2016/External/FeigeOfek2005/SpectralNorm.lean#L31) | the sources': a net of the ball, with light and heavy couples; from lean4-matrix-concentration |

Other results from the literature are proved as claims about the paper's own objects:

- [`partialRecovery_exists`](../../Abbe2016/FullRecovery/PartialRecovery.lean#L547) is the partial recovery that Section VII-B takes from Massoulié (2014)
  (E10). The procedure, [`spectralPartition`](../../Abbe2016/FullRecovery/SpectralPartition.lean#L73), is that of Chin, Rao and Vu (2015), Figure 1, in integer
  arithmetic.
- [`maximumLikelihood_npHard`](../../Abbe2016/PolynomialTime/MaximumLikelihood.lean#L115) is the NP-hardness of maximum likelihood, "well-known" in Section III.
  It follows from the NP-completeness of minimum bisection (Garey, Johnson and Stockmeyer 1976), which
  lean4-complexity proves.
- [`sdpEstimator_polyTime`](../../Abbe2016/PolynomialTime/Sdp.lean#L95) replaces the sentence that "any SDP can be solved in polynomial time"
  (E5). The program (17) is solved by the interior point method that lean4-complexity
  formalizes.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| `C(n, k) ≤ (n e/k)^k` | Eqs. (14), (32), (33) | [`Nat.choose_le_mul_exp_div_pow`](../../Abbe2016/Basic/Binomial.lean#L24) |
| `log C(N, k) ≥ k log N - log k! - log 4` for `k ≤ √N` (from a blog, the paper's [28]) | Lemma 7 | [`Nat.log_choose_ge`](../../Abbe2016/Basic/Binomial.lean#L143) |
| `log k! ≤ (k + 1) log((k + 1)/e)` | Lemma 7 | [`Nat.log_factorial_le_of_six_le`](../../Abbe2016/Basic/Binomial.lean#L183), for `k ≥ 6` (E14) |
| Maximum a posteriori decoding is optimal | Section III | [`sbmProb_samePartition_le_map`](../../Abbe2016/Discussion.lean#L916) |
| Weak duality and complementary slackness for (17), (19) | Lemma 6 | proved for this program, in [`lemma6`](../../Abbe2016/SDP/Lemma6.lean#L332) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Erdős and Rényi [17], [18] | Theorems 1, 2 for `β = 0` | correct, for `G(n/2, p)`: the threshold is at `α = 2` |
| Tropp [36] | Lemmas 12, 13 | correct |
| Massoulié [29] | Theorem 4 | correct in substance: the guarantee follows from his Theorem 2.1 (iii), not from the statement of his main theorem; it is for independent labels and does not include balance (E10) |
| McSherry, for the condition `(α - β)² > 64(α + β)` | Section III, a comparison | not in the source as printed (E3) |
| The binomial bound [28] | Lemma 7 | correct |
| Duality for semidefinite programs, Vandenberghe and Boyd [7], Section 3 | Lemma 6 | correct |
| Lemma 8, for Eq. (13) | Theorem 2 | the lemma has an `o(1)` in the exponent that Eq. (13) drops (E8) |

The other citations give context: the earlier algorithms of Section II, the detection threshold, the
censored block model, and the work on more general models.

## 3. Errors and gaps in the paper

### E1. Section III: connectivity for `α = 0`

"Similarly, if `α = 0` and `β > 0`, the graph consists of a bipartite Erdős-Rényi graph, and
connectivity is ensured as long as `β > 0`, hence recovery." For `0 < β < 2` the bipartite graph has
isolated vertices with high probability, and maximum likelihood fails ([`alpha_zero_failure`](../../Abbe2016/Discussion.lean#L997)). The next
sentence of the paper says so too: "if `α = 0` or `β = 0`, `(α + β)/2 < 1` prohibits recovery". The
parallel sentence for `β = 0` has the condition `α > 2`, and `β > 2` is meant here. In Lean:
[`alpha_zero_recovery`](../../Abbe2016/Discussion.lean#L1007), for `β > 2`.

### E2. Section III: two claims without proof

"The maximum likelihood estimator does not coincide with the planted partition w.h.p." below the
threshold (line 302). Theorem 1, which the sentence summarizes, gives a probability bounded away from
zero, not one that tends to `1`. The claim is true, with ties counted as failures. For `β > 0` it follows
from the estimates of Section V: `ρ(n)` is at least `n^{-a}` for some `a < 1`, so `ρ(n) |H|` tends to
infinity, and since the events `F_H^{(j)}` are independent, `P(F_H) → 1`; also `P(Δ) → 1`. For
`β = 0`, both communities have isolated vertices with probability tending to `1`. Abbe and Sandon
(2015, Remark 2 of the arXiv version) state it for every algorithm and for several communities. In
Lean: [`theorem1_whp`](../../Abbe2016/MainResults.lean#L47).

"For `α, β > 0`, recovery is still possible at the threshold" has no proof in the paper. The claim is
true. The bound of Eq. (13) is not enough at `f(α, β) = 1`, where the first terms of the union bound
stay of order one: a factor that tends to `0` is needed. In Lean, [`thr_recovery`](../../Abbe2016/UpperBound/Threshold.lean#L506) proves it for
`α > β > 0`: the Chernoff bound is sharpened by a factor from the anticoncentration of the tilted law,
and the rest is the union bound of Section VI. Mossel, Neeman and Sly (2016) prove a sharper
statement.

### E3. Section III: the constant `31/3`

The condition of Theorem 3, `(α - β)² > 8(α + β) + (8/3)(α - β)`, "is implied by
`(α - β)² > 31/3 (α + β)`" (line 317). It is not: at `α = 10.5`, `β = 0.01`,

- `(α - β)² = 110.0401` and `(31/3)(α + β) = 108.6033…`, so the second condition holds;
- `8(α + β) + (8/3)(α - β) = 112.0533…`, so the first does not.

Since `α - β ≤ α + β`, the constant `8 + 8/3 = 32/3` works, and it is the best one, as `β → 0` shows.
In Lean: [`not_sdp_condition_of_thirtyOne`](../../Abbe2016/Thresholds.lean#L157), [`sdp_condition_of_thirtyTwo`](../../Abbe2016/Thresholds.lean#L164), [`thirtyTwo_sharp`](../../Abbe2016/Thresholds.lean#L170). The
conclusion that the paper draws, an improvement on the condition `(α - β)² > 64(α + β)`, stands
([`sdp_condition_of_mcSherry`](../../Abbe2016/Thresholds.lean#L177)). The paper takes this condition from McSherry (2001), whose Corollary 1
has a constant that is not given, and assumes an edge variance of at least `(log n)⁶/n`, which leaves
out `p = α log n / n` (Section 10). The published article gives a condition of this kind itself, in
Section I (`pn = Ω(log(n)⁶)`), and not in Section III.

### E4. Section III and Appendix A: Chernoff bounds

"Standard estimates à la CLT, Chernoff, or Sanov's Theorem do not provide the right answer in our
regime" (line 308), and "one can't hope to obtain this bound", Eq. (27), "using standard techniques
such as Central Limit Theorem approximations or Chernoff bounds", whose error in the exponent is said
to be of order `log n` (line 1008). For the upper bound, Chernoff's method gives the exact exponent,
with no error term and for every `n`: with `e^t = √(p/q)`,

`P(∑_{i ≤ M} (Z_i - W_i) ≥ 0) ≤ E e^{t ∑(Z_i - W_i)} ≤ exp(-M (√p - √q)²)`,

and `(√p - √q)² = 2 f(α, β) log n / n` ([`l8_chernoff`](../../Abbe2016/Tail/Lemma8.lean#L296)). This is Eq. (13), and the upper half of
Eq. (27). The lower bound of Theorem 1 needs an estimate from below, which Chernoff's bound does
not give; the paper takes it from Lemma 7. The remark does not enter any proof.

### E5. Sections III and VII-A: running times

"Any SDP can be solved in polynomial time using methods such as the Interior Point Method" (line 743)
is not known in this generality. Interior point methods solve a semidefinite program approximately,
in time polynomial in its size and in the number of digits of the precision, under bounds on its
feasible set; an exact solution may be irrational. The conclusion that the paper draws holds:

- the program (17) is solved to within an additive error `1/k` in time polynomial in `n` and
  `log k` (lean4-complexity);
- when the condition of Lemma 6 holds, an additive error `1/k(n)`, for an integer `k(n)` with
  polynomially many digits, is small enough to read the communities off the first row of the
  approximate solution, because the matrix of the condition has integer entries
  ([`samePartition_sdpEstimator`](../../Abbe2016/PolynomialTime/Sdp.lean#L316)).

In Lean: [`sdpEstimator_polyTime`](../../Abbe2016/PolynomialTime/Sdp.lean#L95), [`theorem3_polyTime`](../../Abbe2016/PolynomialTime/Theorem3.lean#L122).

### E6. Section V: isolated vertices for `β = 0`

"If `β = 0`, recovery is possibly [sic] if and only if there are no isolated nodes." For a given graph this
is not exact. With one isolated vertex in all, the other vertices of its community connected and the
other community connected, only one balanced partition has no edge across, and maximum likelihood
recovers it. In the other direction, both communities may split into components with no isolated vertex,
with a component of one and a component of the other of the same size: exchanging the two gives
another partition with no edge across.
The threshold is right, and the proofs use only that: with an isolated vertex in each community,
maximum likelihood fails; with both communities connected, it succeeds.

### E7. Lemma 3: a limit in place of a bound

The proof needs `(1 - ρ(n))^{n/γ(n)} ≤ 1/10` for `n` large. It shows (lines 507–511) that the limit
is at most `1/10`, which does not bound the terms, and says that the bound is obvious when `ρ(n)` is
not `o(1)`, which leaves out sequences that tend to `0` along a subsequence. The inequality
`1 - x ≤ e^{-x}` gives the bound for every `n`: `(1 - ρ)^{n/γ} ≤ e^{-ρ n/γ} < 1/10`. In Lean: [`lemma3`](../../Abbe2016/LowerBound/Events.lean#L735).

### E8. Eq. (13) from Lemma 8

The paper says that Lemma 8 shows Eq. (13). Lemma 8 has `f(α, β) + o(1)` in the exponent and Eq. (13)
has `f(α, β)`. The difference matters, since the exponent is multiplied by `4k(n/2 - k) log n / n`,
which is up to `(n/4) log n`. Eq. (13) is true, for every `n`, by Chernoff's bound (E4). For Theorem
2, Lemma 8 is enough:
`f(α, β) ≥ 1 + ε` leaves room for the `o(1)`. In Lean: [`eq13`](../../Abbe2016/Tail/Lemma8.lean#L427) and [`eq14`](../../Abbe2016/UpperBound/Theorem2.lean#L570) as printed, by Chernoff's
bound; Theorem 2 through Lemma 8 ([`eq14_of_lemma8`](../../Abbe2016/UpperBound/Theorem2.lean#L610), [`upperBound_rate`](../../Abbe2016/UpperBound/Theorem2.lean#L640)), as in the paper.

### E9. Lemma 6: the matrix

The published Lemma 6 has the condition `2 L_SBM + I_n + 11ᵀ ⪰ 0`, `λ₂(2 L_SBM + I_n + 11ᵀ) > 0`. It
is false: for `n = 4` and the graph with no edge, `I_4 + 11ᵀ` is positive definite, and every
balanced `x ∈ {±1}⁴` gives the same objective as `g` ([`lemma6_printed_false`](../../Abbe2016/SDP/Lemma6.lean#L389)). The arXiv version has
`2 L_SBM + I_n - 11ᵀ` (line 757), which is never positive semidefinite for `n ≥ 2`, since
`1ᵀ(2 L_SBM + I_n - 11ᵀ)1 ≤ n - n²`.

The matrix meant is `2 L_SBM + 11ᵀ`. The proof takes `Y = 2(D⁺ - D⁻) + I_n`, and
`B = 2A - 11ᵀ + I_n`, so that `Y - B = 2 L_SBM + 11ᵀ`. This is also the matrix whose decomposition
`C - Γ` and eigenvalues the paper computes. In Lean: [`lemma6`](../../Abbe2016/SDP/Lemma6.lean#L332).

### E10. Theorem 4: the partial recovery of Massoulié

"This algorithm is guaranteed [29] to output, with high probability, a partition … correct for at
least `(1 - δ(C)) n` nodes, where `δ(C) → 0` as `C → ∞`" (line 840). The main theorem of Massoulié
(2014), Theorem 1.1, says only that above the detection threshold a partition is found whose overlap
with the communities tends to some `r > 0`. The guarantee follows from his Theorem 2.1 (iii), where
`r = P(X ≥ x) - P(-X ≥ x)` for a variable `X` of mean `1` and of variance `1/(β²/α - 1)` in his
notation. This variance is of order `1/C` on `G₁`, so `r → 1` as `C → ∞` for `x` near `1/2`. The paper
does not give this step. Two differences remain: his labels are independent, while those of the
paper are balanced, and his partition need not be balanced, which the last rule of the algorithm
needs (E11).

[`partialRecovery_exists`](../../Abbe2016/FullRecovery/PartialRecovery.lean#L547) proves the guarantee, with balance and in the model of the paper, for the
trimmed spectral partition of Chin, Rao and Vu (2015). Theorem 4 is stated in Lean for any procedure
with the guarantee ([`theorem4`](../../Abbe2016/MainResults.lean#L99)), and for this one with no assumption ([`theorem4_spectralPartition`](../../Abbe2016/MainResults.lean#L113)).

### E11. Theorem 4: the local improvement

- The last rule of the algorithm is: "If the number of flips in each cluster is not the same, keep
  the clusters unchanged." If the partial recovery returns clusters of different sizes, then flipping
  exactly the wrong vertices makes different numbers of flips, and the rule discards the right
  answer. The guarantee must therefore include that the partition is balanced, which the paper does
  not say, although Eq. (22) counts the same number of wrong vertices in each community. The proof
  does not mention the rule. In Lean: the second condition of
  [`PartialRecoveryGuarantee`](../../palomar/Abbe2016/Challenge.lean#L174), and [`localImprovement_eq_of_flipLabel_eq`](../../Abbe2016/FullRecovery/Theorem4.lean#L43).
- Eq. (22) is an equality for idealized counts: exactly `δ n/2` wrong vertices in each community, and
  a vertex counted among its own neighbours. With "at most" in place of "exactly", Eq. (23) needs
  that the probability is monotone in the numbers of terms and in replacing `Bernoulli(q)` by
  `Bernoulli(p)` variables ([`eq23`](../../Abbe2016/FullRecovery/Theorem4.lean#L847)).
- "Using Lemma 14, it can be shown that the degree of any node in `H₂` is at least
  `n(1 - 2C/log n)`" (line 874). Lemma 14 gives one less, `n - 1 - 2Cn/log n`. The argument of the lemma
  gives the bound ([`degree_compl_ge`](../../Abbe2016/FullRecovery/Theorem4.lean#L303)).
- The clusters are defined up to a global flip, and `δ(C)` may be `0`, where `γ = 1/(δ√(log(1/δ)))` has
  no meaning. The formal proof takes a fixed `δ'` above `δ(C)`.

### E12. Theorem 4 and Lemma 9 for `β = 0`

Theorem 4 is stated for `f(α, β) > 1`, which includes `β = 0`, `α > 2`, but its proof uses Lemma 9
and the function `g`, which contain `log β`. The case needs its own estimate, simpler since the sums
of `Bernoulli(q)` variables vanish (`fr_tail4_lim_zero`).

### E13. Lemma 7: uniformity in `τ`

Eq. (31) replaces `(1 - p)^{m - k}(1 - q)^{m - l}` by `exp(-(m/n)(α + β) log n + o((m/n) log n))`, with
`k = τ (m/n) log n`. The error is of the stated order for bounded `τ`, but the maximum that defines
`T*` runs over all `τ`, up to `n / log n`. The published article adds after Eq. (35) that `τ` is taken
constant, which "will be justified in (42)", where `τ` is the maximizer. This covers Eq. (30), where
the bound is needed at the maximizer only, and not Eq. (29), where it is needed at every `τ`. For
Eq. (29) the error has to be kept: it is absorbed by the growth of `h(α, β, τ, ε)` in `τ`
([`lemma7_lower`](../../Abbe2016/Tail/Lemma7.lean#L342)). The lemma is used with `ε`
depending on `n`, so its `o(·)` must be uniform in bounded `ε` too, which it is.

### E14. Lemma 7: a bound on `log k!`

`log(k!) ≤ (k + 1) log((k + 1)/e)` (line 1066) fails for `k ≤ 5`: at `k = 1` it reads
`0 ≤ 2 log(2/e) = -0.613…`, and at `k = 5`, `4.787… ≤ 4.750…`. It holds for `k ≥ 6`. The proof uses it for
`k = τ (m/n) log n`, which tends to infinity, so nothing changes. In Lean:
[`Nat.log_factorial_le_of_six_le`](../../Abbe2016/Basic/Binomial.lean#L183), [`Nat.not_log_factorial_le_one`](../../Abbe2016/Basic/Binomial.lean#L194).

### E15. Lemma 4: a factor two in the indices

The displays after Eq. (43) identify the term `k = τ log n` of the sum for `m = n/2` with
`T*(n/2, p, q, ε)`, `ε = 1/log log n` (line 1155). In the definition of `T*` the index is
`τ (m/n) log n = (τ/2) log n`, so the two match with `2τ` for `τ` and `ε = 2/log log n`. Since `ε → 0`,
the result is the same.

### E16. Lemma 8: the largest term, and the second case

- Eq. (48) rests on the remark that every term of the double sum is at most `T*(m, p, q, 0)`, which has
  no argument. It is true for `q ≤ p`: exchanging `k₁ < k₂` in the term does not decrease it, so its
  square is at most the product of the terms at `(k₁, k₁)` and `(k₂, k₂)`
  ([`l8_term_le_dominantT`](../../Abbe2016/Tail/Lemma8.lean#L72)).
- Eq. (52) replaces `P(Z = k₁ + k₂)` by `P(Z = k₂)` in each term. This is false term by term when
  `k₁ + k₂` is below the mean of `Z`. It is true for the sums over `k₂`: `P(Z - W = d) ≤ P(Z - W = 0)`
  for `d ≥ 0` and `q ≤ p` ([`l8_diff_le_diff_zero`](../../Abbe2016/Tail/Lemma8.lean#L170), [`eq52`](../../Abbe2016/Tail/Lemma8.lean#L215)).
- The sums of Eq. (52) over `0 ≤ k₁ ≤ log² n` have `L + 1` terms, for `L = ⌊log² n⌋`, so the factors
  are `(L + 1)²` and `L + 1`, for `log⁴ n` and `log² n`.
- Eq. (53) has `log² n + mβ log n / n` where the event `Z ≥ log² n` gives `log² n - mβ log n / n`. The
  term is of smaller order than `log² n`.
- At the end the error terms, `exp(-Ω(1) log² n / log log n)`, are compared with `e^{log n}` (line
  1266). They have to be small compared with the main term, which can be as small as
  `exp(-2 f(α, β) log n log log n)`. They are, because `log² n / log log n` grows faster than
  `log n log log n`.

### E17. Lemma 9

- The statement gives the exponent `g(α, β, δ)` "defined in (28)". The proof and Eq. (24) give
  `g(α, β, -γδ)`, with the function `g` of the proof of Theorem 4, which is half of that of Eq. (28) at
  twice the argument. As printed, the exponent is close to `2 f(α, β)` for `δ` small, twice the true
  one, and for `f(α, β) ≤ 1` and `δ` small the bound is false, for example at `α = 4`,
  `β = (2 - √1.5)² ≈ 0.601`, where `f(α, β) = 3/4`. For `f(α, β) > 1`, the case of Theorem 4, the term
  `n^{-(1 + Ω(1))}` covers the difference.
- After Eq. (56), the sum of `δn + 2Cn/log n` variables is replaced by the sum of `δn` of them (line
  1304), "≤". Fewer terms make the probability smaller. With `2δn` terms the bound is valid and the
  conclusion the same.
- Eq. (60) bounds the terms of the sum by the largest one of the form `T*` at the offset
  `-γδ log n`. This needs the offset to be above the mean, `γδ < (α - β)/2`, which holds for `δ`
  small. The proof asks for `δ` small, for another reason; the statement does not (Section 4).

In Lean: [`lemma9`](../../Abbe2016/Tail/Lemma9.lean#L554), [`l9_eq56`](../../Abbe2016/Tail/Lemma9.lean#L62).

### E18. Lemma 11: the cross terms

Lemma 11 deduces condition (21), that `C - Γ` is positive definite on the orthogonal complement of
`g`, from bounds on the largest eigenvalues of the projections of `Γ` onto the line of `1` and onto
its orthogonal complement. Its proof says that (21) "is satisfied if the following holds on the
orthogonal of `g`" (line 1424): the smallest eigenvalue of `C` exceeds the largest of `Γ` on each of the two
subspaces. But `Γ` does not preserve them: for `v` orthogonal to `1` and `g`, `1ᵀ Γ v = 4 (deg⁻)ᵀ v`,
where `deg⁻` is the vector of the numbers of neighbours across. A quadratic form that is positive on
two orthogonal subspaces need not be positive on their sum. On six vertices there are graphs where
both bounds hold and `C - Γ` is not positive semidefinite: for the communities `{0, 1, 2}` and
`{3, 4, 5}`, the edges `01`, `02`, `03`, `04`, `34`, `35`, `p = 7/60` and `q = 1/10`.

The lemma, a statement about probabilities, is true as printed:

- if `f(α, β) > 1`, its conclusion holds without its hypotheses: this is the theorem of Hajek, Wu and
  Xu (2016) and Bandeira (2018) that the semidefinite program succeeds down to the threshold;
- if `f(α, β) ≤ 1`, its second hypothesis fails: with probability at least `n^{-ε}` some vertex has
  more neighbours across than inside (for `β = 0`, some vertex is isolated), by the estimates of
  Section V.

In Lean: [`lemma11`](../../Abbe2016/SDP/Lemma11.lean#L678), by this argument, and [`lemma11_margin`](../../Abbe2016/SDP/Lemma11.lean#L575), by the paper's. The second has a margin
`1 - η` in the two hypotheses, which absorbs the cross terms, since `|deg⁻|² = O(n log² n)`. Lemmas 12
and 13 hold with a margin, so the paper's proof of Theorem 3 is sound with this form of the lemma.

### E19. Fig. 4: the threshold curve

The red curve is given as "`(α - β)² - 4(α + β) - 4 = 0`". By the condition of Theorem 2,
`(α - β)² > 4(α + β) - 4`, it is `(α - β)² - 4(α + β) + 4 = 0` ([`thresholdF_eq_one_iff`](../../Abbe2016/Thresholds.lean#L202)).

The remark of the caption that condition (21) is not necessary for the program to recover the
communities is right: [`condition21_not_necessary`](../../Abbe2016/SDP/Decomposition.lean#L411) proves it on four vertices, with the communities
`{0, 1}` and `{2, 3}` and the single edge `01`.

### E20. Typos

- The proof of Theorem 1 is headed "Proof of Theorem 4" (line 545).
- Section VI, after "Combining (14) and (15)" (line 679): `log 2k - (2k/n) log n + 1` for
  `log 2k - (2k/n) log n - 1`; the lines before and after have the right sign.
- Proof of Lemma 5 (line 622): the other partition has "a smaller cut", for "a cut that is not
  larger": the union bound counts ties as failures.
- Proofs of Lemmas 4 and 8 (lines 1129, 1189): `q = α log n / n` for `q = β log n / n`.
- Eqs. (29), (30): `g(m, n, ε)` for `g(α, β, ε)`.
- Eq. (39): the factor `τ` for `τ + ε`.
- Proof of Lemma 8, before Eq. (48): the reference for `T*` is to the wrong place.
- Proof of Lemma 13: `-2M` for `2M` in the bound of `σ₂²` (line 1520); `σ² =` for `σ² ≤` (line
  1526); `Γ₂^{⊥1}` for `Γ^{⊥1}` in the last display (line 1530).
- Before Lemma 7 (line 1011): `T(m, p, q, ε log n)` is compared with `T*(m, p, q, ε)`, whose offset is
  `ε (m/n) log n`. This is the slip of E15.
- Before Eq. (37): `log(1 + τ(1/n) log n)` for `log(1 + τ(m/n) log n)`.
- Eq. (60): the last argument of `T*` is printed `-γδ log n`; it should be the offset divided by
  `(m/n) log n`, that is `-2γδ` for `m = n/2`.
- Definitions 1 and 3 ask for `ε ≥ 0` and `δ ≥ 0`; Eqs. (57)–(60) use them at negative values.
- Section VII-A (line 743): "the solution of (17) is `g`" for `gg^T`.
- The abstract of the published article prints the threshold as `(α + β/2) - √(αβ)`, twice, for
  `(α + β)/2 - √(αβ)`. The arXiv version has it right.

Misprints of the arXiv version that the published article corrects are not listed.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Lemma 1 | `n ≥ 4` | `n = 2`: exchanging the two vertices gives the same partition. With `q ≥ 2/3`, `P(F_A) = q` and `P(F) = 0` | `2 ≤ m` in [`lemma1`](../../Abbe2016/LowerBound/Events.lean#L293), for `n = 2m` |
| Lemma 2, Lemma 10 | `n` large | Lemma 10 is false at `α = 1000`, `n = 10⁵`: the mean degree inside `H` is about `7.5`, and `δ(n)` is about `4.7`. Lemma 2 rests on Lemma 10 | "for `n` large" in [`lemma2`](../../Abbe2016/LowerBound/Events.lean#L626), [`lemma10`](../../Abbe2016/LowerBound/Events.lean#L610) |
| Lemma 9 | `δ` small enough | `δ = 1/2`, `α = 10`, `β = 1`: the two sides of the event have the same law up to the terms from the `2Cn/log n` neighbours, so the probability does not tend to `0`, while the bound does | `∃ δ₀ > 0, ∀ δ ∈ (0, δ₀)` in [`lemma9`](../../Abbe2016/Tail/Lemma9.lean#L554) |
| Theorem 4, the partial recovery | the partition returned is balanced | E11 | [`PartialRecoveryGuarantee`](../../palomar/Abbe2016/Challenge.lean#L174) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Lemma 11 | the first one, on `λ_max(Γ^1)`: it always holds, by Lemma 12 | kept, as in the paper |
| Lemma 11 for `f(α, β) > 1` | both (E18) | kept; [`sharp_certificate`](../../Abbe2016/SDP/SharpCertificate.lean#L534) has neither |
| Eq. (13) | `n` large, and `k ≤ n/4` | dropped: every `n` with `α log n / n ≤ 1`, every `k ≤ n/2` |
| Eqs. (7), (11) | `α, β ≥ 0` | dropped |
| Section III, `(α - β)² > (32/3)(α + β)` | `α ≥ β` | dropped |
| Section III, the properties of `f` | `α, β ≥ 0` | dropped |
| Section VII-B, `G₁` is a stochastic block model | probabilities in `[0, 1]` | dropped |

## 6. How the formalization reads the paper

Representation choices:

- **The parameters** satisfy `α > β ≥ 0`, as Section V assumes, wherever a statement needs it: Theorem
  3 is false for `α < β` (`α = 0` and `β = 10` satisfy its inequality).
- **The model.** The vertices are `Fin (2m)`, with `n = 2m`. The labelling is uniform among the
  balanced ones, and the probability of an event, [`sbmProb`](../../palomar/Abbe2016/Challenge.lean#L104), is a finite sum of products of edge
  probabilities. `Model/Measure.lean` proves that this is the product measure of independent
  edges.
- **The edge probabilities** are `min(1, c log n / n)`, equal to `c log n / n` for `n` large
  ([`edgeProb_eventually_eq`](../../Abbe2016/Model/Basic.lean#L539)).
- **"Up to a global flip".** `SamePartition σ τ` says that `τ` is `σ` or its complement.
- **"Maximum likelihood fails"** when some balanced labelling of another partition has a likelihood at
  least that of the truth. Ties count as failures. This is the reading under which the proof of Lemma 1 is
  right, since exchanging two adjacent vertices may leave the likelihood unchanged. It is the stronger
  reading for Theorem 2. For Theorem 1, [`theorem1_estimator`](../../Abbe2016/MainResults.lean#L58) covers every rule to break ties: any
  estimator fails with probability bounded away from zero.
- **"With high probability"** is a limit along even `n`; "bounded away from zero" is "at least some
  `c > 0` for `n` large".
- **`o(1)`** is written out: for every `η > 0`, the bound with `η` for `n` large. In Lemma 8 it is
  uniform in `k`, and in Lemma 7 in `m` and in bounded `ε`, as the proofs that cite them need.
- **The events of Section V** are for the standard labelling, whose first `m` vertices are the
  community `A`. The model with a uniform labelling reduces to it by symmetry. The set `H` has
  `⌈n/γ(n)⌉` vertices.
- **Projections.** `Γ^S` is the matrix `Π Γ Π`, and `λ_max` the largest eigenvalue. Condition (21)
  is stated through quadratic forms on the subspace, since the matrix `Π Γ Π` has the eigenvalue `0` off
  it, and [`condition21_iff`](../../Abbe2016/SDP/Decomposition.lean#L355) proves that it is the condition of Lemma 6.
- **The objective of (16).** "The number of within-community edges minus the across-community edges" is
  `xᵀBx` up to constants for a balanced `x` ([`objective_eq`](../../Abbe2016/SDP/Lemma6.lean#L464)). In general `xᵀBx` also has the term
  `-(1ᵀx)²`, a penalty for unbalanced labellings, which replaces the constraint that (16) drops.
- **The algorithm of Section VII-B** is a function of the graph `G` and of the random graph `H₁`. The
  partial recovery is a parameter with the guarantee of the paper; its accuracy `δ(C)` is part of the
  guarantee, so the constant `C` of Theorem 4 depends on the procedure as well as on `α` and `β`.
- **Polynomial time** means on a multitape Turing machine over a binary alphabet, in time and space
  polynomial in the length of the encoding of the adjacency matrix. In Theorem 4 the time to draw
  `H₁` is not counted: the machine reads `H₁` with `G`.
- **NP-hardness of maximum likelihood** is a statement about reductions: every problem in NP reduces
  in polynomial time to finding a labelling of largest likelihood.

Corrections of statements, each explained in Section 3: Lemma 6 (E9), Lemma 9 (E17), the constant
`32/3` (E3), `β > 2` for `α = 0` (E1), `k ≥ 6` in the bound on `log k!` (E14), the factors of Eq. (52)
(E16), the curve of Fig. 4 (E19).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | Finding |
| --- | --- | --- | --- | --- |
| Eq. (13) | from Lemma 8 | Chernoff's bound with `e^t = √(p/q)` | Lemma 8 gives it only with an `o(1)` in the exponent | E8 |
| Lemma 3 | the limit of `(1 - ρ)^{n/γ}` | `(1 - ρ)^k ≤ e^{-ρk}` for every `n` | the limit does not bound the terms | E7 |
| Lemma 7, Eq. (29) | an error term uniform in `τ` | the term is kept and absorbed by the growth of `h` | the error is not uniform in `τ` | E13 |
| Lemma 4 | the term of index `τ log n` compared with `T*` at `ε = 1/log log n` | at `ε = 2/log log n` | the index in `T*` is `τ (m/n) log n` | E15 |
| Eq. (52) | a bound term by term | the comparison `P(Z - W = d) ≤ P(Z - W = 0)` of the sums over `k₂` | the bound is false term by term below the mean | E16 |
| Lemma 8, the end | the error terms compared with `e^{log n}` | compared with the main term | the main term can be much smaller | E16 |
| Lemma 9 | `δn` terms in the second sum of Eq. (56) | `2δn` terms | the paper's inequality goes the wrong way | E17 |
| Lemma 11 | positivity on two subspaces | for `f(α, β) > 1` the certificate of Hajek, Wu and Xu; for `f(α, β) ≤ 1` the second hypothesis fails, by the estimates of Section V | the cross terms do not vanish, and the hypotheses do not control them | E18 |
| Lemma 11, the form that Theorem 3 uses | the same | the paper's argument with a margin in the hypotheses and a bound on the cross terms | the same | E18 |
| Theorem 4, degrees in `H₂` | from Lemma 14 | the argument of Lemma 14 at a value smaller by one | Lemma 14 gives one less than needed | E11 |
| Theorem 4, Eq. (23) | idealized counts | the actual counts, with a comparison of the two probabilities | Eq. (22) is not an equality for the actual counts | E11 |
| Theorem 4, the local improvement | not discussed | the numbers of flips agree when the partial recovery is balanced | the rule of the algorithm asks for it | E11 |
| Theorem 4, the union bound | at `δ = δ(C)`, for fixed clusters, the two steps "(almost) independent" | at a fixed `δ' > δ(C)`, averaged over the output of the partial recovery, with the exact independence of `G₁` and `G₂` given `H₁` | `γ` has no meaning at `δ(C) = 0`; the clusters are defined up to a flip | E11 |
| Theorem 4 for `β = 0` | not treated | the proof of Lemma 9 with the sums of `Bernoulli(q)` variables equal to zero | `log β` has no meaning | E12 |
| Theorem 4, the partial recovery | cited from Massoulié (2014) | proved for the trimmed spectral partition of Chin, Rao and Vu (2015) | the cited result is for independent labels and does not give a balanced partition; Theorem 4 needs only some procedure with the guarantee | E10 |

Results that the paper states without proof have no argument to follow: failure with probability
tending to `1` and recovery at the threshold (E2), Eq. (27), and the claims of Section III. Their
docstrings name the arguments used. Eq. (27)
has its lower bound from Lemma 7 and its upper bound from Chernoff's bound, which the paper rules out
(E4).

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Labels that start with `rt:` name
claims of the running text; they are listed in [`paper_routes.tsv`](paper_routes.tsv).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](../../Abbe2016/MainResults.lean#L35) | [`External.ErdosRenyi1959.tendsto_erProb_exists_isolated`](../../Abbe2016/External/ErdosRenyi1959/Isolated.lean#L581), [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| Lemma 1 | [`lemma1`](../../Abbe2016/LowerBound/Events.lean#L293) | none |
| Lemma 2 | [`lemma2`](../../Abbe2016/LowerBound/Events.lean#L626) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| Lemma 3 | [`lemma3`](../../Abbe2016/LowerBound/Events.lean#L735) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| Lemma 4 | [`lemma4`](../../Abbe2016/Tail/Lemma4.lean#L106) | none |
| Eq. (7) | `eq7` | none |
| Eq. (8) | `eq8` | none |
| Eq. (44) | [`eq44`](../../Abbe2016/Tail/Lemma4.lean#L69) | none |
| `rt:beta0-isolated` | [`mlFails_of_isolated`](../../Abbe2016/LowerBound/Events.lean#L827) | none |
| Theorem 2 | [`theorem2`](../../Abbe2016/MainResults.lean#L72) | [`External.ErdosRenyi1959.tendsto_erProb_connected`](../../Abbe2016/External/ErdosRenyi1959/Isolated.lean#L688), [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Lemma 5 | [`lemma5`](../../Abbe2016/UpperBound/Theorem2.lean#L169) | none |
| Eq. (11) | [`eq11`](../../Abbe2016/UpperBound/Theorem2.lean#L348) | none |
| Eq. (12) | [`eq12`](../../Abbe2016/UpperBound/Theorem2.lean#L435) | none |
| Eq. (13) | [`eq13`](../../Abbe2016/Tail/Lemma8.lean#L427) | none |
| Eq. (14) | [`eq14`](../../Abbe2016/UpperBound/Theorem2.lean#L570) | none |
| Eq. (14), through Lemma 8 | [`eq14_of_lemma8`](../../Abbe2016/UpperBound/Theorem2.lean#L610) | [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Proof of Theorem 2, the rate of `P(F)` | [`upperBound_rate`](../../Abbe2016/UpperBound/Theorem2.lean#L640) | [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Theorem 3 | [`theorem3`](../../Abbe2016/MainResults.lean#L83) | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) |
| Theorem 3 | [`theorem3_polyTime`](../../Abbe2016/PolynomialTime/Theorem3.lean#L122) | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) |
| Lemma 6 | [`lemma6`](../../Abbe2016/SDP/Lemma6.lean#L332) | none |
| Eq. (20) | [`eq20`](../../Abbe2016/SDP/Lemma6.lean#L124) | none |
| `rt:sdp-relaxation` | [`sdp_relaxation`](../../Abbe2016/SDP/Lemma6.lean#L81) | none |
| Lemma 11 | [`lemma11_margin`](../../Abbe2016/SDP/Lemma11.lean#L575) | none |
| Lemma 11 | [`lemma11`](../../Abbe2016/SDP/Lemma11.lean#L678) | [`External.FeigeOfek2005.opNorm_restrict_sub_le`](../../Abbe2016/External/FeigeOfek2005/SpectralNorm.lean#L31), [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| Theorem 5 | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) | none |
| Lemma 12 | [`lemma12_margin`](../../Abbe2016/SDP/Theorem3.lean#L618) | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) |
| Lemma 12 | [`lemma12`](../../Abbe2016/SDP/Theorem3.lean#L700) | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) |
| Lemma 13 | [`lemma13_margin`](../../Abbe2016/SDP/Theorem3.lean#L716) | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) |
| Lemma 13 | [`lemma13`](../../Abbe2016/SDP/Theorem3.lean#L797) | [`External.Tropp2012.matrixBernstein`](../../Abbe2016/External/Tropp2012/MatrixBernstein.lean#L39) |
| Theorem 4 | [`theorem4`](../../Abbe2016/MainResults.lean#L99) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28), [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Theorem 4 | [`theorem4_spectralPartition`](../../Abbe2016/MainResults.lean#L113) | [`External.FeigeOfek2005.opNorm_restrict_sub_le`](../../Abbe2016/External/FeigeOfek2005/SpectralNorm.lean#L31), [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28), [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Theorem 4 | [`theorem4_polyTime`](../../Abbe2016/PolynomialTime/TwoStage.lean#L196) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28), [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Eq. (23) | [`eq23`](../../Abbe2016/FullRecovery/Theorem4.lean#L847) | none |
| `rt:degH2` | [`degree_compl_ge`](../../Abbe2016/FullRecovery/Theorem4.lean#L303) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| `rt:g1-sbm` | [`condProb_inf`](../../Abbe2016/FullRecovery/Theorem4.lean#L415) | none |
| `rt:g-continuity` | [`tendsto_gFun4`](../../Abbe2016/FullRecovery/Theorem4.lean#L1055) | none |
| Lemma 14 | [`lemma14`](../../Abbe2016/FullRecovery/Theorem4.lean#L243) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| Eq. (27) | [`eq27`](../../Abbe2016/Tail/Lemma8.lean#L442) | none |
| Lemma 7 | [`lemma7_lower`](../../Abbe2016/Tail/Lemma7.lean#L342) | none |
| Lemma 7 | [`lemma7_upper`](../../Abbe2016/Tail/Lemma7.lean#L548) | none |
| Lemma 8 | [`lemma8`](../../Abbe2016/Tail/Lemma8.lean#L845) | [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Eq. (48) | [`eq48`](../../Abbe2016/Tail/Lemma8.lean#L123) | none |
| Eq. (51) | [`eq51`](../../Abbe2016/Tail/Lemma8.lean#L662) | [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Lemma 9 | [`lemma9`](../../Abbe2016/Tail/Lemma9.lean#L554) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28), [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| Lemma 10 | [`lemma10`](../../Abbe2016/LowerBound/Events.lean#L610) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| Eq. (1) | `eq1` | none |
| `rt:ml-rewrite` | [`one_lt_thresholdF_iff`](../../Abbe2016/Thresholds.lean#L32) | none |
| `rt:thm1-equiv` | [`thresholdF_lt_one_iff`](../../Abbe2016/Thresholds.lean#L75) | none |
| `rt:f-properties` | [`thresholdF_properties`](../../Abbe2016/Thresholds.lean#L108) | none |
| `rt:detection-equiv` | [`detection_iff`](../../Abbe2016/Thresholds.lean#L117) | none |
| `rt:channel-code` | [`channel_rate`](../../Abbe2016/Thresholds.lean#L132) | none |
| `rt:map-optimal` | [`dis_map_optimal_graph`](../../Abbe2016/Discussion.lean#L242) | none |
| `rt:map-optimal` | [`sbmProb_samePartition_le_map`](../../Abbe2016/Discussion.lean#L916) | none |
| `rt:map-optimal` | [`sbmProb_not_samePartition_ge`](../../Abbe2016/Discussion.lean#L934) | none |
| `rt:map-optimal` | [`theorem1_estimator`](../../Abbe2016/MainResults.lean#L58) | [`External.ErdosRenyi1959.tendsto_erProb_exists_isolated`](../../Abbe2016/External/ErdosRenyi1959/Isolated.lean#L581), [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| `rt:ml-min-bisection` | [`mlFails_iff_cut`](../../Abbe2016/MainResults.lean#L138) | none |
| `rt:sdp-looser` | [`one_lt_thresholdF_of_sdp`](../../Abbe2016/Thresholds.lean#L141) | none |
| `rt:sdp-31-3` | [`sdp_condition_of_thirtyTwo`](../../Abbe2016/Thresholds.lean#L164) | none |
| `rt:sdp-factor-2` | [`sdp_factor_two`](../../Abbe2016/Thresholds.lean#L185) | none |
| `rt:beta0-connected` | [`beta_zero_connected`](../../Abbe2016/Discussion.lean#L954) | [`External.ErdosRenyi1959.tendsto_erProb_connected`](../../Abbe2016/External/ErdosRenyi1959/Isolated.lean#L688) |
| `rt:zero-prohibits` | [`beta_zero_failure`](../../Abbe2016/Discussion.lean#L988) | none |
| `rt:zero-prohibits` | [`alpha_zero_failure`](../../Abbe2016/Discussion.lean#L997) | none |
| `rt:alpha0-bipartite` | [`alpha_zero_recovery`](../../Abbe2016/Discussion.lean#L1007) | none |
| `rt:threshold-possible` | [`recovery_at_threshold`](../../Abbe2016/Discussion.lean#L1043) | none |
| Eq. (25) | [`eq25`](../../Abbe2016/FullRecovery/Theorem4.lean#L1143) | none |
| Eq. (25) | [`eq25_rate`](../../Abbe2016/FullRecovery/Theorem4.lean#L1191) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28), [`External.Tropp2012.bernstein`](../../Abbe2016/External/Tropp2012/Bernstein.lean#L139) |
| `rt:partial-recovery` | [`spectralPartition_guarantee`](../../Abbe2016/FullRecovery/PartialRecovery.lean#L452) | [`External.FeigeOfek2005.opNorm_restrict_sub_le`](../../Abbe2016/External/FeigeOfek2005/SpectralNorm.lean#L31) |
| `rt:partial-recovery` | [`partialRecovery_exists`](../../Abbe2016/FullRecovery/PartialRecovery.lean#L547) | [`External.FeigeOfek2005.opNorm_restrict_sub_le`](../../Abbe2016/External/FeigeOfek2005/SpectralNorm.lean#L31) |
| `rt:partial-recovery` | [`partialRecovery_polyTime`](../../Abbe2016/PolynomialTime/TwoStage.lean#L186) | [`External.FeigeOfek2005.opNorm_restrict_sub_le`](../../Abbe2016/External/FeigeOfek2005/SpectralNorm.lean#L31) |
| Eq. (45) | [`eq45`](../../Abbe2016/Tail/Lemma4.lean#L100) | none |
| Eq. (52) | [`eq52`](../../Abbe2016/Tail/Lemma8.lean#L215) | none |
| Proof of Lemma 10, the rate | [`lemma10_rate`](../../Abbe2016/LowerBound/Events.lean#L501) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| `rt:fig4` | [`thresholdF_eq_one_iff`](../../Abbe2016/Thresholds.lean#L202) | none |
| `rt:sdp-not-necessary` | [`condition21_not_necessary`](../../Abbe2016/SDP/Decomposition.lean#L411) | none |
| `rt:ml-fails-whp` | [`theorem1_whp`](../../Abbe2016/MainResults.lean#L47) | [`External.MitzenmacherUpfal2005.chernoff_binomial`](../../Abbe2016/External/MitzenmacherUpfal2005/Chernoff.lean#L28) |
| `rt:beta0-needs-2` | [`beta_zero_at_two`](../../Abbe2016/Discussion.lean#L1051) | none |
| `rt:connectivity-threshold` | [`connectivity_threshold`](../../Abbe2016/Discussion.lean#L1225) | none |
| `rt:p-eq-q` | [`p_eq_q_impossible`](../../Abbe2016/Discussion.lean#L1234) | none |
| `rt:sparse-impossible` | [`sparse_impossible`](../../Abbe2016/Discussion.lean#L1265) | none |
| `rt:objective` | [`objective_eq`](../../Abbe2016/SDP/Lemma6.lean#L464) | none |
| `rt:ml-np-hard` | [`maximumLikelihood_npHard`](../../Abbe2016/PolynomialTime/MaximumLikelihood.lean#L115) | none |
| `rt:sdp-polytime` | [`sdpEstimator_polyTime`](../../Abbe2016/PolynomialTime/Sdp.lean#L95) | none |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results of the
paper that each proof uses with those that the paper's proof cites. They agree, except for the
differences recorded in [`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

These parts of the paper are not mathematical claims with a precise statement:

- the numerical experiments of Fig. 4, and the remarks that the semidefinite program seems to
  succeed down to the threshold (a theorem since, and proved here as
  [`sdpEstimator_recovery_of_threshold`](../../Abbe2016/PolynomialTime/Theorem3.lean#L133));
- the comparison with codes on a memoryless channel in Section III, beyond the rate of the code
  ([`channel_rate`](../../Abbe2016/Thresholds.lean#L132)), and the expectation of a phase transition by analogy;
- the remark that the regime `p, q = Θ(log n / n)` is the "bottleneck regime", from which the others
  follow;
- the account of earlier and related work (Section II, Section IV, Table I), the giant component and
  the detection threshold among them;
- the remark that Eq. (27) "has been extended to other values of the parameters";
- the open problems of Section VIII (Section 11).

## 10. The paper in the literature

The literature was searched on 21 December 2026, from the paper's references outward, in arXiv,
Crossref, OpenAlex's list of citing works (the most cited ones, and those with exact recovery,
thresholds or semidefinite programs in the title), the publishers' pages, the Palomar registry, the
archive of the Lean Zulip, GitHub and general web search. The works kept are those behind the
conditions that the paper compares itself with, those that prove, sharpen, reprove or correct one of
its results, those that answer one of its open problems, and, of the many extensions, those that
contain the case of two equal communities or that the paper asks for.

Conventions:

- Dates are those of the first arXiv version, or of publication when there is none.
- "Abstract" marks a work of which only the abstract was read. A source reported at second hand is
  followed by the name of the work that gives the account.
- Works that put `n` vertices in each community write the condition `f(α, β) > 1` as
  `a + b - 2√(ab) > 1`. With `n` vertices in all it is also `√α - √β > √2`, for `α > β`.

### Before the paper

Table I of the paper lists algorithms with a sufficient condition for exact recovery. Mossel, Neeman
and Sly ([Electron. J. Probab. 2016](https://doi.org/10.1214/16-EJP4185), Section 2.3) review most of
these works and say that none of the sufficient conditions was known to be necessary.

- **Bui, Chaudhuri, Leighton and Sipser** ([FOCS 1984](https://doi.org/10.1109/SFCS.1984.715914),
  [Combinatorica 1987](https://doi.org/10.1007/BF02579448)): a minimum cut method, for
  `p = Ω(1/n)` and `q = o(n^(-1-4/((p+q)n)))` according to Table I. Mossel, Neeman and Sly describe the
  model as a related one. Not read.
- **Boppana** ([FOCS 1987](https://doi.org/10.1109/SFCS.1987.22), abstract): a spectral algorithm that
  finds the minimum bisection of almost all graphs in a class, with a proof that it is optimal. The
  condition is `p - q ≥ c √(p log n / n)`, for a constant `c` (Schuster and Liśkiewicz). Mossel, Neeman
  and Sly say that the proof was incomplete, without saying where.
  Schuster and Liśkiewicz ([ESA 2017](https://doi.org/10.4230/LIPIcs.ESA.2017.66),
  [arXiv:1701.01337](https://arxiv.org/abs/1701.01337), January 2017) state that the algorithm finds the
  planted bisection with high probability. They say that its proof has to be revised, to show that the
  largest eigenvalue is simple, and credit this observation to an unpublished manuscript of Blumofe;
  they do not write the revision out.
- **Dyer and Frieze** ([J. Algorithms 1989](https://doi.org/10.1016/0196-6774(89)90001-1)): for fixed
  `p > q`, the minimum bisection in expected time `O(n³)` (Mossel, Neeman and Sly).
- **Jerrum and Sorkin** ([Discrete Appl. Math. 1998](https://doi.org/10.1016/S0166-218X(97)00133-9)):
  the Metropolis algorithm, for `p - q = Ω(n^(-1/6+ε))` (Table I; Mossel, Neeman and Sly).
- **Condon and Karp**
  ([Random Struct. Algorithms 2001](https://doi.org/10.1002/1098-2418(200103)18:2%3C116::AID-RSA1001%3E3.0.CO;2-2),
  abstract): a linear time algorithm for equal groups, for `p - q ≥ n^(-1/2+ε)`.
- **Carson and Impagliazzo** (SODA 2001): hill climbing, with a condition worse than McSherry's by
  logarithmic factors. They also observe that the planted bisection is not the minimum one when
  `p = 1/2` and `p - q ≤ c √(log n / n)` for a small `c`, the only necessary condition that Mossel, Neeman
  and Sly knew of. Not read; both points are from their account.
- **McSherry** ([FOCS 2001](https://doi.org/10.1109/SFCS.2001.959929)): a spectral algorithm for
  planted partitions. For the planted multisection with `k` parts, Corollary 1 gives recovery with
  probability `1 - δ` when `(p - q)/p > c √(log(n/δ)/(p n))`, for a constant `c` that is not given.
- **Feige and Kilian** ([J. Comput. Syst. Sci. 2001](https://doi.org/10.1006/jcss.2001.1773)): a
  semidefinite program that recovers the bisection under Boppana's condition, also after a monotone
  adversary has added edges inside the communities and removed edges across (Schuster and
  Liśkiewicz). Hajek, Wu and Xu (below) identify it with the program they study, of which the paper's
  program (17) is a penalized version. The paper does not cite this work. It is an earlier recovery
  guarantee for a semidefinite program in the regime of the paper, up to a constant; the explicit
  constant is what Theorem 3 adds. Not read.
- **Vu** ([Combin. Probab. Comput. 2018](https://doi.org/10.1017/S0963548317000463),
  [arXiv:1404.3918](https://arxiv.org/abs/1404.3918), April 2014): a simpler spectral algorithm, which
  allows edge variances down to `C log n / n`, for a constant `C` that is not given. The paper cites it as
  a simplification and extension of McSherry's.
- **Chen and Xu** ([J. Mach. Learn. Res. 2016](https://jmlr.org/papers/v17/14-330.html),
  [arXiv:1402.1267](https://arxiv.org/abs/1402.1267), February 2014): conditions for recovery by maximum
  likelihood, with an impossibility result that matches them up to constant factors, and stronger
  conditions for a convex relaxation, with a number of clusters that may grow. The paper does not cite it.

The comparison in Section III of the paper, `(α - β)² > 64(α + β)` for McSherry, is not in the source
as printed. McSherry's corollary has an unspecified constant, and it assumes an entry of variance at
least `(log n)⁶/n`, which excludes `p = α log n / n`. Abbe's survey (below) likewise gives McSherry's
algorithm polylogarithmic degrees, and Vu's logarithmic ones. Mossel, Neeman and Sly, on the other
hand, say that McSherry's condition allows `p` and `q` of order `log n / n`. The condition
`(α - β)² > 72(α + β)` for Boppana was not checked against his text. In the sources read, the conditions
that cover the regime of the paper have no explicit constant, and Theorem 3 has one (see also E3).

Partial recovery with an accuracy that tends to `1` with the degree was available before the paper, up
to the points of E10 (balanced labels, a balanced partition):

- Coja-Oghlan ([Combin. Probab. Comput. 2010](https://doi.org/10.1017/S0963548309990514), abstract), in
  the form that Chin, Rao and Vu (below) give: for every `γ` there are constants `C` and `d₀` such
  that a partition with a fraction `γ` of errors is found in polynomial time when `a, b > d₀` and
  `(a - b)² > C (a + b) log(a + b)`, for edge probabilities `a/n` and `b/n`.
- Mossel, Neeman and Sly, *Belief propagation, robust reconstruction and optimal recovery of block
  models* ([Ann. Appl. Probab. 2016](https://doi.org/10.1214/15-AAP1145),
  [arXiv:1309.1380](https://arxiv.org/abs/1309.1380), September 2013), Theorem 2.9: a polynomial time
  algorithm with the best possible accuracy, up to any `ε > 0`, when `(a - b)² ≥ C (a + b)`.

The strategy of the proof, a first guess from part of the edges and a local correction from the rest,
is also older: Abbe and Sandon (below) trace it to Dyer and Frieze (1989) and to Alon and Kahale
(1994). The results from earlier work that the paper's proofs use are in Section 2.

The paper adds the exact constant, in the regime `p = α log n / n`, `q = β log n / n`: an impossibility
result (Theorem 1) and a recovery result (Theorem 2) that meet at `f(α, β) = 1`, a polynomial time
algorithm for all `f(α, β) > 1` (Theorem 4), and an explicit condition for a semidefinite program
(Theorem 3). The search found no earlier work with the exact threshold.

### Concurrent work

- **Mossel, Neeman and Sly**, *Consistency thresholds for the planted bisection model*
  ([STOC 2015](https://doi.org/10.1145/2746539.2746603),
  [Electron. J. Probab. 2016](https://doi.org/10.1214/16-EJP4185),
  [arXiv:1407.1591](https://arxiv.org/abs/1407.1591), 7 July 2014; the paper's first version is of 13 May
  2014). The paper calls theirs the "fruit of a parallel research effort" (Section IV), and they call the
  paper's "an independent work" (abstract; also Section 2.4).
  - Their Theorem 2.5 holds for all sequences `p_n`, `q_n`, with `n` vertices in each community: exact
    recovery is possible if and only if `P(Y ≥ X) = o(1/n)`, for independent `X ~ Bin(n, max(p_n, q_n))` and
    `Y ~ Bin(n, min(p_n, q_n))`, the numbers of neighbours of a vertex in the two communities.
  - When `a_n` and `b_n` stay between positive constants, the condition is
    `(a_n + b_n - 2√(a_n b_n) - 1) log n + (1/2) log log n → ∞` (Proposition 2.8). For constants this contains
    Theorems 1 and 2 with `α, β > 0`. At `f(α, β) = 1` it says that recovery is possible, which the
    published paper asserts without proof (E2) and version 4 on arXiv does not mention.
  - Their algorithm runs in time almost linear in the number of edges and succeeds whenever recovery is
    possible, which gives the conclusion of Theorem 4 by another algorithm.
  - They do not study semidefinite programs, and have no counterpart of Theorem 3.
  - Their necessity proof had an error, found by van Waaij and repaired in an erratum (Section 7 of
    arXiv version 5, 2020). Exchanging two vertices that each have at least as many neighbours across
    as inside can increase the cut when the two are adjacent. The corrected lemma asks for strict
    inequalities or for vertices that are not adjacent. Lemma 1 of the paper makes the same exchange,
    with strict inequalities in its events, so the error does not affect it.
- **Amini and Levina** ([Ann. Statist. 2018](https://doi.org/10.1214/17-AOS1545),
  [arXiv:1406.5647](https://arxiv.org/abs/1406.5647), June 2014): a semidefinite program for `K` equal
  communities, with recovery when `(p̄ - q̄)² ≥ C (p̄ + K q̄) log n`, where `p̄` and `q̄` are the expected degrees
  to one community. The constant is not given, so the result compares with Theorem 3 only in order of
  magnitude. The first version does not mention the paper.

Works of Hajek, Wu and Xu, of Yun and Proutière, and of Abbe and Sandon also appeared within a year of
the paper's first version. They cite the paper and start from its threshold, so they are in the next
subsection.

### Since the paper

No erratum of the paper was found, and no later work that disputes one of its theorems. Corrections
to its statements appear in later works without a remark that anything is corrected.

The first open problem of Section VIII, whether the semidefinite program or a spectral algorithm
reaches the threshold, is solved for both:

- **Hajek, Wu and Xu** ([IEEE Trans. Inf. Theory 2016](https://doi.org/10.1109/TIT.2016.2546280),
  [arXiv:1412.6156](https://arxiv.org/abs/1412.6156), November 2014) prove that the semidefinite relaxation
  of maximum likelihood recovers the communities with probability `1 - n^(-Ω(1))` whenever `f(α, β) > 1`,
  and note that it withstands a monotone adversary. Their certificate is the one
  used here for Lemma 11 (E18).
- **Bandeira** ([Found. Comput. Math. 2018](https://doi.org/10.1007/s10208-016-9341-9),
  [arXiv:1504.03987](https://arxiv.org/abs/1504.03987), April 2015) proves the same for the paper's own
  program, from a sharp bound on the largest eigenvalue of random Laplacian matrices. He says that
  Hajek, Wu and Xu solved the problem independently,
  and attributes the factor two in the paper to the general matrix concentration inequalities.
- **Abbe, Fan, Wang and Zhong** ([Ann. Statist. 2020](https://doi.org/10.1214/19-AOS1854),
  [arXiv:1709.09565](https://arxiv.org/abs/1709.09565), September 2017) prove that the signs of the second
  eigenvector of the adjacency matrix recover the communities whenever `f(α, β) > 1` and `β > 0`, with
  no cleaning step.
- **Deng, Ling and Strohmer** ([J. Mach. Learn. Res. 2021](https://jmlr.org/papers/v22/20-391.html),
  [arXiv:2004.09780](https://arxiv.org/abs/2004.09780), April 2020, abstract) prove the same for spectral
  clustering with the graph Laplacian.
- **Yun and Proutière** ([arXiv:1412.7335](https://arxiv.org/abs/1412.7335), December 2014, preprint) claim
  the threshold for a spectral algorithm with a refinement step.
- **Schuster and Liśkiewicz** (above) prove that Boppana's algorithm and the program of Feige and Kilian
  compute the same bound. With the theorem of Hajek, Wu and Xu, Boppana's algorithm of 1987 reaches the
  threshold.

These algorithms are also direct, which Section VIII asks for.

The extension to other models, the last of the open problems, has been carried out for several of
them:

- **Abbe and Sandon** ([FOCS 2015](https://doi.org/10.1109/FOCS.2015.47),
  [arXiv:1503.00609](https://arxiv.org/abs/1503.00609), March 2015) give the threshold for any fixed number
  of communities of linear size and general edge probabilities, through a divergence that extends
  `f(α, β)`, with an algorithm of almost linear time. Overlapping communities are a corollary.
- **Yun and Proutière** (NeurIPS 2016, [arXiv:1510.05956](https://arxiv.org/abs/1510.05956),
  October 2015) give the threshold with labelled edges, for finitely many labels. Jog and Loh
  ([arXiv:1509.06418](https://arxiv.org/abs/1509.06418), September 2015), whom they cite, give it for
  balanced communities with one distribution of labels inside and one across, for maximum likelihood.
- **Hajek, Wu and Xu**, *Extensions*
  ([IEEE Trans. Inf. Theory 2016](https://doi.org/10.1109/TIT.2016.2594812),
  [arXiv:1502.07738](https://arxiv.org/abs/1502.07738), February 2015): semidefinite programs reach the
  threshold for two unequal communities, for a fixed number of equal ones, and for the censored block
  model.
- **Agarwal, Bandeira, Koiliaris and Kolla**
  ([book chapter, 2017](https://doi.org/10.1007/978-3-319-69802-1_4),
  [arXiv:1507.02323](https://arxiv.org/abs/1507.02323), July 2015): the same for `k = o(log n)` equal
  communities. For `k` of order `log n`, which they leave open, Guo, Fang and Lu
  ([arXiv:2610.09303](https://arxiv.org/abs/2610.09303), October 2026, preprint, abstract) claim, for
  `k` proportional to the logarithm of the community size and away from critical cases, the boundary up
  to which the program is tight, and that the program followed by rounding and refinement recovers the
  communities above the threshold also where it is not tight.
- **Perry and Wein** ([SampTA 2017](https://doi.org/10.1109/SAMPTA.2017.8024399),
  [arXiv:1507.05605](https://arxiv.org/abs/1507.05605), July 2015): the same for a fixed number of unequal
  communities, with one probability inside and one across.
- **Gaudio and Prongpaophan** ([ISIT 2025](https://doi.org/10.1109/ISIT63088.2025.11195596),
  [arXiv:2506.18754](https://arxiv.org/abs/2506.18754), abstract) show that the program of Hajek, Wu and Xu
  can fail above the threshold when the two communities have different inner probabilities.

On error rates and almost exact recovery:

- Mossel, Neeman and Sly (above, Theorem 2.5 and Proposition 2.10) prove that a vanishing fraction of
  errors is possible if and only if `n (p - q)²/(p + q) → ∞`. They credit this characterization to earlier
  work of Yun and Proutière ([COLT 2014](https://proceedings.mlr.press/v35/yun14.html),
  [arXiv:1402.3072](https://arxiv.org/abs/1402.3072), February 2014).
- Zhang and Zhou ([Ann. Statist. 2016](https://doi.org/10.1214/15-AOS1428),
  [arXiv:1507.05313](https://arxiv.org/abs/1507.05313), July 2015) find the minimax rate of the fraction of
  errors, and read thresholds for exact recovery off it. Gao, Ma, Zhang and Zhou
  ([J. Mach. Learn. Res. 2017](https://jmlr.org/papers/v18/16-245.html),
  [arXiv:1505.03772](https://arxiv.org/abs/1505.03772), May 2015, abstract) attain the rate with a two-stage
  algorithm of the kind of Theorem 4.
- Fei and Chen ([IEEE Trans. Inf. Theory 2020](https://doi.org/10.1109/TIT.2020.2966438), abstract) prove
  that the semidefinite program has the optimal exponent of the error rate, also against a monotone
  adversary, with the exact recovery threshold as a corollary.

On the relation between detection and exact recovery, also raised in Section VIII, Montanari and Sen
([STOC 2016](https://doi.org/10.1145/2897518.2897548), [arXiv:1504.05910](https://arxiv.org/abs/1504.05910),
April 2015, abstract) prove that a semidefinite program detects the communities near the detection
threshold when the average degree is a large constant. No single algorithm that is proved to reach
both thresholds was found.

Later proofs that simplify or replace the paper's:

- **Tail estimates (E4, E8).** The direct Chernoff bound, which the paper says cannot give the exponent,
  has replaced Lemma 8 in several later proofs. Hajek, Wu and Xu (*Extensions*, Lemma 2) prove by it a
  bound with no error term, for sums of unequal lengths. Abbe, Fan, Wang and Zhong prove
  `P(∑ W_i - ∑ Z_i ≤ ε log n) ≤ n^(-(√a - √b)²/2 + ε log(a/b)/2)` for `n/2` terms of each kind, by Markov's
  inequality for the moment generating function (Lemma 8 of arXiv version 2). They call it a
  generalization of a similar lemma of the paper. The same computation gives Eq. (13). The first proofs
  that the semidefinite program reaches the threshold still use the paper's estimate: Hajek, Wu and Xu
  cite it for their Lemma 1, and Bandeira adapts the proof of Lemma 8.
- **Theorem 2.** Kleijn and van Waaij
  ([J. Statist. Plann. Inference 2023](https://doi.org/10.1016/j.jspi.2023.04.002),
  [arXiv:1810.09533](https://arxiv.org/abs/1810.09533), October 2018), Theorem 3.1 and Corollary 3.2: a union
  bound over the bisections, with the Hellinger affinity in place of Lemma 8, proves recovery by maximum
  likelihood. The argument is short, and covers sequences `a_n`, `b_n`, one of which may vanish. It does
  not include the threshold itself.
- **The first step of Theorem 4 (E10).** Chin, Rao and Vu
  ([COLT 2015](https://proceedings.mlr.press/v40/Chin15.html),
  [arXiv:1501.05021](https://arxiv.org/abs/1501.05021), January 2015), Theorem 1.3: a spectral algorithm finds
  a partition with a fraction `γ` of errors when `a > b > C₀` and `(a - b)² ≥ C₁ (a + b) log(1/γ)`. This is the
  guarantee that the paper attributes to Massoulié
  ([STOC 2014](https://doi.org/10.1145/2591796.2591857), [arXiv:1311.3085](https://arxiv.org/abs/1311.3085)),
  whose Theorem 1.1 gives only an overlap that converges to some `r > 0`; his Theorem 2.1 gives it for
  independent labels, without balance (E10). Abbe and Sandon run their first
  step on a graph whose average degree grows slowly, and do not use the paper's constant degree.

Abbe's survey, *Community detection and stochastic block models: recent developments*
([J. Mach. Learn. Res. 2018](https://jmlr.org/papers/v18/16-480.html),
[arXiv:1703.10146](https://arxiv.org/abs/1703.10146), March 2017), restates some of the claims examined in
Section 3:

- The threshold (Theorem 13; Theorem 3 of arXiv version 3) is credited to this paper and to Mossel,
  Neeman and Sly. Recovery at the threshold for `a, b > 0` is credited to the latter alone (E2).
- For `a = 0`, arXiv version 3 asks for `b > 2`, the correct form of the paper's "as long as `β > 0`" (E1).
- Lemma 6 is restated with the matrix `2 L_SBM + 11ᵀ + I_n` of the published paper (Theorem 26; Theorem 11 of
  arXiv version 3), so the counterexample of E9 applies to the survey too. Bandeira's condition is on
  the correct matrix.
- It says that the condition holds in the paper "off roughly by a factor of 2 for large degrees", a gap
  that Hajek, Wu and Xu and Bandeira close. It does not repeat the constant `31/3` (E3) or the statement
  on the accuracy of Massoulié's algorithm (E10).

### Formalizations

The search found no other formalization of the paper, in Lean or in another system, and none of the
impossibility result, of a semidefinite program that recovers communities exactly, or of a polynomial
time algorithm for exact recovery with logarithmic degrees and no assumption on a first guess. What it
found is in Lean 4. The README of *Formal Papers* says that its formalizations are generated autonomously
by AI systems and that mistakes are to be expected. The statements named here were read, and for the
works with none named, their documentation; the proofs were not checked. No title in Isabelle's Archive
of Formal Proofs is on these subjects.

Exact recovery in the stochastic block model:

- **[Formal Papers](https://github.com/google-deepmind/formal-papers)** (Google DeepMind, Apache 2.0,
  Lean 4.37.0 for the library and 4.36.0 for the papers; first committed on 5 and 6 December 2026). Its
  README says that some theorems of the library rest on axioms; the theorems named here do not,
  according to their metadata and sources.
  - [Kleijn and van Waaij, arXiv:1810.09533](https://github.com/google-deepmind/formal-papers-2018/tree/main/arxiv/1810.09533):
    every maximum likelihood estimator recovers the communities, of size `n` each, when
    `p_n = a_n log n / n` and `q_n = b_n log n / n` are `O(n^(-1/2))` and
    `(a_n + b_n - 2√(a_n b_n) - 1) log n → ∞` (`recoversExactly_of_isMAP`, `recoversExactly_pbmMLE`). For constant
    `a_n`, `b_n` this is Theorem 2 of the paper.
  - [Wang, Liu, Zhou and So, ICML 2021, arXiv:2106.05644](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2106.05644):
    for `K` equal communities with `√α - √β > √K` and `β > 0`, projected power iterations started close
    enough to the truth reach it (`thm_1`, `thm_2`), with a count of operations (`coro_time`). For `K = 2` the
    condition is that of the paper. The partial recovery is a hypothesis on the starting point.
  - Recovery by the posterior mode, under conditions that are not sharp, from two preprints of van Waaij
    and Kleijn: for two communities of unknown sizes
    ([arXiv:2105.08478](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2105.08478)),
    and for several communities
    ([arXiv:2005.01362](https://github.com/google-deepmind/formal-papers-2020/tree/main/arxiv/2005.01362)).
  - [Jha, Li and Barnett, arXiv:2507.15471](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2507.15471):
    recovery of `K` balanced communities for fixed probabilities `a > b`, when `K² log n / n → 0`, by an
    estimator that counts common neighbours (`commonNeighborEstimator_isConsistent`).
- **[cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/main/CslibFrontier/Algorithms/CommunityDetection)**
  (Apache 2.0, Lean 4.37.0; merged on 13 December 2026): exact recovery of two communities of any sizes for fixed
  `p > q`, by a Turing machine in polynomial time (`exists_recoverInput_ppt_tendsto_failure`) and by the
  leading eigenvector (`tendsto_searchProblem_recoverSpectral_failure`). Its documentation says that the
  bounds are not sharp thresholds and that sparse graphs need other estimates.

Partial recovery in the block model, with some of the results that the proofs cite taken as hypotheses:

- [pure-privacy-lean](https://github.com/sdeepaknarayanan/pure-privacy-lean) (Apache 2.0; December 2026):
  two communities, by a private algorithm in polynomial time that optimizes over the elliptope.
- [lean-sbm-optimal-rate](https://github.com/jingqiuding/lean-sbm-optimal-rate) (MIT; August 2026): a
  bound on the error of robust recovery in a balanced block model.

Results that the paper cites or that its formalization uses:

- **Lieb's concavity theorem and the matrix Bernstein inequality**, both of them in:
  - the library of [Formal Papers](https://github.com/google-deepmind/formal-papers), for real symmetric
    matrices (`matrix_bernstein_lambdaMax`);
  - cslib-frontier, for Hermitian matrices on finite probability spaces, with the one-sided bound of
    Tropp's Theorem 1.4 (`matrix_bernstein_tail`);
  - [QICLean](https://github.com/LionSR/QICLean) (Apache 2.0, Lean 4.37.0-rc2), for Hermitian and
    rectangular matrices;
  - [StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib) (Apache 2.0, Lean 4.35.0) and
    [lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory) (Apache 2.0,
    Lean 4.32.0), with the bound on the norm;
  - [LearningTheoryFormalizations](https://github.com/BuxinSu/LearningTheoryFormalizations) (no licence
    given, Lean 4.31.0), which has the results of Tropp's monograph.

  The README of lean4-matrix-concentration lists these and others.
- **The spectral norm of a sparse random graph**, `‖A - E A‖ = O(√d)` for expected degree
  `d ≥ c log n`: in Formal Papers, for independent entries with means at most `d/n`
  (`measureReal_spectralNorm_sub_expected_gt_le`), and in
  [lean4-power-of-few](https://github.com/vltanh/lean4-power-of-few) (Apache 2.0, October 2026), for
  `G(n, p)`, by the maintainer of this repository.
- **NP-completeness.** Minimum bisection: in Formal Papers, for simple graphs
  ([`PaperLib.Complexity.MinBisection_npComplete`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/SimpleMinBisection.lean))
  and for cubic graphs. Minimum cut into bounded sets: in
  [pnp-lean](https://github.com/Larim133612/pnp-lean) (November 2026). Maximum cut in simple graphs: in Formal Papers (`maxCutLanguage_isNPComplete`) and in
  cslib-frontier (`SimpleMaxCut_npComplete`).
- **Semidefinite programs in polynomial time.** [sos-lean](https://github.com/raresbuhai/sos-lean)
  (Apache 2.0, Lean 4.37.0; November 2026) proves that a multitape Turing machine solves the
  sum-of-squares relaxations of a fixed degree to any precision, in time polynomial in the lengths of
  the problem and of the precision (`SoS.Solver.exists_solver`). Program (17) is a relaxation of degree
  `2`. The solution returned satisfies the constraints up to the precision, where that of
  lean4-complexity satisfies them exactly. Formal Papers has complexity bounds of
  interior point methods for linear and quadratic programs and a polynomial time ellipsoid method for
  linear programs. [numlib-auto](https://github.com/bridgekat/numlib-auto) (Apache 2.0, Lean 4.37.0, generated
  by a language model) has the central path, the Newton directions and the logarithmic potentials of a
  semidefinite program, without a bound on the number of steps.

This formalization uses cslib-frontier for its library on computation in polynomial time, at a commit
that does not have the files on the block model. The proof of the bound on the spectral norm in
lean4-matrix-concentration is adapted from lean4-power-of-few. Nothing else listed here is used.

## 11. What's next

### Open directions

The open problems of the paper's Section VIII, and what is known since:

- **The semidefinite program, or a spectral algorithm, down to the threshold.** Solved for both. The
  program: Hajek, Wu and Xu (2016) and Bandeira (2018), proved here
  ([`sdpEstimator_recovery_of_threshold`](../../Abbe2016/PolynomialTime/Theorem3.lean#L133)). The signs of the second eigenvector of the adjacency matrix:
  Abbe, Fan, Wang and Zhong (2020), Theorem 3.2, for `β > 0`. Both are also direct algorithms, which
  the paper asks for. The second result is not formalized. It needs a bound
  on the entries of the eigenvector, not only on its norm; the spectral norm of the noise, which its
  proof starts from, is in lean4-matrix-concentration.
- **Detection algorithms for recovery.** The paper asks whether an algorithm that reaches the
  detection threshold can serve to reach the recovery threshold, "and vice versa". For the first,
  Theorem 4 needs only a balanced partition whose accuracy tends to `1` with the degree. The algorithm
  of Massoulié (2014) has this accuracy, by his Theorem 2.1 (iii). Mossel, Neeman and Sly
  (arXiv:1309.1380, Theorem 2.12) obtain it from any algorithm that does better than a random guess,
  used as a black box. Both are for independent labels (E10); what is left is to pass to balanced
  labels and to balance the partition. No answer to the converse was found.
- **Other models: several communities, overlapping communities, labelled edges.** For a fixed number of
  communities, overlapping ones included, Abbe and Sandon (2015) give the threshold and an efficient
  algorithm that reaches it. For labelled edges, Jog and Loh (2015) give the threshold for maximum
  likelihood, and Yun and Proutière (2016) for more general models, with an algorithm. None of this is
  formalized.

Extensions that the paper does not treat:

- **An explicit bound for every `n`.** Chernoff's bound holds for every `n`, so the union bound of
  Section VI has a finite form: for all edge probabilities `p`, `q`, the probability that maximum
  likelihood fails, ties counted as failures, is at most
  `∑_{1 ≤ k ≤ n/4} C(n/2, k)² (√(pq) + √((1 - p)(1 - q)))^{4k(n/2 - k)}`. Kleijn and van Waaij have this sum
  as a bound on the posterior mass of the other partitions, in Lean too (Section 10). For `n ≥ 4`
  and `p ≥ q`, a single exchange gives the lower bound `P(Bin(n - 2, q) ≥ Bin(n - 2, p))`, for independent
  variables. A lower bound of the order of the first term of the sum needs a second moment argument
  over the exchanges.
- **The precision that the semidefinite program needs.** The estimator of Theorem 3 solves the program
  to an additive error with polynomially many digits (E5). By the argument of
  [`samePartition_sdpEstimator`](../../Abbe2016/PolynomialTime/Sdp.lean#L316), an additive error below `λ₂(2 L_SBM + 11ᵀ)/n` is enough, and by the proof
  of [`sharp_certificate`](../../Abbe2016/SDP/SharpCertificate.lean#L534) this eigenvalue is at least `c log n` with high probability, for some `c > 0`,
  whenever `f(α, β) > 1`. So an error of order `log n / n`, with `O(log n)` digits, is enough. This form is
  not stated in Lean.
- **Denser graphs, and `p < q`.** The paper takes `p = α log n / n`, and `α > β` "to simplify the
  writing". For `α < β`, maximum likelihood is the maximum bisection, and the threshold is the same,
  since `f` is symmetric. Mossel, Neeman and Sly (2016, Theorem 2.5) have the condition for all sequences
  `p_n`, `q_n`, in either order, with an algorithm, and Hajek, Wu and Xu (2016) treat the semidefinite
  program for `α < β` as well. In Lean, of the case `α < β`, only `α = 0` is treated (E1).

### Simpler proofs

- **Theorem 2, without the tail estimates of Appendix A.** The paper bounds the probability of each
  exchange by Lemma 8, which rests on Lemma 7, Stirling-type bounds and Bernstein's inequality.
  Chernoff's bound with `e^t = √(p/q)` gives Eq. (13) in three lines, for every `n` (for `β = 0` the
  probability is at most `(1 - p)^M ≤ e^{-pM}`, with `M` terms of each kind), and the paper's union
  bound, Eqs. (14) and (15), does the rest. Eqs. (13) and (14) are proved this way in Lean
  ([`eq13`](../../Abbe2016/Tail/Lemma8.lean#L427), [`eq14`](../../Abbe2016/UpperBound/Theorem2.lean#L570)). The lower bound of Theorem 1 and that of Eq. (27) would still need
  Lemma 7.
- **Theorem 4, without Lemma 9.** Let `s = √(α/β)`, and let a fraction `δ` of each community be
  wrongly labelled after the partial recovery. For a given vertex, Markov's inequality for `s` to the
  power of the difference between the numbers of its neighbours labelled in the other community and
  in its own bounds the probability of a wrong final label by
  `exp(-(log n)((1 - δ) f(α, β) - (δ/2)(α(s - 1) - β(1 - 1/s))))`, up to a constant factor for the
  vertices joined to it in `H₁`. The exponent tends to `f(α, β) > 1` as `δ → 0`, and a union bound over
  the vertices ends the proof. The function `γ(δ)`, the split of the event in two, and Lemmas 7 and 8
  are not needed. For `β = 0` the same bound with `s = 1/√δ` works. Checked on paper, and
  numerically against the exact tails.
- **Lemma 12, without matrices.** `Γ^1` is a sum `X` of independent centred variables times the
  projection onto the line of `1`, so its largest eigenvalue is `max(X, 0)`. Chebyshev's inequality or
  the scalar Bernstein inequality bounds it. Checked on paper.
- **Lemma 13, the variance.** `Δ⁻_{ij} = -(e_i + e_j)(e_i + e_j)ᵀ` has rank one, so
  `(P Δ⁻_{ij} P)² = -(2 - 4/n) P Δ⁻_{ij} P`, an identity where the paper has a bound. Checked on paper.
- **Lemma 3.** The inequality `1 - x ≤ e^{-x}` replaces the limit of `(1 - ρ(n))^{n/γ(n)}` (E7). This is
  the proof of [`lemma3`](../../Abbe2016/LowerBound/Events.lean#L735).
- **Theorem 3, down to the threshold.** The dual certificate of Hajek, Wu and Xu (Section 10) gives
  condition (21) for all `f(α, β) > 1` from the degrees of the vertices and one bound on the spectral
  norm of the centred adjacency matrix. With Lemma 6 it proves more than Theorem 3, without Lemmas 11 to
  13 and without the matrix Bernstein inequality. In Lean: [`sharp_certificate`](../../Abbe2016/SDP/SharpCertificate.lean#L534) and
  [`sdpEstimator_recovery_of_threshold`](../../Abbe2016/PolynomialTime/Theorem3.lean#L133).

### The formalization

- **The random graph `H₁`.** The polynomial-time form of Theorem 4 takes `H₁` as an input. A machine
  that draws its own random bits, with edge probabilities rounded to finitely many digits, would
  make it a statement on randomized algorithms. cslib-frontier has the notion for it, functions
  computed in polynomial time with random bits (`IsPPTOn`).
- **Communities of other sizes and numbers.** The model is stated for two communities of size `n/2`.
  The threshold of Abbe and Sandon for a fixed number of communities (Section 10) needs a tail
  estimate for vectors of Poisson variables in place of Lemma 7. The union bounds and the two-stage
  algorithm would carry over.
- **For Mathlib.** [`Abbe2016/Basic/Binomial.lean`](../../Abbe2016/Basic/Binomial.lean) has bounds on
  binomial coefficients and factorials for `Mathlib/Combinatorics/` and
  `Mathlib/Analysis/SpecialFunctions/`, and
  [`Abbe2016/Basic/Matrix.lean`](../../Abbe2016/Basic/Matrix.lean) lemmas on the largest eigenvalue of
  a symmetric matrix and on traces of products of positive semidefinite matrices for
  `Mathlib/Analysis/Matrix/`. They depend only on Mathlib.
- **For other formalizations.** `External/` has the connectivity threshold of `G(N, p)`, the scalar
  Bernstein inequality with a one-sided bound, and the multiplicative Chernoff bound for binomial
  variables. The package lean4-matrix-concentration has Lieb's theorem, the matrix Laplace
  transform method and the spectral norm of sparse random graphs, which later papers on the block
  model use.
