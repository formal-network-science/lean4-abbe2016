module

public import Mathlib

/-! # The multiplicative Chernoff bound

The proofs of Lemmas 9, 10 and 14 apply "the multiplicative Chernoff bound" without a reference:
for a sum `X` of independent Bernoulli variables with mean `μ`, and every `t > 1`,
`P(X ≥ t μ) ≤ (e^{t - 1} / t^t)^μ`. The paper applies it to sums of identically distributed
Bernoulli variables, that is to the binomial distribution, the form stated here.

M. Mitzenmacher, E. Upfal, *Probability and Computing: Randomized Algorithms and Probabilistic
Analysis*, Cambridge University Press (2005), Theorem 4.4 (1), with `t = 1 + δ`,
<https://doi.org/10.1017/CBO9780511813603>. -/

@[expose] public section

namespace External.MitzenmacherUpfal2005

open MeasureTheory ProbabilityTheory Real unitInterval

/-- **The multiplicative Chernoff bound** (Mitzenmacher, Upfal 2005, Theorem 4.4 (1)) for the
binomial distribution `Bin(N, p)`, of mean `μ = N p`: for `t > 1`,
`P(X ≥ t μ) ≤ (e^{t - 1} / t^t)^μ`. -/
theorem chernoff_binomial (N : ℕ) (p : I) {t : ℝ} (ht : 1 < t) :
    (binomial N p).real {k : ℕ | t * (N * (p : ℝ)) ≤ k} ≤
      (exp (t - 1) / t ^ t) ^ (N * (p : ℝ)) := by
  sorry

end External.MitzenmacherUpfal2005
