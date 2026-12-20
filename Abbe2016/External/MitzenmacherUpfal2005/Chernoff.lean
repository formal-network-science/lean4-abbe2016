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
`P(X ≥ t μ) ≤ (e^{t - 1} / t^t)^μ`.

Proof: Markov's inequality on `e^{s X}` (Chernoff's bound), with the moment generating function
`E e^{s X} = (1 - p + p e^s)^N ≤ exp(N p (e^s - 1))`, at `s = log t`. -/
theorem chernoff_binomial (N : ℕ) (p : I) {t : ℝ} (ht : 1 < t) :
    (binomial N p).real {k : ℕ | t * (N * (p : ℝ)) ≤ k} ≤
      (exp (t - 1) / t ^ t) ^ (N * (p : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 ≤ log t := log_nonneg ht.le
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  -- Markov's inequality on `e^{s X}`, `s = log t`
  have hmarkov := measure_ge_le_exp_mul_mgf (X := fun k : ℕ => (k : ℝ)) (μ := binomial N p)
    (t * (N * (p : ℝ))) hs (integrable_binomial _)
  -- the moment generating function of `Bin(N, p)` at `s = log t` is `(1 - p + p t)^N`
  have hmgf : mgf (fun k : ℕ => (k : ℝ)) (binomial N p) (log t) = (p * t + (1 - p)) ^ N := by
    rw [mgf, integral_binomial, add_pow, ← Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, ← rpow_def_of_pos ht0, rpow_natCast]
    ring
  -- `1 - p + p t ≤ exp(p (t - 1))`
  have hbase : (p : ℝ) * t + (1 - p) ≤ exp (p * (t - 1)) := by
    have := add_one_le_exp (p * (t - 1))
    linarith
  have hbase0 : 0 ≤ (p : ℝ) * t + (1 - p) := by nlinarith
  have hpow : ((p : ℝ) * t + (1 - p)) ^ N ≤ exp (N * (p * (t - 1))) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ hbase0 hbase N
  have hrhs : (exp (t - 1) / t ^ t) ^ (N * (p : ℝ)) =
      exp (-log t * (t * (N * p))) * exp (N * (p * (t - 1))) := by
    rw [rpow_def_of_pos (by positivity), log_div (exp_pos _).ne' (rpow_pos_of_pos ht0 t).ne',
      log_exp, log_rpow ht0, ← exp_add]
    ring_nf
  rw [hrhs]
  calc (binomial N p).real {k : ℕ | t * (N * (p : ℝ)) ≤ k}
      ≤ exp (-log t * (t * (N * p))) * mgf (fun k : ℕ => (k : ℝ)) (binomial N p) (log t) :=
        hmarkov
    _ ≤ exp (-log t * (t * (N * p))) * exp (N * (p * (t - 1))) := by
        rw [hmgf]
        exact mul_le_mul_of_nonneg_left hpow (exp_pos _).le

end External.MitzenmacherUpfal2005
