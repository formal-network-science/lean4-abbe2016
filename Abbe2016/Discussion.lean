module

public import Abbe2016.UpperBound.Theorem2

/-! # The claims of Sections III and V about the model

- maximum a posteriori decoding maximises the probability of recovering the partition, and with
  the uniform prior it is maximum likelihood, so every estimator fails at least half as often as
  maximum likelihood does (`sbmProb_not_samePartition_ge`);
- the cases `α = 0` and `β = 0`: below `(α + β)/2 = 1` maximum likelihood fails with high
  probability; above, the communities (for `β = 0`) and the bipartite graph (for `α = 0`) are
  connected, and maximum likelihood succeeds;
- recovery is possible at the threshold `f(α, β) = 1` when `α, β > 0`, which the paper states
  without proof (Section III).

Section III says that for `α = 0` "connectivity is ensured as long as `β > 0`", where the
bipartite Erdős–Rényi graph with `q = β log n / n` has isolated vertices with high probability for
`β < 2`; the parallel sentence for `β = 0` says `α > 2`, and `β > 2` is formalized
(`alpha_zero_recovery`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- **Maximum a posteriori decoding is optimal** (`rt:map-optimal`, Section III): every estimator
of the partition fails with probability at least half the probability that maximum likelihood
fails. -/
theorem sbmProb_not_samePartition_ge (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (est : SimpleGraph (Fin n) → Fin n → Bool) :
    sbmProb n p q (MLFails p q) / 2 ≤ sbmProb n p q (fun σ G => ¬ SamePartition σ (est G)) := by
  sorry

/-- For `β = 0` and `α > 2`, each community is connected with high probability
(`rt:beta0-connected`, Section III, from Erdős and Rényi). -/
theorem beta_zero_connected {α : ℝ} (hα : 2 < α) :
    Tendsto (fun m => stdProb α 0 m fun G =>
        (G.induce (commA m : Set (Fin (2 * m)))).Connected ∧
          (G.induce (commB m : Set (Fin (2 * m)))).Connected) atTop (𝓝 1) := by
  sorry

/-- For `β = 0` and `0 ≤ α < 2`, maximum likelihood fails with high probability
(`rt:zero-prohibits`, Section III). -/
theorem beta_zero_failure {α : ℝ} (hα : 0 ≤ α) (hα2 : α < 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb 0 (2 * m)))) atTop (𝓝 1) := by
  sorry

/-- For `α = 0` and `0 ≤ β < 2`, maximum likelihood fails with high probability
(`rt:zero-prohibits`, Section III). -/
theorem alpha_zero_failure {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β < 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb 0 (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb 0 (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 1) := by
  sorry

/-- For `α = 0` and `β > 2`, the bipartite graph is connected and maximum likelihood recovers the
communities with high probability (`rt:alpha0-bipartite`, Section III, with `β > 2` for the
printed `β > 0`). -/
theorem alpha_zero_recovery {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb 0 (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb 0 (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 0) := by
  sorry

/-- "For `α, β > 0`, recovery is still possible at the threshold" (`rt:threshold-possible`,
Section III, stated without proof): for `α > β > 0` with `f(α, β) = 1`, maximum likelihood
recovers the communities with high probability. -/
theorem recovery_at_threshold {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (h : thresholdF α β = 1) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 0) := by
  sorry

/-- "For `β = 0`, one needs `α > 2` in order to recover the clusters" (`rt:beta0-needs-2`,
Section III): at `α = 2` and `β = 0`, maximum likelihood fails with probability bounded away from
zero for `n` large. -/
theorem beta_zero_at_two :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      c ≤ sbmProb (2 * m) (edgeProb 2 (2 * m)) (edgeProb 0 (2 * m))
        (MLFails (edgeProb 2 (2 * m)) (edgeProb 0 (2 * m))) := by
  sorry

/-- The connectivity threshold of the model (`rt:connectivity-threshold`, Section III: "`(α + β)/2 >
1` is the requirement for the connectivity threshold (which is necessary)"): below it the graph has
an isolated vertex with high probability, above it the graph is connected with high probability. -/
theorem connectivity_threshold {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((α + β) / 2 < 1 → Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m))
        (edgeProb β (2 * m)) fun _ G => ∃ v, ∀ u, ¬ G.Adj v u) atTop (𝓝 1)) ∧
      (1 < (α + β) / 2 → Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m))
        (edgeProb β (2 * m)) fun _ G => G.Connected) atTop (𝓝 1)) := by
  sorry

/-- "When `p = q`, it is clearly impossible to recover the communities" (`rt:p-eq-q`, Section I):
every estimator recovers the partition with probability at most `2 / C(n, n/2)`. -/
theorem p_eq_q_impossible (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (est : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool) :
    sbmProb (2 * m) p p (fun σ G => SamePartition σ (est G)) ≤
      2 / #(balancedLabellings (2 * m)) := by
  sorry

/-- "In this regime, exact recovery is not possible, since the graph is, with high probability, not
connected" (`rt:sparse-impossible`, Section I): for `p = a/n` and `q = b/n`, maximum likelihood fails
with high probability. -/
theorem sparse_impossible {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (min 1 (a / (2 * m))) (min 1 (b / (2 * m)))
        (MLFails (min 1 (a / (2 * m))) (min 1 (b / (2 * m))))) atTop (𝓝 1) := by
  sorry

end Abbe2016
