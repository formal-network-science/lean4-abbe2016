module

public import Abbe2016.Tail.Lemma7

/-! # Lemma 4: the lower bound on `T(n/2, p, q, log n / log log n)`

Stated in Section V and proved in Appendix A, from Eq. (30) of Lemma 7 with `m = n/2` and
`ε = 1/log log n`. The theorem takes `n = 2m`, and states the bound on `-log T` as a bound on `T`,
which says the same for `T > 0`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- **Lemma 4** (`lemma-conv`): for `α > β > 0`,
`-log T(n/2, α log n / n, β log n / n, log n / log log n) ≤ f(α, β) log n + o(log n)`. -/
theorem lemma4 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      exp (-((thresholdF α β + η) * log (2 * m))) ≤
        tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (log (2 * m) / log (log (2 * m))) := by
  sorry

/-- **Eq. (44)** (`eq:44`): `T(n/2, p, q, δ)` is at least the probability that `∑ (Z_i - W_i)`
equals the integer `δ`. -/
theorem eq44 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m δ : ℕ) :
    ∑ k ∈ range (m - δ + 1), binPMF m p k * binPMF m q (k + δ) ≤ tailT m p q δ := by
  sorry

end Abbe2016
