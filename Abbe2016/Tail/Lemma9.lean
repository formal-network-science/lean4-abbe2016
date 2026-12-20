module

public import Abbe2016.Tail.Lemma8

/-! # Lemma 9: the probability that a vertex is mislabelled after the local improvement

The probability of Eq. (23) for four independent binomial sums, `P(Z + W ≥ W' + Z')`
(`tail4`), with the lengths of the paper: `(1 - δ) n/2` and `δ n/2` on the left,
`(1 - δ) n/2 - 2Cn/log n` and `δ n/2 - 2Cn/log n` on the right, where `δ = δ(C)`. The lengths on
the left are rounded so that they add up to `n/2`, `⌈(1 - δ) n/2⌉` and `⌊δ n/2⌋`, and those on the
right down.

As printed, Lemma 9 bounds this probability by `n^{-(g(α, β, δ) + o(1))} + n^{-(1 + Ω(1))}` with
the `g` of Eq. (28), an exponent near `2 f(α, β)`. Its proof and its use in Eq. (24) give the
exponent `g(α, β, -γδ)` with the `g` of the proof of Theorem 4 (`gFun4`), near `f(α, β)`: an
obvious misprint, corrected here. `γ = 1/(δ √(log(1/δ)))`, so `γδ = 1/√(log(1/δ))`. The constant
`Ω(1)` depends on `δ`, and the bound holds for `δ` small enough (the last step of the proof). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `P(∑_{i ≤ a} Z_i + ∑_{i ≤ b} W_i ≥ ∑_{i ≤ c} W'_i + ∑_{i ≤ d} Z'_i)` with independent
`W_i, W'_i ∼ Bernoulli(p)` and `Z_i, Z'_i ∼ Bernoulli(q)`, as a sum over the values of the four
binomial sums. -/
noncomputable def tail4 (a b c d : ℕ) (p q : ℝ) : ℝ :=
  ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), ∑ l ∈ range (d + 1),
    if k + l ≤ i + j then binPMF a q i * binPMF b p j * binPMF c p k * binPMF d q l else 0

/-- `γ = 1/(δ √(log(1/δ)))`, the constant of the proof of Theorem 4. -/
noncomputable def gammaC (δ : ℝ) : ℝ := 1 / (δ * √(log (1 / δ)))

/-- **Lemma 9** (`failupperbound`), with the exponent of its proof and of Eq. (24): for `δ` small
enough and every `C > 0`, the probability of Eq. (23) is at most
`n^{-(g(α, β, -γδ) + o(1))} + n^{-(1 + Ω(1))}`, where `g` is the function of the proof of
Theorem 4. -/
theorem lemma9 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∀ C : ℝ, 0 < C → ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ m : ℕ in atTop,
      tail4 ⌈(1 - δ) * m⌉₊ ⌊δ * m⌋₊ ⌊(1 - δ) * m - 2 * C * (2 * m) / log (2 * m)⌋₊
          ⌊δ * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) ≤
        (2 * m : ℝ) ^ (-(gFun4 α β (-(gammaC δ * δ)) - η)) + (2 * m : ℝ) ^ (-(1 + κ)) := by
  sorry

end Abbe2016
