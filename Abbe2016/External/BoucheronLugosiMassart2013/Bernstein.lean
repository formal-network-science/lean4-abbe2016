module

public import Mathlib

/-! # Bernstein's inequality

The proofs of Lemmas 8 and 9 apply "Bernstein's inequality" without a reference, in its classical
form for bounded summands: for independent centred real random variables `X_1, …, X_N` with
`X_i ≤ b` almost surely and `∑ E X_i² ≤ v`, and every `t ≥ 0`,
`P(∑ X_i ≥ t) ≤ exp(-(t²/2) / (v + b t/3))`.

The form stated here is that of S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities:
A Nonasymptotic Theory of Independence*, Oxford University Press (2013), Corollary 2.11 (from
Theorem 2.10), <https://doi.org/10.1093/acprof:oso/9780199535255.001.0001>. -/

@[expose] public section

namespace External.BoucheronLugosiMassart2013

open MeasureTheory ProbabilityTheory Finset Real

/-- **Bernstein's inequality** (Boucheron, Lugosi, Massart 2013, Corollary 2.11): for independent
centred real random variables bounded above by `b`, with `∑ E X_i² ≤ v`,
`P(∑ X_i ≥ t) ≤ exp(-(t²/2) / (v + b t/3))`. -/
theorem bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (X : Fin N → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    {b v : ℝ} (hb : 0 ≤ b) (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ 2) μ) (hcent : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hv : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, X i ω} ≤ exp (-(t ^ 2 / 2) / (v + b * t / 3)) := by
  sorry

end External.BoucheronLugosiMassart2013
