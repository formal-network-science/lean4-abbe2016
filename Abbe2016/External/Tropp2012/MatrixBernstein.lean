module

public import Mathlib

/-! # Tropp (2012): the matrix Bernstein inequality

J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of Computational
Mathematics 12(4), 389–434 (2012), <https://doi.org/10.1007/s10208-011-9099-z>, Theorem 1.4, the
paper's Theorem 5 (its reference [36]): for a finite sequence `X_k` of independent random
self-adjoint matrices of dimension `d` with `E X_k = 0` and `λ_max(X_k) ≤ R` almost surely, and
every `t ≥ 0`,
`P(λ_max(∑_k X_k) ≥ t) ≤ d · exp(-(t²/2) / (σ² + R t/3))`, where `σ² = ‖∑_k E X_k²‖`.

The paper uses it for real symmetric matrices (Lemmas 12 and 13), the form stated here. The
expectations are taken entrywise, of integrable entries (the existence of `E X_k` and of `E X_k²`,
which Tropp's statement presumes), `λ_max` is the largest eigenvalue (`lambdaMax`, the supremum of
the real spectrum), and `‖·‖` the spectral norm. -/

@[expose] public section

namespace External.Tropp2012

open MeasureTheory ProbabilityTheory Matrix Finset Real

/-- The largest eigenvalue of a real square matrix: the supremum of its real spectrum (`0` when
the spectrum is empty, which does not happen for a symmetric matrix). -/
noncomputable def lambdaMax {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup (spectrum ℝ A)

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 5** (`theorem:MatrixBernstein`; Tropp 2012, Theorem 1.4): the matrix Bernstein
inequality, for independent random real symmetric matrices of dimension `d`. -/
theorem matrixBernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d N : ℕ} (hd : 0 < d) (X : Fin N → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X μ) (hsymm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i j ∂μ = 0) {R : ℝ}
    (hR : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      d * exp (-(t ^ 2 / 2) /
        (‖Matrix.of fun i j => ∑ k, ∫ ω, (X k ω * X k ω) i j ∂μ‖ + R * t / 3)) := by
  sorry

end External.Tropp2012
