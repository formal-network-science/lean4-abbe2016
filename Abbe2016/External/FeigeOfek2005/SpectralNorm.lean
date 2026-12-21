module

public import Mathlib
public import MatrixConcentration.FeigeOfek.Theorem

/-! # Feige and Ofek (2005): the spectral norm of a sparse random graph

U. Feige, E. Ofek, *Spectral techniques applied to sparse random graphs*, Random Structures &
Algorithms 27(2), 251–275 (2005), <https://doi.org/10.1002/rsa.20089>, in the form of P. Chin,
A. Rao, V. Vu, *Stochastic block model and community detection in sparse graphs: a spectral
algorithm with optimal rate of recovery*, COLT 2015, <https://arxiv.org/abs/1501.05021>: for a
random graph with independent edges of probabilities at most `d / n`, the centred adjacency matrix
restricted to a set of vertices of bounded degree has spectral norm `O(√d)`.

It is proved from the theorem of the package lean4-matrix-concentration
(`MatrixConcentration.feigeOfek`), whose proof is Feige and Ofek's, as Chin, Rao and Vu give it:
light and heavy couples, a net of the unit ball, and the discrepancy property. -/

@[expose] public section

namespace External.FeigeOfek2005

open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped Matrix.Norms.L2Operator

open Classical in
/-- **Feige and Ofek's theorem**, for independent edges with probabilities at most `d / n`: for
every `r, K > 0` there is `C` such that, with probability at least `1 - n ^ (-r)`, every set `S` of
vertices whose degrees inside `S` are at most `K d` satisfies `‖(A - E A)_S‖ ≤ C √d`, where `A` is
the adjacency matrix and `M_S` is `M` with the rows and columns outside `S` replaced by zero. -/
theorem opNorm_restrict_sub_le {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (d : ℝ), 2 ≤ n → 1 ≤ d →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Matrix (Fin n) (Fin n) ℝ), Measurable A → (∀ ω, (A ω).IsSymm) →
        (∀ ω i, A ω i i = 0) → (∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) →
        iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => A ω e.1.1 e.1.2) μ →
        (∀ i j, μ.real {ω | A ω i j = 1} ≤ d / n) →
        1 - (n : ℝ) ^ (-r) ≤ μ.real {ω | ∀ S : Finset (Fin n),
          (∀ i ∈ S, ∑ j ∈ S, A ω i j ≤ K * d) →
            ‖Matrix.of fun i j => if i ∈ S ∧ j ∈ S then A ω i j - ∫ ω', A ω' i j ∂μ else 0‖ ≤
              C * √d} := by
  obtain ⟨C, hC, h⟩ := MatrixConcentration.feigeOfek hr hK
  refine ⟨C, hC, fun n d hn hd Ω _ μ _ A hmeas hsymm hdiag h01 hindep hp => ?_⟩
  have hrestrict : ∀ ω (S : Finset (Fin n)),
      MatrixConcentration.restrict S (A ω - MatrixConcentration.expect μ A) =
        Matrix.of fun i j => if i ∈ S ∧ j ∈ S then A ω i j - ∫ ω', A ω' i j ∂μ else 0 := by
    intro ω S
    ext i j
    simp [MatrixConcentration.restrict, MatrixConcentration.expect]
  simpa only [hrestrict] using h n d hn (by linarith) μ A hmeas hsymm hdiag h01 hindep hp

end External.FeigeOfek2005
