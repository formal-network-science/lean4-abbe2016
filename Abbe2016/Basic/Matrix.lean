module

public import Mathlib

/-! # Quadratic forms and eigenvalues of real matrices

- `Matrix.PosSemidef.trace_mul_nonneg`: the trace of the product of two positive semidefinite real
  matrices is nonnegative (weak duality for semidefinite programs).
- `Matrix.IsSymm.dotProduct_mulVec_le_sSup_spectrum` and `Matrix.sSup_spectrum_le`: the largest
  eigenvalue `sSup (spectrum ℝ A)` of a symmetric real matrix and its quadratic form bound each
  other.
- `Matrix.PosSemidef.l2_opNorm_le`: a bound on the quadratic form of a positive semidefinite real
  matrix bounds its spectral norm.
- `Matrix.IsSymm.dotProduct_conj_mulVec`: the quadratic form of `S A S`, for a symmetric `S`. -/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n]

/-- `xᵀ (S A S) x = (S x)ᵀ A (S x)` for a symmetric matrix `S`. -/
theorem IsSymm.dotProduct_conj_mulVec {S : Matrix n n ℝ} (hS : S.IsSymm) (A : Matrix n n ℝ)
    (x : n → ℝ) : x ⬝ᵥ ((S * A * S) *ᵥ x) = (S *ᵥ x) ⬝ᵥ (A *ᵥ (S *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hS.eq]

variable [DecidableEq n]

open scoped MatrixOrder in
/-- The trace of the product of two positive semidefinite real matrices is nonnegative: with
`S = X^{1/2}`, `Tr(M X) = Tr(S M S)` and `S M S` is positive semidefinite. -/
theorem PosSemidef.trace_mul_nonneg {M X : Matrix n n ℝ} (hM : M.PosSemidef)
    (hX : X.PosSemidef) : 0 ≤ (M * X).trace := by
  have hX0 : 0 ≤ X := hX.nonneg
  set S := CFC.sqrt X with hS
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX0
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg X).isSelfAdjoint
  rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have : (S * M * S).PosSemidef := by
    have := hM.conjTranspose_mul_mul_same S
    rwa [hSh] at this
  exact this.trace_nonneg

open scoped MatrixOrder in
/-- The largest eigenvalue of a symmetric real matrix bounds its Rayleigh quotients:
`xᵀ A x ≤ λ_max(A) |x|²`. -/
theorem IsSymm.dotProduct_mulVec_le_sSup_spectrum {A : Matrix n n ℝ} (hA : A.IsSymm)
    (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ sSup (spectrum ℝ A) * (x ⬝ᵥ x) := by
  have hsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hA.eq]
  have h : A ≤ algebraMap ℝ (Matrix n n ℝ) (sSup (spectrum ℝ A)) :=
    le_algebraMap_of_spectrum_le
      (fun μ hμ => le_csSup A.finite_real_spectrum.bddAbove hμ) hsa
  have h2 := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg x
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial] at h2
  linarith

/-- `λ_max(A) ≤ R` when `xᵀ A x ≤ R |x|²` for every `x`, for `R ≥ 0`: an eigenvector `v` of the
eigenvalue `μ` has `vᵀ A v = μ |v|²`. -/
theorem sSup_spectrum_le {A : Matrix n n ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ R * (x ⬝ᵥ x)) : sSup (spectrum ℝ A) ≤ R := by
  refine Real.sSup_le (fun μ hμ => ?_) hR
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hAv : A *ᵥ v = μ • v := by
    have := hv.apply_eq_smul
    rwa [toLin'_apply] at this
  have hvv : 0 < v ⬝ᵥ v := by
    have := dotProduct_star_self_pos_iff.2 hv.2
    simpa using this
  have := h v
  rw [hAv, dotProduct_smul, smul_eq_mul] at this
  exact le_of_mul_le_mul_right this hvv

open scoped Matrix.Norms.L2Operator in
/-- The spectral norm of a positive semidefinite real matrix `A` is at most `c` when
`xᵀ A x ≤ c |x|²` for every `x`: it is the supremum of the Rayleigh quotients. -/
theorem PosSemidef.l2_opNorm_le {A : Matrix n n ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) : ‖A‖ ≤ c := by
  have hsymm : (toEuclideanCLM (n := n) (𝕜 := ℝ) A).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.2 hA.isHermitian
  rw [cstar_norm_def, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsymm]
  refine Real.iSup_le (fun x => ?_) hc
  have hq : (toEuclideanCLM (n := n) (𝕜 := ℝ) A).reApplyInnerSelf x =
      x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    simp [ContinuousLinearMap.reApplyInnerSelf, EuclideanSpace.inner_eq_star_dotProduct]
  have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have h0 : 0 ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by simpa using hA.dotProduct_mulVec_nonneg x.ofLp
  rw [ContinuousLinearMap.rayleighQuotient, hq, hx,
    abs_of_nonneg (div_nonneg h0 (by rw [← hx]; positivity))]
  exact div_le_of_le_mul₀ (by rw [← hx]; positivity) hc (h _)

/-- The quadratic form of `a I + b u uᵀ + c v vᵀ`. -/
theorem dotProduct_mulVec_smul_one_add (a b c : ℝ) (u v x : n → ℝ) :
    x ⬝ᵥ ((a • (1 : Matrix n n ℝ) + b • vecMulVec u u + c • vecMulVec v v) *ᵥ x) =
      a * (x ⬝ᵥ x) + b * (u ⬝ᵥ x) ^ 2 + c * (v ⬝ᵥ x) ^ 2 := by
  simp only [add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
    dotProduct_smul, dotProduct_comm x u, dotProduct_comm x v, smul_eq_mul]
  ring

end Matrix
