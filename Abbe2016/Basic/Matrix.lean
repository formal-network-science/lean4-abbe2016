module

public import Mathlib

/-! # Positive semidefinite matrices

`Matrix.PosSemidef.trace_mul_nonneg`: the trace of the product of two positive semidefinite real
matrices is nonnegative (weak duality for semidefinite programs). -/

@[expose] public section

namespace Matrix

open scoped MatrixOrder

/-- The trace of the product of two positive semidefinite real matrices is nonnegative: with
`S = X^{1/2}`, `Tr(M X) = Tr(S M S)` and `S M S` is positive semidefinite. -/
theorem PosSemidef.trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M X : Matrix n n ℝ} (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace := by
  have hX0 : 0 ≤ X := hX.nonneg
  set S := CFC.sqrt X with hS
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX0
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg X).isSelfAdjoint
  rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have : (S * M * S).PosSemidef := by
    have := hM.conjTranspose_mul_mul_same S
    rwa [hSh] at this
  exact this.trace_nonneg

end Matrix
