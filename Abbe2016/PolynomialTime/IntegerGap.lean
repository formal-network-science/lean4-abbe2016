module

public import Mathlib

/-! # The least eigenvalue of an integer matrix

A positive definite matrix with integer entries has a determinant at least `1`, and its eigenvalues
are at most its trace: its least eigenvalue is at least `1 / T ^ (n - 1)`, where `T ≥ 1` bounds the
trace. -/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

/-- A positive definite matrix `N` with integer entries and trace at most `T`, `T ≥ 1`, satisfies
`N ⪰ T ^ (-(n - 1)) I`. -/
theorem PosDef.sub_smul_one_posSemidef_of_int {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ)
    (hN : (N.map (Int.cast : ℤ → ℝ)).PosDef) {T : ℝ} (hT : 1 ≤ T)
    (htr : (N.map (Int.cast : ℤ → ℝ)).trace ≤ T) :
    (N.map (Int.cast : ℤ → ℝ) - (T ^ (n - 1))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  set A := N.map (Int.cast : ℤ → ℝ) with hA
  have hH : A.IsHermitian := hN.isHermitian
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hpos : ∀ i, 0 < hH.eigenvalues i := hN.eigenvalues_pos
  have hle : ∀ i, hH.eigenvalues i ≤ T := fun i =>
    (single_le_sum (fun j _ => (hpos j).le) (mem_univ i)).trans
      ((hH.trace_eq_sum_eigenvalues.symm.trans_le htr))
  -- the determinant is a positive integer
  have hdet : 1 ≤ ∏ i, hH.eigenvalues i := by
    have h1 : A.det = ((N.det : ℤ) : ℝ) := by
      rw [hA]; exact ((Int.castRingHom ℝ).map_det N).symm
    have h2 : A.det = ∏ i, hH.eigenvalues i := by simpa using hH.det_eq_prod_eigenvalues
    have h3 : (0 : ℝ) < ((N.det : ℤ) : ℝ) := h1 ▸ hN.det_pos
    rw [← h2, h1]
    exact_mod_cast h3
  have hge : ∀ i, (T ^ (n - 1))⁻¹ ≤ hH.eigenvalues i := by
    intro i
    rw [inv_le_iff_one_le_mul₀ (pow_pos hT0 _)]
    refine hdet.trans ?_
    rw [← mul_prod_erase univ _ (mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hpos i).le
    calc ∏ j ∈ univ.erase i, hH.eigenvalues j ≤ ∏ _j ∈ univ.erase i, T :=
          prod_le_prod₀ (fun j _ => (hpos j).le) fun j _ => hle j
      _ = T ^ (n - 1) := by simp [card_erase_of_mem]
  have h : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (T ^ (n - 1))⁻¹ ≤ A := by
    rw [algebraMap_le_iff_le_spectrum (a := A) (ha := hH)]
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hge i
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h
  exact h

end Matrix
