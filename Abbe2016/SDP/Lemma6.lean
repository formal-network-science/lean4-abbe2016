module

public import Abbe2016.Model.Likelihood
public import Abbe2016.Basic.Matrix

/-! # Section VII-A: the semidefinite relaxation and its dual certificate

The SDP (17) relaxes the problem (16) (`sdp_relaxation`). Definition 2's Laplacian
`L_SBM = D⁺ - D⁻ - A`, and Lemma 6: if the certificate matrix is positive semidefinite with a
positive second smallest eigenvalue, `g gᵀ` is the unique solution of (17).

The certificate matrix is `Y - B`, where `Y = 2(D⁺ - D⁻) + I` is the dual certificate and `B` the
matrix of (16): it equals `2 L_SBM + 11ᵀ` (`certMatrix_eq`). The published Lemma 6 writes
`2 L_SBM + I_n + 11ᵀ` (arXiv v4: `2 L_SBM + I_n - 11ᵀ`), and is false as printed
(`lemma6_printed_false`: four vertices, no edge). The proof computes `Y - B`, and the expectation
`C` of the proof of Theorem 3 has the eigenvalues that Lemma 11 lists only for `2 L_SBM + 11ᵀ`, so
`2 L_SBM + 11ᵀ` is the matrix meant, an obvious misprint corrected here. -/

@[expose] public section

namespace Abbe2016

open Finset Matrix

variable {n : ℕ}

open Classical in
/-- The adjacency matrix `A` of a graph. -/
noncomputable def adjMatrix (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

open Classical in
/-- `D⁺`: the diagonal matrix of the degrees in `𝒢₊`, the edges inside the communities of `σ`
(Definition 2). -/
noncomputable def degPlus (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => (#{j | G.Adj i j ∧ σ i = σ j} : ℝ)

open Classical in
/-- `D⁻`: the diagonal matrix of the degrees in `𝒢₋`, the edges across the communities of `σ`
(Definition 2). -/
noncomputable def degMinus (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => (#{j | G.Adj i j ∧ σ i ≠ σ j} : ℝ)

/-- **Definition 2**: the Stochastic Block Model Laplacian `L_SBM = D⁺ - D⁻ - A`. -/
noncomputable def sbmLaplacian (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  degPlus σ G - degMinus σ G - adjMatrix G

/-- The all-ones matrix `11ᵀ`. -/
def onesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

/-- The certificate matrix `2 L_SBM + 11ᵀ` of Lemma 6. -/
noncomputable def certMatrix (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  2 • sbmLaplacian σ G + onesMatrix n

/-- The dual certificate `Y = 2(D⁺ - D⁻) + I` of the proof of Lemma 6. -/
noncomputable def dualCertificate (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  2 • (degPlus σ G - degMinus σ G) + 1

/-- The certificate matrix is `Y - B`. -/
theorem certMatrix_eq (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    certMatrix σ G = dualCertificate σ G - sdpMatrix G := by
  ext i j
  simp only [certMatrix, dualCertificate, sbmLaplacian, sdpMatrix, adjMatrix, onesMatrix,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [degPlus, degMinus, Matrix.diagonal_apply_eq]
  · simp only [hij, ite_false, degPlus, degMinus, Matrix.diagonal_apply_ne _ hij]
    split_ifs <;> ring

/-- The second smallest eigenvalue `λ₂` of a symmetric matrix (`eigenvalues₀` is decreasing). -/
noncomputable def lambda2 (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (hn : 2 ≤ n) : ℝ :=
  hM.eigenvalues₀ ⟨Fintype.card (Fin n) - 2, by simp; omega⟩

/-- The SDP (17) relaxes the problem (16) (`rt:sdp-relaxation`): for `x ∈ {±1}ⁿ`, `x xᵀ` is feasible
and `Tr(B x xᵀ) = xᵀ B x`. -/
theorem sdp_relaxation (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) :
    SDPFeasible (vecMulVec x x) ∧ (B * vecMulVec x x).trace = x ⬝ᵥ (B *ᵥ x) := by
  refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
  · simpa using posSemidef_vecMulVec_self_star x
  · rcases hx i with h | h <;> simp [vecMulVec_apply, h]
  · rw [vecMulVec_eq Unit, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Matrix.diag, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.univ_unit,
      Finset.sum_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **Eq. (20)** (`eq:20`): `(B g gᵀ)_{ii} = 2((D⁺)_{ii} - (D⁻)_{ii}) + 1`, for a balanced
labelling. -/
theorem eq20 (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n))
    (i : Fin n) :
    (sdpMatrix G * vecMulVec (signVector σ) (signVector σ)) i i =
      2 * (degPlus σ G i i - degMinus σ G i i) + 1 := by
  sorry

/-- Weak duality for (17) and (19): a diagonal `Y` with `Y - B` positive semidefinite bounds
`Tr(B X)` by `Tr(Y)` on the feasible set. -/
theorem trace_le_of_dual (B Y X : Matrix (Fin n) (Fin n) ℝ) (hY : Y.IsDiag)
    (hYB : (Y - B).PosSemidef) (hX : SDPFeasible X) : (B * X).trace ≤ Y.trace := by
  classical
  have hdiag : (Y * X).trace = Y.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hX.2 i, mul_one]
    · intro j _ hji
      rw [hY hji.symm, zero_mul]
    · simp
  have h := hYB.trace_mul_nonneg hX.1
  rw [Matrix.sub_mul, Matrix.trace_sub, hdiag] at h
  linarith

/-- **Lemma 6** (`lemma:lemma1SDP`), with the certificate matrix `2 L_SBM + 11ᵀ`: if it is
positive semidefinite and its second smallest eigenvalue is positive, then `g gᵀ` is the unique
solution of the SDP (17), for a balanced labelling with `n ≥ 2`. -/
theorem lemma6 (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hpsd : (certMatrix σ G).PosSemidef)
    (hlam : 0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn) :
    SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)) := by
  sorry

/-- Lemma 6 as published, with `2 L_SBM + I_n + 11ᵀ`, is false: on four vertices with no edge,
`I + 11ᵀ` is positive definite, but every balanced `x ∈ {±1}⁴` has the same objective as `g`. -/
theorem lemma6_printed_false :
    ∃ (σ : Fin 4 → Bool) (G : SimpleGraph (Fin 4)), σ ∈ balancedLabellings 4 ∧
      ∃ hpsd : (2 • sbmLaplacian σ G + 1 + onesMatrix 4).PosSemidef,
        0 < lambda2 _ hpsd.isHermitian (by norm_num) ∧
        ¬ SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)) := by
  sorry

/-- The objective of (16) (`rt:objective`, Section VII-A: the algorithm "will try to find two
communities such that the number of within-community edges minus the across-community edges is
largest"): for a balanced labelling, `gᵀ B g = 4(e_in - e_out) + n`, where `e_in` and `e_out` are
the numbers of edges inside and across its communities. -/
theorem objective_eq (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) :
    signVector σ ⬝ᵥ (sdpMatrix G *ᵥ signVector σ) =
      4 * ((edgesIn G (inPairs σ) : ℝ) - edgesIn G (outPairs σ)) + n := by
  sorry

end Abbe2016
