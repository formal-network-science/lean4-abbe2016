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

/-- For a balanced labelling, the community of each vertex `i` (`i` included) and the other
community have `n / 2` vertices each. -/
theorem sdp_card_same (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (i : Fin n) :
    2 * #{j | σ i = σ j} = n ∧ 2 * #{j | σ i ≠ σ j} = n := by
  simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => σ v = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
  cases hi : σ i
  · have h1 : #{j | false = σ j} = #{j | σ j = false} := by
      congr 1; ext j; cases σ j <;> simp
    have h2 : #{j | false ≠ σ j} = #{j | σ j = true} := by
      congr 1; ext j; cases σ j <;> simp
    rw [h1, h2]; omega
  · have h1 : #{j | true = σ j} = #{j | σ j = true} := by
      congr 1; ext j; cases σ j <;> simp
    have h2 : #{j | true ≠ σ j} = #{j | σ j = false} := by
      congr 1; ext j; cases σ j <;> simp
    rw [h1, h2]; omega

/-- **Eq. (20)** (`eq:20`): `(B g gᵀ)_{ii} = 2((D⁺)_{ii} - (D⁻)_{ii}) + 1`, for a balanced
labelling.

The paper's count: `(B g gᵀ)_{ii} = Σ_j B_{ij} g_j g_i` counts the correct edges and non-edges at
`i` positively and the incorrect ones negatively, and with `n / 2` vertices in each community
there are `(D⁺)_{ii}` correct edges, `n/2 - (D⁻)_{ii}` correct non-edges,
`n/2 - 1 - (D⁺)_{ii}` incorrect non-edges and `(D⁻)_{ii}` incorrect edges. -/
theorem eq20 (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n))
    (i : Fin n) :
    (sdpMatrix G * vecMulVec (signVector σ) (signVector σ)) i i =
      2 * (degPlus σ G i i - degMinus σ G i i) + 1 := by
  classical
  obtain ⟨hs, hd⟩ := sdp_card_same σ hσ i
  -- the term of `j`: `+1` for a correct edge or non-edge, `-1` for an incorrect one
  have hterm : ∀ j, sdpMatrix G i j * vecMulVec (signVector σ) (signVector σ) j i =
      (if G.Adj i j ∧ σ i = σ j then 1 else 0) + (if ¬ G.Adj i j ∧ σ i ≠ σ j then 1 else 0) -
        (if ¬ G.Adj i j ∧ σ i = σ j ∧ j ≠ i then 1 else 0) -
        (if G.Adj i j ∧ σ i ≠ σ j then (1 : ℝ) else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij; simp [sdpMatrix]
    · have hji : j ≠ i := Ne.symm hij
      by_cases ha : G.Adj i j <;> cases hi : σ i <;> cases hj : σ j <;>
        simp [sdpMatrix, signVector, vecMulVec_apply, hij, hji, ha, hi, hj]
  -- the community of `i`: its correct edges, its incorrect non-edges and `i` itself
  have hsame : ∀ j, (if σ i = σ j then (1 : ℝ) else 0) =
      (if G.Adj i j ∧ σ i = σ j then 1 else 0) +
        (if ¬ G.Adj i j ∧ σ i = σ j ∧ j ≠ i then 1 else 0) + (if j = i then 1 else 0) := by
    intro j
    by_cases hij : j = i
    · subst hij; simp
    · by_cases ha : G.Adj i j <;> by_cases hs : σ i = σ j <;> simp [ha, hs, hij]
  -- the other community: its incorrect edges and its correct non-edges
  have hdiff : ∀ j, (if σ i ≠ σ j then (1 : ℝ) else 0) =
      (if G.Adj i j ∧ σ i ≠ σ j then 1 else 0) + (if ¬ G.Adj i j ∧ σ i ≠ σ j then 1 else 0) := by
    intro j
    by_cases ha : G.Adj i j <;> by_cases hs : σ i = σ j <;> simp [ha, hs]
  have Hs := Finset.sum_congr rfl (fun j (_ : j ∈ univ) => hsame j)
  have Hd := Finset.sum_congr rfl (fun j (_ : j ∈ univ) => hdiff j)
  rw [sum_add_distrib, sum_add_distrib] at Hs
  rw [sum_add_distrib] at Hd
  simp only [sum_boole, filter_eq', mem_univ, ite_true, card_singleton, Nat.cast_one] at Hs Hd
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => hterm j]
  simp only [sum_add_distrib, sum_sub_distrib, sum_boole]
  simp only [degPlus, degMinus, diagonal_apply_eq]
  have hs' : (2 : ℝ) * #{j | σ i = σ j} = n := by exact_mod_cast hs
  have hd' : (2 : ℝ) * #{j | σ i ≠ σ j} = n := by exact_mod_cast hd
  linarith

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

/-- The dual certificate is the diagonal matrix with entries `2((D⁺)_{ii} - (D⁻)_{ii}) + 1`. -/
theorem sdp_dualCertificate_eq (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    dualCertificate σ G =
      diagonal fun i => 2 * (degPlus σ G i i - degMinus σ G i i) + 1 := by
  ext i j
  simp only [dualCertificate, degPlus, degMinus, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- The entries of `g` are `±1`. -/
theorem sdp_signVector_mul_self (σ : Fin n → Bool) (i : Fin n) :
    signVector σ i * signVector σ i = 1 := by
  unfold signVector; split <;> norm_num

/-- `(2 L_SBM + 11ᵀ) g = 0`, for a balanced labelling: by (20),
`(B g)_i = g_i (B g gᵀ)_{ii} = Y_{ii} g_i = (Y g)_i`, so `(Y - B) g = 0`. -/
theorem sdp_certMatrix_mulVec_signVector (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) : certMatrix σ G *ᵥ signVector σ = 0 := by
  classical
  ext i
  rw [certMatrix_eq, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sdp_dualCertificate_eq,
    mulVec_diagonal, ← eq20 σ hσ G i, sub_eq_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := sdp_signVector_mul_self σ i
  linear_combination (sdpMatrix G i j * signVector σ j) * this

/-- The eigenvalues `eigenvalues₀`, decreasing, are the eigenvalues `eigenvalues` reindexed. -/
theorem sdp_eigenvalues₀_eq (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card (Fin n))) :
    hM.eigenvalues₀ k = hM.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) k) := by
  simp [Matrix.IsHermitian.eigenvalues]

/-- The rank of a symmetric matrix is its number of nonzero eigenvalues. -/
theorem sdp_rank_eq (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    M.rank = Fintype.card {k // hM.eigenvalues₀ k ≠ 0} := by
  rw [hM.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.subtypeEquiv fun _ => Iff.rfl)

/-- Rank-nullity for a square matrix. -/
theorem sdp_finrank_ker_add_rank (M : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) + M.rank = n := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h
  omega

/-- If `λ₂(M) > 0`, at most one eigenvalue of `M` vanishes, so the kernel of `M` has dimension
at most one. -/
theorem sdp_finrank_ker_le_one (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (hn : 2 ≤ n)
    (h : 0 < lambda2 M hM hn) : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ 1 := by
  have hk := sdp_finrank_ker_add_rank M
  rw [sdp_rank_eq M hM] at hk
  have hz : Fintype.card {k // hM.eigenvalues₀ k = 0} ≤ 1 := by
    have key : ∀ c : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ c = 0 →
        c.val = Fintype.card (Fin n) - 1 := by
      intro c hc
      by_contra hne
      have hc2 : c ≤ ⟨Fintype.card (Fin n) - 2, by simp; omega⟩ := by
        rw [Fin.le_def]; have := c.isLt; simp only [Fintype.card_fin] at this hne ⊢; omega
      have := hM.eigenvalues₀_antitone hc2
      unfold lambda2 at h
      linarith
    rw [Fintype.card_le_one_iff]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact Subtype.ext (Fin.ext ((key a ha).trans (key b hb).symm))
  have hc := Fintype.card_subtype_compl (fun k => hM.eigenvalues₀ k = 0)
  simp only [Fintype.card_fin] at hc
  have hc' : Fintype.card {k // hM.eigenvalues₀ k ≠ 0} =
      n - Fintype.card {k // hM.eigenvalues₀ k = 0} := by
    rw [← hc]
  omega

/-- If `M ⪰ 0` and `λ₂(M) ≤ 0`, the two smallest eigenvalues of `M` vanish, so the kernel of `M`
has dimension at least two. -/
theorem sdp_two_le_finrank_ker (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (hn : 2 ≤ n)
    (h : lambda2 M hM.isHermitian hn ≤ 0) :
    2 ≤ Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
  have hk := sdp_finrank_ker_add_rank M
  rw [sdp_rank_eq M hM.isHermitian] at hk
  have hlt : ∀ k : Fin (Fintype.card (Fin n)), hM.isHermitian.eigenvalues₀ k ≠ 0 →
      k.val < n - 2 := by
    intro k hk0
    by_contra hge
    have hle : (⟨Fintype.card (Fin n) - 2, by simp; omega⟩ : Fin (Fintype.card (Fin n))) ≤ k := by
      rw [Fin.le_def]; simp only [Fintype.card_fin]; omega
    have h1 := hM.isHermitian.eigenvalues₀_antitone hle
    have h2 : 0 ≤ hM.isHermitian.eigenvalues₀ k := by
      rw [sdp_eigenvalues₀_eq]; exact hM.eigenvalues_nonneg _
    unfold lambda2 at h
    exact hk0 (le_antisymm (h1.trans h) h2)
  have hnz : Fintype.card {k // hM.isHermitian.eigenvalues₀ k ≠ 0} ≤ n - 2 := by
    calc _ ≤ Fintype.card (Fin (n - 2)) :=
          Fintype.card_le_of_injective (fun k => ⟨k.1.val, hlt k.1 k.2⟩) fun a b hab => by
            simp only [Fin.mk.injEq] at hab
            exact Subtype.ext (Fin.ext hab)
      _ = n - 2 := Fintype.card_fin _
  omega

/-- If `λ₂(M) > 0` and `M g = 0` with `g ≠ 0`, the kernel of `M` is spanned by `g`. -/
theorem sdp_exists_smul_of_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (hn : 2 ≤ n) (h : 0 < lambda2 M hM hn) {g v : Fin n → ℝ} (hg0 : g ≠ 0) (hg : M *ᵥ g = 0)
    (hv : M *ᵥ v = 0) : ∃ c : ℝ, c • g = v := by
  have hgK : g ∈ LinearMap.ker M.mulVecLin := by simp [hg]
  have hvK : v ∈ LinearMap.ker M.mulVecLin := by simp [hv]
  have h1 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    refine le_antisymm (sdp_finrank_ker_le_one M hM hn h) ?_
    rw [Submodule.one_le_finrank_iff]
    intro hbot
    rw [hbot] at hgK
    exact hg0 ((Submodule.mem_bot ℝ).1 hgK)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1
    (x := ⟨g, hgK⟩) (fun h0 => hg0 (congrArg Subtype.val h0)) ⟨v, hvK⟩
  exact ⟨c, congrArg Subtype.val hc⟩

open scoped MatrixOrder in
/-- Complementary slackness: for positive semidefinite `M` and `X`, `Tr(M X) = 0` gives
`M X = 0`. With `S = X^{1/2}` and `R = M^{1/2}`, `Tr(M X) = Tr((R S)ᵀ (R S))`, so `R S = 0`
and `M X = R (R S) S = 0`. -/
theorem sdp_mul_eq_zero_of_trace_eq_zero {M X : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (hX : X.PosSemidef) (h : (M * X).trace = 0) : M * X = 0 := by
  set S := CFC.sqrt X with hS
  set R := CFC.sqrt M with hR
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hRh : Rᴴ = R := (CFC.sqrt_nonneg M).isSelfAdjoint
  have hRS : R * S = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, hSh, hRh]
    calc (S * R * (R * S)).trace = (S * (R * R) * S).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((R * R) * (S * S)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      _ = 0 := by rw [hRR, hSS, h]
  rw [← hRR, ← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc R S S, hRS, Matrix.zero_mul,
    Matrix.mul_zero]

/-- **Lemma 6** (`lemma:lemma1SDP`), with the certificate matrix `2 L_SBM + 11ᵀ`: if it is
positive semidefinite and its second smallest eigenvalue is positive, then `g gᵀ` is the unique
solution of the SDP (17), for a balanced labelling with `n ≥ 2`.

The paper's proof: `g gᵀ` is feasible, and the diagonal `Y = 2(D⁺ - D⁻) + I` is feasible for the
dual (19), since `Y - B = 2 L_SBM + 11ᵀ ⪰ 0`, with `Tr(Y) = Tr(B g gᵀ)` by (20); so `g gᵀ` is
optimal by weak duality. Another optimal `X` has `Tr(X (Y - B)) = 0` (complementary slackness),
so `(Y - B) X = 0`; as `λ₂(Y - B) > 0` and `(Y - B) g = 0`, the null space of `Y - B` is spanned
by `g`, the columns of `X` are multiples of `g`, and `X_{ii} = 1` gives `X = g gᵀ`. -/
theorem lemma6 (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hpsd : (certMatrix σ G).PosSemidef)
    (hlam : 0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn) :
    SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)) := by
  classical
  set g := signVector σ with hg
  have hx : ∀ i, g i = 1 ∨ g i = -1 := fun i => by
    simp only [hg, signVector]; split <;> simp
  -- `g gᵀ` is feasible
  have hfeas : SDPFeasible (vecMulVec g g) := (sdp_relaxation (sdpMatrix G) g hx).1
  -- the dual certificate `Y`: diagonal, with `Y - B ⪰ 0` and `Tr(Y) = Tr(B g gᵀ)`
  set Y := dualCertificate σ G with hY
  have hYdiag : Y.IsDiag := by rw [hY, sdp_dualCertificate_eq]; exact isDiag_diagonal _
  have hYB : (Y - sdpMatrix G).PosSemidef := by rw [hY, ← certMatrix_eq]; exact hpsd
  have htr : (sdpMatrix G * vecMulVec g g).trace = Y.trace := by
    rw [hY, sdp_dualCertificate_eq]
    simp only [Matrix.trace, Matrix.diag, diagonal_apply_eq]
    exact Finset.sum_congr rfl fun i _ => eq20 σ hσ G i
  refine ⟨hfeas, fun X hX hne => ?_⟩
  have hle := trace_le_of_dual _ _ X hYdiag hYB hX
  rw [← htr] at hle
  refine lt_of_le_of_ne hle fun heq => hne ?_
  -- complementary slackness: `Tr((Y - B) X) = 0`, so `(Y - B) X = 0`
  have hYX : (Y * X).trace = Y.trace := by
    rw [hY, sdp_dualCertificate_eq]
    simp only [Matrix.trace, Matrix.diag, diagonal_mul, hX.2, mul_one, diagonal_apply_eq]
  have h0 : ((Y - sdpMatrix G) * X).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, hYX, heq, htr, sub_self]
  have hMX : certMatrix σ G * X = 0 := by
    rw [certMatrix_eq]; exact sdp_mul_eq_zero_of_trace_eq_zero hYB hX.1 h0
  -- the columns of `X` are in the null space of `Y - B`, spanned by `g`
  have hg0 : g ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    rcases hx ⟨0, by omega⟩ with h1 | h1 <;> simp_all
  have hMg := sdp_certMatrix_mulVec_signVector σ hσ G
  ext i j
  have hcol : certMatrix σ G *ᵥ (fun k => X k j) = 0 := by
    ext k
    have := congrFun (congrFun hMX k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  obtain ⟨c, hc⟩ := sdp_exists_smul_of_mulVec_eq_zero _ hpsd.isHermitian hn hlam hg0 hMg hcol
  -- `X_{jj} = 1` fixes the multiple: `c = g_j`
  have hcj : c * g j = 1 := by
    have := congrFun hc j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this]; exact hX.2 j
  have hc' : c = g j := by
    have := sdp_signVector_mul_self σ j
    rw [← hg] at this
    linear_combination g j * hcj - c * this
  have := congrFun hc i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this, hc', vecMulVec_apply, mul_comm]

/-- Lemma 6 as published, with `2 L_SBM + I_n + 11ᵀ`, is false: on four vertices with no edge,
`I + 11ᵀ` is positive definite, but every balanced `x ∈ {±1}⁴` has the same objective as `g`. -/
theorem lemma6_printed_false :
    ∃ (σ : Fin 4 → Bool) (G : SimpleGraph (Fin 4)), σ ∈ balancedLabellings 4 ∧
      ∃ hpsd : (2 • sbmLaplacian σ G + 1 + onesMatrix 4).PosSemidef,
        0 < lambda2 _ hpsd.isHermitian (by norm_num) ∧
        ¬ SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)) := by
  classical
  set σ : Fin 4 → Bool := ![true, true, false, false] with hσ
  refine ⟨σ, ⊥, by decide, ?_⟩
  have hL : sbmLaplacian σ (⊥ : SimpleGraph (Fin 4)) = 0 := by
    ext i j
    simp [sbmLaplacian, degPlus, degMinus, adjMatrix]
  -- `I + 11ᵀ` is positive definite
  have hpd : (2 • sbmLaplacian σ ⊥ + 1 + onesMatrix 4).PosDef := by
    rw [hL, smul_zero, zero_add]
    refine Matrix.PosDef.one.add_posSemidef ?_
    have h1 : onesMatrix 4 = vecMulVec (fun _ => (1 : ℝ)) (star fun _ => (1 : ℝ)) := by
      ext i j; simp [onesMatrix, vecMulVec_apply]
    rw [h1]
    exact posSemidef_vecMulVec_self_star _
  refine ⟨hpd.posSemidef, ?_, ?_⟩
  · unfold lambda2
    rw [sdp_eigenvalues₀_eq]
    exact hpd.eigenvalues_pos _
  · -- the balanced `x = (1, -1, 1, -1)` has the objective of `g`
    rintro ⟨-, h⟩
    set x : Fin 4 → ℝ := signVector ![true, false, true, false] with hxdef
    have hsign : ∀ τ : Fin 4 → Bool, ∀ i, signVector τ i = 1 ∨ signVector τ i = -1 :=
      fun τ i => by simp only [signVector]; split <;> simp
    have hX := sdp_relaxation (sdpMatrix (⊥ : SimpleGraph (Fin 4))) x (hsign _)
    have hg := sdp_relaxation (sdpMatrix (⊥ : SimpleGraph (Fin 4))) (signVector σ) (hsign σ)
    have hne : vecMulVec x x ≠ vecMulVec (signVector σ) (signVector σ) := by
      intro heq
      have := congrFun (congrFun heq 0) 1
      simp [hxdef, hσ, signVector, vecMulVec_apply] at this
      norm_num at this
    have := h _ hX.1 hne
    rw [hX.2, hg.2] at this
    simp [hxdef, hσ, signVector, sdpMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at this

/-- A double sum of a symmetric function over `Fin n` is its diagonal plus twice its sum over
the pairs `i < j`. -/
theorem sdp_sum_sum_eq {M : Type*} [AddCommMonoid M] (h : Fin n → Fin n → M)
    (hh : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j, h i j = ∑ i, h i i + 2 • ∑ i, ∑ j ∈ Ioi i, h i j := by
  classical
  have hI : ∀ i, ∑ j ∈ Ioi i, h i j = ∑ j, if i < j then h i j else 0 := fun i => by
    rw [← sum_filter, filter_lt_eq_Ioi]
  have hsplit : ∀ i j, h i j = ((if j < i then h i j else 0) + (if j = i then h i j else 0)) +
      (if i < j then h i j else 0) := by
    intro i j
    rcases lt_trichotomy j i with hji | hji | hji
    · simp [hji, hji.ne, not_lt.2 hji.le]
    · subst hji; simp
    · simp [hji, hji.ne', not_lt.2 hji.le]
  have hlow : ∑ i, ∑ j, (if j < i then h i j else 0) =
      ∑ i, ∑ j, (if i < j then h i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hh]
  simp_rw [hI]
  conv_lhs => enter [2, i, 2, j]; rw [hsplit i j]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hlow, two_nsmul]
  abel

/-- A sum over the pairs `u < v` is a double sum. -/
theorem sdp_sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin n × Fin n → M) :
    ∑ x ∈ pairs n, f x = ∑ i, ∑ j ∈ Ioi i, f (i, j) := by
  classical
  rw [pairs, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_lt_eq_Ioi, sum_filter]

/-- The objective of (16) (`rt:objective`, Section VII-A: the algorithm "will try to find two
communities such that the number of within-community edges minus the across-community edges is
largest"): for a balanced labelling, `gᵀ B g = 4(e_in - e_out) + n`, where `e_in` and `e_out` are
the numbers of edges inside and across its communities. -/
theorem objective_eq (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) :
    signVector σ ⬝ᵥ (sdpMatrix G *ᵥ signVector σ) =
      4 * ((edgesIn G (inPairs σ) : ℝ) - edgesIn G (outPairs σ)) + n := by
  classical
  have hx : ∀ i, signVector σ i = 1 ∨ signVector σ i = -1 := fun i => by
    simp only [signVector]; split <;> simp
  -- `gᵀ B g = Tr(B g gᵀ) = Σ_i (2((D⁺)_{ii} - (D⁻)_{ii}) + 1)` by (20)
  rw [← (sdp_relaxation (sdpMatrix G) _ hx).2]
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_congr rfl fun i _ => eq20 σ hσ G i]
  simp only [degPlus, degMinus, diagonal_apply_eq]
  -- each edge counts at both of its ends
  have hend : ∀ (P : Fin n → Fin n → Prop) [DecidableRel P], (∀ i j, P i j → P j i) →
      ∑ i, (#{j | G.Adj i j ∧ P i j} : ℝ) =
        2 * #{x ∈ pairs n | G.Adj x.1 x.2 ∧ P x.1 x.2} := by
    intro P _ hP
    have := sdp_sum_sum_eq (fun i j => if G.Adj i j ∧ P i j then (1 : ℝ) else 0) fun i j =>
      if_congr ⟨fun h => ⟨h.1.symm, hP _ _ h.2⟩, fun h => ⟨h.1.symm, hP _ _ h.2⟩⟩ rfl rfl
    have hdiag : ∑ i, (if G.Adj i i ∧ P i i then (1 : ℝ) else 0) = 0 := by simp
    have hp := sdp_sum_pairs (fun x => if G.Adj x.1 x.2 ∧ P x.1 x.2 then (1 : ℝ) else 0)
    dsimp only at this hp
    rw [hdiag, zero_add, ← hp, sum_boole] at this
    simp only [sum_boole] at this
    rw [this, nsmul_eq_mul, Nat.cast_ofNat]
  have hin := hend (fun i j => σ i = σ j) fun i j h => h.symm
  have hout := hend (fun i j => σ i ≠ σ j) fun i j h => Ne.symm h
  have hein : (edgesIn G (inPairs σ) : ℝ) = #{x ∈ pairs n | G.Adj x.1 x.2 ∧ σ x.1 = σ x.2} := by
    unfold edgesIn inPairs
    rw [filter_filter]
    congr 2
    ext x
    simp [and_comm]
  have heout : (edgesIn G (outPairs σ) : ℝ) =
      #{x ∈ pairs n | G.Adj x.1 x.2 ∧ σ x.1 ≠ σ x.2} := by
    unfold edgesIn outPairs
    rw [filter_filter]
    congr 2
    ext x
    simp [and_comm]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hin, hout, hein, heout]
  simp
  ring

end Abbe2016
