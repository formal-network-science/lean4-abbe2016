module

public import Abbe2016.PolynomialTime.Defs
public import Abbe2016.PolynomialTime.IntegerGap
public import Abbe2016.SDP.Decomposition
public import Complexity.ElliptopeSDP.Approximation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! # Recovery by the semidefinite program in polynomial time

Section VII-A: "the optimization problem (17) is an SDP (Semidefinite Program) and any SDP can be
solved in polynomial time using methods such as the Interior Point Method. Hence if we can prove
that the solution of (17) is `g`, then we will have proved that the algorithm can recover the
correct choice of communities in polynomial time."

An interior point method returns a matrix whose value is within a prescribed error of the optimum,
not the optimum itself. The package Complexity has one for the program (17), the logarithmic
barrier method, in time polynomial in the length of `B` and in the number of binary digits of the
inverse of the error (`ElliptopeSDP.computableInPolyTime_approx`). It suffices for the communities:

- the certificate matrix `M = Y - B` of Lemma 6 has integer entries, so that `λ₂(M) > 0` gives
  `λ₂(M) ≥ (4n²)^{-(n-1)}` (`Matrix.PosDef.sub_smul_one_posSemidef_of_int`);
- a feasible `X` whose value is within `ε` of the optimum has `Tr(M X) ≤ ε`, so that
  `n² - gᵀ X g ≤ n ε / λ₂(M)`, and the signs of a row of `X` are those of the communities once this
  is less than `1`;
- the error `ε = 1 / (n (4n²)^n + 1)` has polynomially many digits (`sdpPrecision`).

So the communities are recovered in polynomial time for every graph that satisfies the condition of
Lemma 6 (`samePartition_sdpEstimator`). -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### The algorithm -/

/-- The inverse of the error to which the program is solved. -/
def sdpPrecision (n : ℕ) : ℕ := n * (4 * n ^ 2) ^ n + 1

/-- The rows of the matrix `B` of Eq. (16), from those of the adjacency matrix. -/
def sdpRows (A : List (List Bool)) : List (List ℤ) :=
  (List.range A.length).map fun i => (List.range A.length).map fun j =>
    if i = j then 0 else if (A.getD i []).getD j false = true then 1 else -1

/-- The approximate solution of the program (17) by the interior point method, from the rows of the
adjacency matrix. -/
def sdpSolution (A : List (List Bool)) : List (List ℤ) × ℕ :=
  ElliptopeSDP.approx (sdpRows A, sdpPrecision A.length)

/-- The labels read off the first row of the approximate solution `X` of the program (17): the
vertex `i` is labelled `true` when `X_{0i} > 0`. -/
def sdpLabels (A : List (List Bool)) : List Bool :=
  (List.range A.length).map fun i =>
    decide (0 < ElliptopeSDP.ent (sdpSolution A).1 0 i)

/-- The estimator of Section VII-A: solve the semidefinite program (17) by the interior point
method, and read the communities off the first row of the solution. -/
noncomputable def sdpEstimator (n : ℕ) (G : SimpleGraph (Fin n)) : Fin n → Bool :=
  fun i => (sdpLabels (graphRows G)).getD i false

theorem computableInPolyTime_sdpRows :
    ComputableInPolyTime sdpRows encRows (encList (encList encIntBin)) := by
  unfold sdpRows
  fun_prop

theorem computableInPolyTime_sdpPrecision :
    ComputableInPolyTime (fun A : List (List Bool) => sdpPrecision A.length) encRows encNat := by
  unfold sdpPrecision
  fun_prop

theorem computableInPolyTime_sdpSolution :
    ComputableInPolyTime sdpSolution encRows (encProd ElliptopeSDP.encMat encNat) :=
  ElliptopeSDP.computableInPolyTime_approx.comp
    (computableInPolyTime_sdpRows.prod computableInPolyTime_sdpPrecision)

theorem computableInPolyTime_sdpLabels : ComputableInPolyTime sdpLabels encRows encLabels := by
  have h : ComputableInPolyTime (fun p : List (List Bool) × List (List ℤ) × ℕ =>
      (List.range p.1.length).map fun i => decide (0 < ElliptopeSDP.ent p.2.1 0 i))
        (encProd encRows (encProd ElliptopeSDP.encMat encNat)) encLabels := by
    fun_prop
  exact ElliptopeSDP.computableInPolyTime_bind
    (f := fun (A : List (List Bool)) (X : List (List ℤ) × ℕ) =>
      (List.range A.length).map fun i => decide (0 < ElliptopeSDP.ent X.1 0 i))
    computableInPolyTime_sdpSolution h

theorem length_graphRows {n : ℕ} (G : SimpleGraph (Fin n)) : (graphRows G).length = n := by
  simp [graphRows]

/-- **The estimator is computed in polynomial time** (`rt:sdp-polytime`, Section VII-A: "any SDP can
be solved in polynomial time using methods such as the Interior Point Method"): the program (17) is
solved to within `1 / sdpPrecision n` by the interior point method. -/
theorem sdpEstimator_polyTime : PolyTimeEstimator sdpEstimator := by
  refine ⟨sdpLabels, polyTime_iff.2 computableInPolyTime_sdpLabels, fun n G => ?_⟩
  refine List.ext_getElem (by simp [sdpLabels, length_graphRows]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, sdpEstimator, List.getD_eq_getElem _ _ h1]

/-! ### Correctness -/

section Correctness

variable {n : ℕ}

open Classical in
/-- The matrix `B` of Eq. (16) with integer entries. -/
noncomputable def sdpMatrixInt (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 0 else if G.Adj i j then 1 else -1

theorem sdpMatrixInt_map (G : SimpleGraph (Fin n)) :
    (sdpMatrixInt G).map (Int.cast : ℤ → ℝ) = sdpMatrix G := by
  ext i j
  simp only [sdpMatrixInt, sdpMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem sdpMatrixInt_isSymm (G : SimpleGraph (Fin n)) : (sdpMatrixInt G).IsSymm := by
  classical
  ext i j
  exact if_congr eq_comm rfl (if_congr (G.adj_comm j i) rfl rfl)

theorem sdpRows_graphRows (G : SimpleGraph (Fin n)) :
    sdpRows (graphRows G) = ElliptopeSDP.rows (sdpMatrixInt G) := by
  classical
  unfold sdpRows
  rw [length_graphRows, ElliptopeSDP.rows, ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  have h : ((graphRows G).getD i.val []).getD j.val false = true ↔ G.Adj i j := by
    simp [graphRows]
  exact if_congr Fin.val_inj rfl (if_congr h rfl rfl)

/-- The certificate matrix with `g gᵀ` added has integer entries. -/
theorem exists_certMatrix_add_int (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ, N.map (Int.cast : ℤ → ℝ) =
      certMatrix σ G + vecMulVec (signVector σ) (signVector σ) := by
  classical
  refine ⟨Matrix.of fun i j => (if i = j then 2 * ((#{j | G.Adj i j ∧ σ i = σ j} : ℤ) -
    #{j | G.Adj i j ∧ σ i ≠ σ j}) + 1 else 0) - sdpMatrixInt G i j +
      (if σ i then 1 else -1) * (if σ j then 1 else -1), ?_⟩
  ext i j
  have hB : ((sdpMatrixInt G i j : ℤ) : ℝ) = sdpMatrix G i j :=
    congrFun (congrFun (sdpMatrixInt_map G) i) j
  rw [certMatrix_eq, sdp_dualCertificate_eq]
  rw [Matrix.map_apply, Matrix.of_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, signVector,
    Matrix.diagonal_apply, degPlus, degMinus, ← hB]
  push_cast
  split_ifs <;> simp

/-- The trace of the certificate matrix with `g gᵀ` added is at most `4 n²`. -/
theorem trace_certMatrix_add_le (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    (certMatrix σ G + vecMulVec (signVector σ) (signVector σ)).trace ≤ 4 * (n : ℝ) ^ 2 := by
  classical
  have h : ∀ i, (certMatrix σ G + vecMulVec (signVector σ) (signVector σ)) i i ≤ 4 * n := by
    intro i
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le _).trans_lt i.2
    have h2 : (#{j | G.Adj i j ∧ σ i = σ j} : ℝ) ≤ n := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
    have h3 : (0 : ℝ) ≤ #{j | G.Adj i j ∧ σ i ≠ σ j} := Nat.cast_nonneg _
    have hg := sdp_signVector_mul_self σ i
    rw [certMatrix_eq, sdp_dualCertificate_eq]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, vecMulVec_apply,
      sdpMatrix, ite_true, degPlus, degMinus, hg]
    linarith
  calc (certMatrix σ G + vecMulVec (signVector σ) (signVector σ)).trace
      ≤ ∑ _i : Fin n, 4 * (n : ℝ) := sum_le_sum fun i _ => h i
    _ = 4 * (n : ℝ) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A feasible `X` whose value is within `ε` of that of `g gᵀ`, when `M = Y - B` satisfies
condition (18): `γ (n - gᵀ X g / n) ≤ ε` with `γ = (4n²)^{-(n-1)}`. -/
theorem gap_mul_le_of_trace_le (hn : 2 ≤ n) (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) (hpsd : (certMatrix σ G).PosSemidef)
    (hlam : 0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : SDPFeasible X) {ε : ℝ}
    (hε : (sdpMatrix G * vecMulVec (signVector σ) (signVector σ)).trace ≤
      (sdpMatrix G * X).trace + ε) :
    ((4 * (n : ℝ) ^ 2) ^ (n - 1))⁻¹ * (n - (signVector σ ⬝ᵥ (X *ᵥ signVector σ)) / n) ≤ ε := by
  classical
  set g := signVector σ with hg
  set M := certMatrix σ G with hM
  set J := vecMulVec g g with hJ
  set γ := ((4 * (n : ℝ) ^ 2) ^ (n - 1))⁻¹ with hγ
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hgg : g ⬝ᵥ g = n := by
    simp [dotProduct, hg, sdp_signVector_mul_self]
  have hMg : M *ᵥ g = 0 := sdp_certMatrix_mulVec_signVector σ hσ G
  have hMsymm : Mᵀ = M := by simpa using hpsd.isHermitian.eq
  have hgM : g ᵥ* M = 0 := by rw [← hMsymm, vecMul_transpose, hMg]
  obtain ⟨-, hpos⟩ := (condition21_iff σ hσ hn 0 0 G).2 ⟨hpsd, hlam⟩
  rw [show cMatrix σ 0 0 - gammaMatrix σ 0 0 G = M by rw [gammaMatrix, sub_sub_cancel]] at hpos
  -- `M + g gᵀ` is positive definite, so that `M + g gᵀ ⪰ γ I`
  have hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ ((M + J) *ᵥ x) = x ⬝ᵥ (M *ᵥ x) + (g ⬝ᵥ x) ^ 2 := by
    intro x
    rw [add_mulVec, dotProduct_add, hJ, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x g]
    simp [pow_two]
  have hJpsd : J.PosSemidef := by simpa using posSemidef_vecMulVec_self_star g
  have hPD : (M + J).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (hpsd.isHermitian.add hJpsd.isHermitian) fun x hx => ?_
    rw [star_trivial, hquad]
    rcases eq_or_ne (g ⬝ᵥ x) 0 with h0 | h0
    · rw [h0]; simpa using hpos x hx h0
    · have h1 : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by simpa using hpsd.dotProduct_mulVec_nonneg x
      positivity
  have hgap : (M + J - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    obtain ⟨N, hN⟩ := exists_certMatrix_add_int σ G
    have h1 : (1 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have := PosDef.sub_smul_one_posSemidef_of_int N (hN ▸ hPD) h1
      (hN ▸ trace_certMatrix_add_le σ G)
    rwa [hN] at this
  -- on the orthogonal complement of `g`, with the projection `P`, it is `M ⪰ γ P`
  set P : Matrix (Fin n) (Fin n) ℝ := 1 - (n : ℝ)⁻¹ • J with hP
  have hMJ : M * J = 0 := by rw [hJ, mul_vecMulVec, hMg, zero_vecMulVec]
  have hJM : J * M = 0 := by rw [hJ, vecMulVec_mul, hgM, vecMulVec_zero]
  have hJJ : J * J = (n : ℝ) • J := by
    rw [hJ, vecMulVec_mul_vecMulVec, hgg, vecMulVec_smul]
  have hPsymm : Pᴴ = P := by
    rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hJpsd.isHermitian.eq,
      star_trivial]
  have hPJ : P * J = 0 := by
    rw [hP, sub_mul, one_mul, smul_mul_assoc, hJJ, smul_smul, inv_mul_cancel₀ hn0, one_smul,
      sub_self]
  have hPM : P * M = M := by rw [hP, sub_mul, one_mul, smul_mul_assoc, hJM, smul_zero, sub_zero]
  have hMP : M * P = M := by rw [hP, mul_sub, mul_one, mul_smul_comm, hMJ, smul_zero, sub_zero]
  have hPP : P * P = P := by
    nth_rw 2 [hP]
    rw [mul_sub, mul_one, mul_smul_comm, hPJ, smul_zero, sub_zero]
  have hMP' : (M - γ • P).PosSemidef := by
    have h := hgap.conjTranspose_mul_mul_same P
    have h2 : Pᴴ * (M + J - γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * P = M - γ • P := by
      rw [hPsymm, Matrix.mul_sub P, Matrix.mul_add P, hPM, hPJ, add_zero, sub_mul, hMP,
        mul_smul_comm, mul_one, smul_mul_assoc, hPP]
    rwa [h2] at h
  -- the traces
  have htrJ : (J * X).trace = g ⬝ᵥ (X *ᵥ g) := by
    rw [hJ, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
  have htrX : X.trace = n := by simp [Matrix.trace, hX.2]
  have htrP : (P * X).trace = n - (g ⬝ᵥ (X *ᵥ g)) / n := by
    rw [hP, sub_mul, one_mul, smul_mul_assoc, trace_sub, trace_smul, htrX, htrJ, smul_eq_mul]
    ring
  have htrM : (M * X).trace ≤ ε := by
    have h1 : (dualCertificate σ G * X).trace = (sdpMatrix G * J).trace := by
      rw [sdp_dualCertificate_eq]
      simp only [Matrix.trace, Matrix.diag, diagonal_mul, hX.2, mul_one]
      exact Finset.sum_congr rfl fun i _ => (eq20 σ hσ G i).symm
    rw [hM, certMatrix_eq, sub_mul, trace_sub, h1]
    linarith
  have h := hMP'.trace_mul_nonneg hX.1
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, htrP, smul_eq_mul] at h
  linarith

/-- For a feasible `X` whose value is within `1 / (n (4n²)^n + 1)` of that of `g gᵀ`, the sign of
`X_{ij}` is `g_i g_j`. -/
theorem sign_of_trace_le (hn : 2 ≤ n) (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) (hpsd : (certMatrix σ G).PosSemidef)
    (hlam : 0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : SDPFeasible X)
    (hε : (sdpMatrix G * vecMulVec (signVector σ) (signVector σ)).trace ≤
      (sdpMatrix G * X).trace + 1 / sdpPrecision n) (i j : Fin n) :
    0 < signVector σ i * signVector σ j * X i j := by
  classical
  have h := gap_mul_le_of_trace_le hn σ hσ G hpsd hlam hX hε
  set g := signVector σ with hg
  set T : ℝ := 4 * (n : ℝ) ^ 2 with hT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hT1 : 1 ≤ T := by nlinarith
  have hTpos : 0 < T ^ (n - 1) := pow_pos (by linarith) _
  -- every term of `n² - gᵀ X g = Σ (1 - g_i g_j X_{ij})` is nonnegative
  have hterm : ∀ a b, 0 ≤ 1 - g a * g b * X a b := by
    intro a b
    have hXs : X b a = X a b := by simpa using (hX.1.isHermitian.apply a b)
    have h1 := hX.1.dotProduct_mulVec_nonneg (g a • Pi.single a 1 - g b • Pi.single b 1)
    have h2 := sdp_signVector_mul_self σ a
    have h3 := sdp_signVector_mul_self σ b
    rw [← hg] at h2 h3
    simp only [star_trivial, sub_dotProduct, smul_dotProduct, mulVec_sub, mulVec_smul,
      dotProduct_sub, dotProduct_smul, single_dotProduct, mulVec_single, smul_eq_mul, one_mul,
      MulOpposite.op_one, one_smul, Matrix.col_apply, hX.2, hXs] at h1
    nlinarith
  have hsum : (n : ℝ) ^ 2 - g ⬝ᵥ (X *ᵥ g) = ∑ a, ∑ b, (1 - g a * g b * X a b) := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      dotProduct, mulVec, mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hle : 1 - g i * g j * X i j ≤ (n : ℝ) ^ 2 - g ⬝ᵥ (X *ᵥ g) := by
    rw [hsum]
    exact (single_le_sum (fun b _ => hterm i b) (mem_univ j)).trans
      (single_le_sum (f := fun a => ∑ b, (1 - g a * g b * X a b))
        (fun a _ => sum_nonneg fun b _ => hterm a b) (mem_univ i))
  -- the error is less than `γ / n`
  have hK : (n : ℝ) * T ^ (n - 1) < sdpPrecision n := by
    have h1 : T ^ (n - 1) ≤ T ^ n := pow_le_pow_right₀ hT1 (Nat.sub_le _ _)
    have h2 : ((sdpPrecision n : ℕ) : ℝ) = n * T ^ n + 1 := by
      rw [sdpPrecision, hT]; push_cast; ring
    rw [h2]
    nlinarith
  have hK0 : (0 : ℝ) < sdpPrecision n := lt_of_le_of_lt (by positivity) hK
  have hlt : (n : ℝ) ^ 2 - g ⬝ᵥ (X *ᵥ g) < 1 := by
    have h1 : (n : ℝ) - (g ⬝ᵥ (X *ᵥ g)) / n ≤ T ^ (n - 1) * (1 / sdpPrecision n) := by
      rwa [inv_mul_le_iff₀ hTpos] at h
    calc (n : ℝ) ^ 2 - g ⬝ᵥ (X *ᵥ g) = n * (n - (g ⬝ᵥ (X *ᵥ g)) / n) := by field_simp
      _ ≤ n * (T ^ (n - 1) * (1 / sdpPrecision n)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ = (n * T ^ (n - 1)) / sdpPrecision n := by ring
      _ < 1 := (div_lt_one hK0).2 hK
  linarith

/-- **The estimator recovers the communities whenever the certificate exists**: for a balanced
labelling `σ` with `n ≥ 2` and a graph whose certificate matrix `2 L_SBM + 11ᵀ` is positive
semidefinite with a positive second smallest eigenvalue (the condition of Lemma 6). -/
theorem samePartition_sdpEstimator (hn : 2 ≤ n) (σ : Fin n → Bool)
    (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n))
    (hpsd : (certMatrix σ G).PosSemidef)
    (hlam : 0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn) :
    SamePartition σ (sdpEstimator n G) := by
  classical
  set y := ElliptopeSDP.approx (ElliptopeSDP.rows (sdpMatrixInt G), sdpPrecision n) with hy
  set X : Matrix (Fin n) (Fin n) ℝ := (ElliptopeSDP.ratMat n y).map (Rat.cast : ℚ → ℝ) with hXdef
  have hk : 0 < sdpPrecision n := Nat.succ_pos _
  have hXmem := ElliptopeSDP.approx_mem_elliptope (sdpMatrixInt_isSymm G) hk
  have hX : SDPFeasible X := hXmem
  have hgg : SDPFeasible (vecMulVec (signVector σ) (signVector σ)) :=
    (sdp_relaxation (sdpMatrix G) (signVector σ) fun i => by
      simp only [signVector]; split <;> simp).1
  have htr := ElliptopeSDP.trace_le_approx (sdpMatrixInt_isSymm G) hk
    (Y := vecMulVec (signVector σ) (signVector σ)) hgg
  rw [sdpMatrixInt_map] at htr
  have hsign := sign_of_trace_le hn σ hσ G hpsd hlam hX htr
  have hden : (0 : ℝ) < y.2 := by exact_mod_cast ElliptopeSDP.approx_snd_pos _
  -- the labels compare the signs with that of the vertex `0`
  have hval : ∀ i : Fin n, sdpEstimator n G i = decide (0 < X ⟨0, by omega⟩ i) := by
    intro i
    have h1 : X ⟨0, by omega⟩ i = (ElliptopeSDP.ent y.1 0 i : ℝ) / y.2 := by
      simp [hXdef, ElliptopeSDP.ratMat, ElliptopeSDP.ent]
    have h2 : (0 < X ⟨0, by omega⟩ i) ↔ 0 < ElliptopeSDP.ent y.1 0 i := by
      rw [h1, div_pos_iff_of_pos_right hden]
      exact_mod_cast Iff.rfl
    have h3 : (sdpSolution (graphRows G)) = y := by
      rw [sdpSolution, sdpRows_graphRows, length_graphRows]
    rw [sdpEstimator, sdpLabels, length_graphRows,
      ElliptopeSDP.getD_map_range i.2, h3]
    exact decide_eq_decide.2 h2.symm
  have key : ∀ i : Fin n, sdpEstimator n G i = decide (σ ⟨0, by omega⟩ = σ i) := by
    intro i
    have h := hsign ⟨0, by omega⟩ i
    rw [hval i]
    refine decide_eq_decide.2 ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have h1 : 0 < signVector σ ⟨0, by omega⟩ * signVector σ i := pos_of_mul_pos_left h h0.le
      by_contra hne
      revert h1
      simp only [signVector]
      cases h2 : σ ⟨0, by omega⟩ <;> cases h3 : σ i <;> simp_all
    · have h1 : signVector σ ⟨0, by omega⟩ * signVector σ i = 1 := by
        have := sdp_signVector_mul_self σ i
        simpa only [signVector, h0] using this
      rwa [h1, one_mul] at h
  unfold SamePartition
  cases h0 : σ ⟨0, by omega⟩
  · right; funext i; rw [key i, h0]; cases σ i <;> simp
  · left; funext i; rw [key i, h0]; cases σ i <;> simp

end Correctness

end Abbe2016
