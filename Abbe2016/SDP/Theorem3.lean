module

public import Abbe2016.SDP.Lemma11

/-! # Theorem 3: the SDP recovers the communities

Theorem 3 follows from Lemma 6 and condition (21), which Lemma 11 derives from bounds on the largest
eigenvalues of the projections `Γ^1` and `Γ^{⊥1}` of `Γ`. Lemmas 12 and 13 give these bounds with
the matrix Bernstein inequality (Theorem 5, `External.Tropp2012.matrixBernstein`), applied to `Γ` as
a sum of independent matrices, one for each pair.

Lemma 11 is used in the form with a margin (`lemma11_margin`), where the bounds are at `1 - η` times
the eigenvalues of `C`. `lemma12_margin` and `lemma13_margin` prove them there, by the computations
of the paper; the strict inequality `(α - β)² > 8(α + β) + (8/3)(α - β)` leaves room for `η > 0`.
`lemma12` and `lemma13` are the statements of the paper, the case `η = 0`. `condition21_tendsto` is
the conclusion on condition (21).

All of it given the standard labelling of `Fin (2 m)`, with `p = α log n / n`, `q = β log n / n`;
`Abbe2016.MainResults` transfers Theorem 3 to the model with a uniform labelling. -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Filter Topology Real

variable {n : ℕ}

/-! ### `Γ` as a sum of independent matrices, one for each pair -/

/-- The matrix of a pair: `Δ⁺_{ij}` inside a community, `Δ⁻_{ij}` across. -/
private noncomputable def sdp2_delta (σ : Fin n → Bool) (x : PairIdx n) :
    Matrix (Fin n) (Fin n) ℝ :=
  if σ x.1.1 = σ x.1.2 then deltaPlus x.1.1 x.1.2 else deltaMinus x.1.1 x.1.2

/-- The centred coefficient `(2w - 1) - α` of a pair that is an edge (`α = 1`) with probability
`w`, and a non-edge (`α = -1`) otherwise. -/
private noncomputable def sdp2_coef (w : ℝ) (b : Bool) : ℝ := (2 * w - 1) - if b then 1 else -1

/-- A sum over `i < j` is a sum over the type of the pairs. -/
private lemma sdp2_sum_pairIdx {M : Type*} [AddCommMonoid M] (F : Fin n × Fin n → M) :
    ∑ i, ∑ j ∈ Ioi i, F (i, j) = ∑ x : PairIdx n, F x.1 := by
  rw [← sdp_sum_pairs, sum_subtype (pairs n) (p := fun x : Fin n × Fin n => x.1 < x.2)
    (fun x => by simp)]

/-- The sum of the proof of Theorem 3, as a function of the edge indicators:
`Γ = ∑_{i<j, j ∈ S(i)} (2p - 1 - α⁺_{ij}) Δ⁺_{ij} + ∑_{i<j, j ∉ S(i)} (2q - 1 - α⁻_{ij}) Δ⁻_{ij}`.
-/
private lemma sdp2_gammaMatrix_eq (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (ω : PairIdx n → Bool) :
    gammaMatrix σ p q (graphOfFun ω) =
      ∑ x, sdp2_coef (pairWeight p q σ x.1) (ω x) • sdp2_delta σ x := by
  classical
  rw [gammaMatrix, certMatrix_eq_sum σ hσ, cMatrix,
    sdp2_sum_pairIdx (fun x => if σ x.1 = σ x.2 then (2 * p - 1) • deltaPlus x.1 x.2
      else (2 * q - 1) • deltaMinus x.1 x.2),
    sdp2_sum_pairIdx (fun x => if σ x.1 = σ x.2 then
      pairSign (graphOfFun ω) x.1 x.2 • deltaPlus x.1 x.2
      else pairSign (graphOfFun ω) x.1 x.2 • deltaMinus x.1 x.2), ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hα : pairSign (graphOfFun ω) x.1.1 x.1.2 = if ω x then 1 else -1 := by
    simp only [pairSign, graphOfFun_adj]
  unfold sdp2_coef sdp2_delta pairWeight
  rw [hα]
  split_ifs <;> rw [← sub_smul]

/-- The projection `Π Γ Π` is the sum over the pairs of `(2w - 1 - α) Π Δ Π`. -/
private lemma sdp2_proj_gammaMatrix (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (ω : PairIdx n → Bool) :
    S * gammaMatrix σ p q (graphOfFun ω) * S =
      ∑ x, sdp2_coef (pairWeight p q σ x.1) (ω x) • (S * sdp2_delta σ x * S) := by
  rw [sdp2_gammaMatrix_eq σ hσ, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun x _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The expectation of a function of the state of one pair. -/
private lemma sdp2_integral {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (x : PairIdx n) (f : Bool → ℝ) :
    ∫ ω, f (ω x) ∂(edgeMeasure p q σ) =
      pairWeight p q σ x.1 * f true + (1 - pairWeight p q σ x.1) * f false := by
  unfold edgeMeasure
  rw [MeasureTheory.integral_comp_eval (μ := pairBernoulli p q σ) (i := x) (f := f)
      (measurable_of_finite f).aestronglyMeasurable,
    MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
  simp [pairBernoulli_real_singleton hp hq]

/-- `E[2w - 1 - α] = 0`. -/
private lemma sdp2_coef_mean (w : ℝ) :
    w * sdp2_coef w true + (1 - w) * sdp2_coef w false = 0 := by
  simp only [sdp2_coef, ite_true, Bool.false_eq_true, ite_false]; ring

/-- `E[(2w - 1 - α)²] = 4 w (1 - w)`. -/
private lemma sdp2_coef_var (w : ℝ) :
    w * (sdp2_coef w true * sdp2_coef w true) +
      (1 - w) * (sdp2_coef w false * sdp2_coef w false) = 4 * w * (1 - w) := by
  simp only [sdp2_coef, ite_true, Bool.false_eq_true, ite_false]; ring

/-- `Δ⁺_{ij}` and `Δ⁻_{ij}` are symmetric. -/
private lemma sdp2_delta_transpose (σ : Fin n → Bool) (x : PairIdx n) :
    (sdp2_delta σ x)ᵀ = sdp2_delta σ x := by
  unfold sdp2_delta deltaPlus deltaMinus
  split_ifs <;> simp [transpose_vecMulVec]

open MeasureTheory ProbabilityTheory in
open scoped Matrix.Norms.L2Operator in
/-- The matrix Bernstein inequality (Theorem 5) for the projection `S Γ S` of `Γ`, a sum over the
pairs of independent centred matrices `(2w - 1 - α) S Δ S`, with `R` and `s ≥ σ²`, where
`σ² = ‖∑ 4 w (1 - w) (S Δ S)²‖`. -/
private lemma sdp2_bernstein {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < n) (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) {R s t : ℝ} (hR0 : 0 < R) (ht : 0 < t)
    (hR : ∀ x b, External.Tropp2012.lambdaMax
      (sdp2_coef (pairWeight p q σ x.1) b • (S * sdp2_delta σ x * S)) ≤ R)
    (hs : ‖∑ x : PairIdx n, (4 * pairWeight p q σ x.1 * (1 - pairWeight p q σ x.1)) •
      (S * sdp2_delta σ x * S * (S * sdp2_delta σ x * S))‖ ≤ s) :
    condProb p q σ (fun G => t ≤ External.Tropp2012.lambdaMax (S * gammaMatrix σ p q G * S)) ≤
      n * exp (-(t ^ 2 / 2) / (s + R * t / 3)) := by
  classical
  set e : Fin (Fintype.card (PairIdx n)) ≃ PairIdx n := (Fintype.equivFin (PairIdx n)).symm with he
  set D : PairIdx n → Matrix (Fin n) (Fin n) ℝ := fun x => S * sdp2_delta σ x * S with hD
  set Y : PairIdx n → Bool → Matrix (Fin n) (Fin n) ℝ :=
    fun x b => sdp2_coef (pairWeight p q σ x.1) b • D x with hY
  have hDt : ∀ x, (D x)ᵀ = D x := fun x => by
    simp only [hD, Matrix.transpose_mul, hS, sdp2_delta_transpose, Matrix.mul_assoc]
  have hmeasY : ∀ x, Measurable (Y x) := fun x => measurable_of_finite _
  have hindep : iIndepFun (fun k (ω : PairIdx n → Bool) => Y (e k) (ω (e k)))
      (edgeMeasure p q σ) :=
    ((iIndepFun_eval p q σ).comp Y hmeasY).precomp e.injective
  have hYY : ∀ x b i j, (Y x b * Y x b) i j =
      sdp2_coef (pairWeight p q σ x.1) b * sdp2_coef (pairWeight p q σ x.1) b *
        (D x * D x) i j := by
    intro x b i j
    simp only [hY, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hB := External.Tropp2012.matrixBernstein (μ := edgeMeasure p q σ) hn
    (fun k (ω : PairIdx n → Bool) => Y (e k) (ω (e k)))
    (fun k => (hmeasY _).comp (measurable_pi_apply _)) hindep
    (fun k ω => by
      simp only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hY,
        Matrix.transpose_smul, hDt])
    (fun k i j => Integrable.of_finite) (fun k i j => Integrable.of_finite)
    (fun k i j => by
      rw [sdp2_integral hp hq σ (e k) (fun b => Y (e k) b i j)]
      have := sdp2_coef_mean (pairWeight p q σ (e k).1)
      simp only [hY, Matrix.smul_apply, smul_eq_mul]
      linear_combination D (e k) i j * this)
    (fun k => Filter.Eventually.of_forall fun ω => hR (e k) (ω (e k))) ht.le
  have hvar : (Matrix.of fun i j => ∑ k, ∫ ω, (Y (e k) (ω (e k)) * Y (e k) (ω (e k))) i j
      ∂(edgeMeasure p q σ)) =
      ∑ x : PairIdx n, (4 * pairWeight p q σ x.1 * (1 - pairWeight p q σ x.1)) •
        (D x * D x) := by
    ext i j
    rw [Matrix.of_apply, Matrix.sum_apply, ← Equiv.sum_comp e]
    refine sum_congr rfl fun k _ => ?_
    rw [sdp2_integral hp hq σ (e k) (fun b => (Y (e k) b * Y (e k) b) i j)]
    simp only [hYY, Matrix.smul_apply, smul_eq_mul]
    linear_combination (D (e k) * D (e k)) i j * sdp2_coef_var (pairWeight p q σ (e k).1)
  rw [hvar] at hB
  have hsum : ∀ ω : PairIdx n → Bool,
      ∑ k, Y (e k) (ω (e k)) = S * gammaMatrix σ p q (graphOfFun ω) * S := by
    intro ω
    rw [sdp2_proj_gammaMatrix σ hσ, ← Equiv.sum_comp e]
  simp only [hsum] at hB
  rw [condProb_eq_edgeMeasure hp hq]
  refine hB.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg n))
  have h1 : 0 < R * t / 3 := by positivity
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-! ### The projections of the matrices of the pairs -/

/-- `yᵀ Δ⁺_{ij} y = (y_i - y_j)²`. -/
private lemma sdp2_quad_deltaPlus (i j : Fin n) (y : Fin n → ℝ) :
    y ⬝ᵥ (deltaPlus i j *ᵥ y) = (y i - y j) ^ 2 := by
  rw [deltaPlus, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul]
  simp only [sub_dotProduct, dotProduct_sub, single_dotProduct, dotProduct_single, one_mul,
    mul_one, smul_eq_mul]
  ring

/-- `yᵀ Δ⁻_{ij} y = -(y_i + y_j)²`. -/
private lemma sdp2_quad_deltaMinus (i j : Fin n) (y : Fin n → ℝ) :
    y ⬝ᵥ (deltaMinus i j *ᵥ y) = -(y i + y j) ^ 2 := by
  rw [deltaMinus, Matrix.neg_mulVec, dotProduct_neg, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul]
  simp only [add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single, one_mul,
    mul_one, smul_eq_mul]
  ring

/-- `(Δ⁺_{ij})² = 2 Δ⁺_{ij}` for `i ≠ j`. -/
private lemma sdp2_deltaPlus_sq {i j : Fin n} (hij : i ≠ j) :
    deltaPlus i j * deltaPlus i j = (2 : ℝ) • deltaPlus i j := by
  have h : (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (Pi.single i 1 - Pi.single j 1) = 2 := by
    simp only [sub_dotProduct, single_dotProduct, one_mul, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
    norm_num
  rw [deltaPlus, vecMulVec_mul_vecMulVec, h, vecMulVec_smul]

/-- `(Δ⁻_{ij})² = -2 Δ⁻_{ij}` for `i ≠ j`. -/
private lemma sdp2_deltaMinus_sq {i j : Fin n} (hij : i ≠ j) :
    deltaMinus i j * deltaMinus i j = (-2 : ℝ) • deltaMinus i j := by
  have h : (Pi.single i 1 + Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) = 2 := by
    simp only [add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
    norm_num
  rw [deltaMinus, neg_mul_neg, vecMulVec_mul_vecMulVec, h, vecMulVec_smul, smul_neg,
    neg_smul, neg_neg]

/-- `Q Q = Q`. -/
private lemma sdp2_projOne_mul_self (hn : 0 < n) : projOne n * projOne n = projOne n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i j
  simp only [projOne, onesMatrix, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `S (v vᵀ) S = (S v)(S v)ᵀ` for a symmetric `S`. -/
private lemma sdp2_proj_vecMulVec {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (v : Fin n → ℝ) :
    S * vecMulVec v v * S = vecMulVec (S *ᵥ v) (S *ᵥ v) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hS]

/-- The sum of the entries of `e_i - e_j` is `0`. -/
private lemma sdp2_sum_sub (i j : Fin n) :
    ∑ k, (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) k = 0 := by
  simp [Pi.single_apply]

/-- The sum of the entries of `e_i + e_j` is `2`. -/
private lemma sdp2_sum_add (i j : Fin n) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : Fin n → ℝ) k = 2 := by
  simp only [Pi.add_apply, Pi.single_apply, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  norm_num

/-- `Q Δ⁺_{ij} Q = 0`, from `Δ⁺_{ij} Q = 0` (proof of Lemma 12). -/
private lemma sdp2_projOne_deltaPlus (i j : Fin n) :
    projOne n * deltaPlus i j * projOne n = 0 := by
  have h : deltaPlus i j * projOne n = 0 := by
    rw [deltaPlus, vecMulVec_mul, ← mulVec_transpose, l11_projOne_isSymm.eq,
      l11_projOne_mulVec, sdp2_sum_sub, zero_div]
    ext; simp [vecMulVec_apply]
  rw [Matrix.mul_assoc, h, Matrix.mul_zero]

/-- `Q Δ⁻_{ij} Q = -(4/n) Q` (proof of Lemma 12). -/
private lemma sdp2_projOne_deltaMinus (i j : Fin n) :
    projOne n * deltaMinus i j * projOne n = (-(4 / n) : ℝ) • projOne n := by
  rw [deltaMinus, Matrix.mul_neg, Matrix.neg_mul, sdp2_proj_vecMulVec l11_projOne_isSymm.eq,
    l11_projOne_mulVec, sdp2_sum_add]
  ext k l
  simp only [projOne, onesMatrix, Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]
  ring

/-- `P Δ⁺_{ij} P = Δ⁺_{ij}` (proof of Lemma 13). -/
private lemma sdp2_projPerpOne_deltaPlus (i j : Fin n) :
    projPerpOne n * deltaPlus i j * projPerpOne n = deltaPlus i j := by
  have h : projPerpOne n *ᵥ (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ) =
      Pi.single i 1 - Pi.single j 1 := by
    rw [projPerpOne, Matrix.sub_mulVec, Matrix.one_mulVec, l11_projOne_mulVec, sdp2_sum_sub,
      zero_div]
    ext; simp
  rw [deltaPlus, sdp2_proj_vecMulVec l11_projPerpOne_isSymm.eq, h]

/-- `xᵀ Q x = (∑ x_i)²/n`. -/
private lemma sdp2_quad_projOne (x : Fin n → ℝ) :
    x ⬝ᵥ (projOne n *ᵥ x) = (∑ i, x i) ^ 2 / n := by
  rw [l11_projOne_mulVec]
  simp only [dotProduct, ← sum_mul]
  ring

/-- `0 ≤ xᵀ Q x ≤ xᵀ x`: the eigenvalues of `Q` are `0` and `1`. -/
private lemma sdp2_quad_projOne_mem (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (projOne n *ᵥ x) ∧ x ⬝ᵥ (projOne n *ᵥ x) ≤ x ⬝ᵥ x := by
  rw [sdp2_quad_projOne]
  refine ⟨by positivity, ?_⟩
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
  rw [card_univ, Fintype.card_fin] at h
  have hx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [hx]
  exact div_le_of_le_mul₀ (Nat.cast_nonneg n) (sum_nonneg fun i _ => sq_nonneg _)
    (by rw [mul_comm]; exact h)

/-- `Q` is positive semidefinite. -/
private lemma sdp2_projOne_posSemidef (hn : 0 < n) : (projOne n).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (projOne n)
  rwa [conjTranspose_eq_transpose_of_trivial, l11_projOne_isSymm.eq,
    sdp2_projOne_mul_self hn] at h

/-- `|P x|² ≤ |x|²`: `P` is a projection. -/
private lemma sdp2_projPerpOne_contract (x : Fin n → ℝ) :
    (projPerpOne n *ᵥ x) ⬝ᵥ (projPerpOne n *ᵥ x) ≤ x ⬝ᵥ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dotProduct]
  have hP : projPerpOne n *ᵥ (projPerpOne n *ᵥ x) = projPerpOne n *ᵥ x := by
    rw [Matrix.mulVec_mulVec]
    congr 1
    simp [projPerpOne, Matrix.sub_mul, Matrix.mul_sub, sdp2_projOne_mul_self hn]
  rw [dotProduct_mulVec, ← mulVec_transpose, l11_projPerpOne_isSymm.eq, hP, dotProduct_comm]
  have := (sdp2_quad_projOne_mem x).1
  rw [projPerpOne, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  linarith

/-- The entries of `P x` sum to `0`. -/
private lemma sdp2_sum_projPerpOne (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i, (projPerpOne n *ᵥ x) i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [projPerpOne, Matrix.sub_mulVec, Matrix.one_mulVec, l11_projOne_mulVec, Pi.sub_apply,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `xᵀ A² x = |A x|²` for a symmetric `A`. -/
private lemma sdp2_quad_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (x : Fin n → ℝ) :
    x ⬝ᵥ ((A * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA]

/-- The square of a symmetric matrix is positive semidefinite. -/
private lemma sdp2_sq_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    (A * A).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self A
  rwa [conjTranspose_eq_transpose_of_trivial, hA] at h

/-- The quadratic form of a sum of matrices. -/
private lemma sdp2_quad_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ ((∑ i ∈ s, A i) *ᵥ x) = ∑ i ∈ s, x ⬝ᵥ (A i *ᵥ x) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]

/-! ### The variance terms of Lemmas 12 and 13 -/

/-- `σ²` of Lemma 12: `∑_{i<j, j ∉ S(i)} E[(-(4/n)(2q - 1 - α⁻_{ij}) Q)²] = 16 q (1 - q) Q`, since
there are `n²/4` pairs across the communities. -/
private lemma sdp2_variance_one (hn : 0 < n) (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (p q : ℝ) :
    ∑ x : PairIdx n, (4 * pairWeight p q σ x.1 * (1 - pairWeight p q σ x.1)) •
      (projOne n * sdp2_delta σ x * projOne n * (projOne n * sdp2_delta σ x * projOne n)) =
      (16 * q * (1 - q)) • projOne n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hterm : ∀ x : PairIdx n, (4 * pairWeight p q σ x.1 * (1 - pairWeight p q σ x.1)) •
      (projOne n * sdp2_delta σ x * projOne n * (projOne n * sdp2_delta σ x * projOne n)) =
      if σ x.1.1 ≠ σ x.1.2 then (4 * q * (1 - q) * (16 / (n : ℝ) ^ 2)) • projOne n else 0 := by
    intro x
    unfold sdp2_delta pairWeight
    by_cases hs : σ x.1.1 = σ x.1.2
    · simp [hs, sdp2_projOne_deltaPlus]
    · simp only [hs, ite_false, ne_eq, not_false_eq_true, ite_true, sdp2_projOne_deltaMinus,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, sdp2_projOne_mul_self hn]
      congr 1
      field_simp
      ring
  have hcard : (4 : ℝ) * #(outPairs σ) = (n : ℝ) ^ 2 := by
    have hb := hσ
    simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hb
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v => σ v = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
    have h2 : 2 * #{v | σ v = false} = n := by omega
    have : 4 * #(outPairs σ) = n ^ 2 := by
      rw [card_outPairs]
      calc 4 * (#{v | σ v = true} * #{v | σ v = false}) =
          (2 * #{v | σ v = true}) * (2 * #{v | σ v = false}) := by ring
        _ = n ^ 2 := by rw [hb, h2, sq]
    exact_mod_cast this
  have hsum : ∑ x : PairIdx n, (if σ x.1.1 ≠ σ x.1.2 then
      (4 * q * (1 - q) * (16 / (n : ℝ) ^ 2)) • projOne n else 0) =
      ∑ x ∈ pairs n, if σ x.1 ≠ σ x.2 then
        (4 * q * (1 - q) * (16 / (n : ℝ) ^ 2)) • projOne n else 0 := by
    rw [sum_subtype (pairs n) (p := fun x : Fin n × Fin n => x.1 < x.2) (fun x => by simp)]
  have hout : ({x ∈ pairs n | σ x.1 ≠ σ x.2} : Finset (Fin n × Fin n)) = outPairs σ := by
    ext x; simp [outPairs]
  rw [sum_congr rfl fun x _ => hterm x, hsum, ← sum_filter, hout, sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  field_simp
  linear_combination q * (1 - q) * hcard

/-- The quadratic form of `C`, from its entries: `C = n(p - q) I + (1 - p - q) 11ᵀ - (p - q) g gᵀ`
for a balanced labelling. -/
private lemma sdp2_quad_cMatrix (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (cMatrix σ p q *ᵥ x) = n * (p - q) * (x ⬝ᵥ x) + (1 - p - q) * (∑ i, x i) ^ 2 -
      (p - q) * (signVector σ ⬝ᵥ x) ^ 2 := by
  classical
  have hC : cMatrix σ p q = (n * (p - q)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 - p - q) • vecMulVec (fun _ => 1) (fun _ => 1) -
        (p - q) • vecMulVec (signVector σ) (signVector σ) := by
    ext i j
    simp only [cMatrix_apply σ hσ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, Matrix.one_apply, smul_eq_mul, signVector]
    by_cases hij : i = j
    · subst hij
      cases σ i <;> simp <;> ring
    · cases hi : σ i <;> cases hj : σ j <;> simp [hij] <;> ring
  have h1 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ x = ∑ i, x i := by simp [dotProduct]
  rw [hC, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    op_smul_eq_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_comm x (fun _ => 1),
    dotProduct_comm x (signVector σ), h1]
  simp only [smul_eq_mul]
  ring

/-- `C` as a sum over the type of the pairs. -/
private lemma sdp2_cMatrix_eq (σ : Fin n → Bool) (p q : ℝ) :
    cMatrix σ p q = ∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then
      (2 * p - 1) • deltaPlus x.1.1 x.1.2 else (2 * q - 1) • deltaMinus x.1.1 x.1.2 := by
  rw [cMatrix, sdp2_sum_pairIdx (fun x => if σ x.1 = σ x.2 then (2 * p - 1) • deltaPlus x.1 x.2
      else (2 * q - 1) • deltaMinus x.1 x.2)]

/-- `M = ∑_{i<j, j ∈ S(i)} Δ⁺_{ij}`, the Laplacian of the two disjoint cliques on the communities,
has `xᵀ M x ≤ (n/2) xᵀ x` (proof of Lemma 13): `M = (n/2) I - (11ᵀ + g gᵀ)/2`. -/
private lemma sdp2_quad_cliques_le (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (x : Fin n → ℝ) :
    x ⬝ᵥ ((∑ y : PairIdx n, if σ y.1.1 = σ y.1.2 then deltaPlus y.1.1 y.1.2 else 0) *ᵥ x) ≤
      n / 2 * (x ⬝ᵥ x) := by
  have hM : (∑ y : PairIdx n, if σ y.1.1 = σ y.1.2 then deltaPlus y.1.1 y.1.2 else 0) =
      cMatrix σ 1 (1 / 2) := by
    rw [sdp2_cMatrix_eq]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> norm_num
  rw [hM, sdp2_quad_cMatrix σ hσ]
  nlinarith [sq_nonneg (∑ i, x i), sq_nonneg (signVector σ ⬝ᵥ x)]

/-- `∑_{i<j, j ∉ S(i)} -Δ⁻_{ij} = (n/2) I + J_off`, where `J_off` has the entries `1` across the
communities and `0` inside them, has `yᵀ (·) y ≤ (n/2) yᵀ y` for `y` orthogonal to `1` (proof of
Lemma 13): `J_off = (11ᵀ - g gᵀ)/2`. -/
private lemma sdp2_quad_across_le (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (y : Fin n → ℝ) (hy : ∑ i, y i = 0) :
    y ⬝ᵥ ((∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then 0 else -deltaMinus x.1.1 x.1.2) *ᵥ y) ≤
      n / 2 * (y ⬝ᵥ y) := by
  have hN : (∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then 0 else -deltaMinus x.1.1 x.1.2) =
      cMatrix σ (1 / 2) 0 := by
    rw [sdp2_cMatrix_eq]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> norm_num
  rw [hN, sdp2_quad_cMatrix σ hσ, hy]
  nlinarith [sq_nonneg (signVector σ ⬝ᵥ y)]

open scoped Matrix.Norms.L2Operator in
/-- `σ₁²` of Lemma 13: `‖∑_{i<j, j ∈ S(i)} 4 p (1 - p) (Δ⁺_{ij})²‖ = ‖4 p (1 - p) · 2M‖`, at most
`4 n p (1 - p)`. -/
private lemma sdp2_variance_within {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (hσ : σ ∈ balancedLabellings n) :
    ‖∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then (4 * p * (1 - p)) •
      (projPerpOne n * deltaPlus x.1.1 x.1.2 * projPerpOne n *
        (projPerpOne n * deltaPlus x.1.1 x.1.2 * projPerpOne n)) else 0‖ ≤
      4 * (n * p) * (1 - p) := by
  have hv : 0 ≤ 4 * p * (1 - p) := mul_nonneg (by linarith [hp.1]) (by linarith [hp.2])
  have hc : 0 ≤ 4 * (n * p) * (1 - p) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv
    linarith
  refine PosSemidef.l2_opNorm_le (posSemidef_sum _ fun x _ => ?_) hc fun y => ?_
  · split_ifs
    · refine (sdp2_sq_posSemidef ?_).smul hv
      rw [sdp2_projPerpOne_deltaPlus, deltaPlus, transpose_vecMulVec]
    · exact PosSemidef.zero
  · have hM : (∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then (4 * p * (1 - p)) •
        (projPerpOne n * deltaPlus x.1.1 x.1.2 * projPerpOne n *
          (projPerpOne n * deltaPlus x.1.1 x.1.2 * projPerpOne n)) else 0) =
        (4 * p * (1 - p) * 2) •
          ∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then deltaPlus x.1.1 x.1.2 else 0 := by
      rw [smul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [sdp2_projPerpOne_deltaPlus, sdp2_deltaPlus_sq x.2.ne, smul_smul]
      · rw [smul_zero]
    rw [hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (sdp2_quad_cliques_le σ hσ y)
      (by linarith : 0 ≤ 4 * p * (1 - p) * 2)
    linarith

open scoped Matrix.Norms.L2Operator in
/-- `σ₂²` of Lemma 13: `‖∑_{i<j, j ∉ S(i)} 4 q (1 - q) (P Δ⁻_{ij} P)²‖` is at most
`‖4 q (1 - q) P (∑_{i<j, j ∉ S(i)} -2 Δ⁻_{ij}) P‖`, which is at most `4 n q (1 - q)`.

The paper prints `-2M` for `P (∑_{i<j, j ∉ S(i)} -2 Δ⁻_{ij}) P`, a misprint of the sign: with `M`
the Laplacian of the two disjoint cliques on the communities, this matrix is exactly
`2M = n I - 11ᵀ - g gᵀ`, whose norm is `n`. -/
private lemma sdp2_variance_across (hn : 0 < n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) :
    ‖∑ x : PairIdx n, if σ x.1.1 = σ x.1.2 then 0 else (4 * q * (1 - q)) •
      (projPerpOne n * deltaMinus x.1.1 x.1.2 * projPerpOne n *
        (projPerpOne n * deltaMinus x.1.1 x.1.2 * projPerpOne n))‖ ≤
      4 * (n * q) * (1 - q) := by
  have hv : 0 ≤ 4 * q * (1 - q) := mul_nonneg (by linarith [hq.1]) (by linarith [hq.2])
  have hc : 0 ≤ 4 * (n * q) * (1 - q) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv
    linarith
  have hDt : ∀ i j : Fin n, (deltaMinus i j)ᵀ = deltaMinus i j := fun i j => by
    rw [deltaMinus, Matrix.transpose_neg, transpose_vecMulVec]
  have hPt : ∀ i j : Fin n, (projPerpOne n * deltaMinus i j * projPerpOne n)ᵀ =
      projPerpOne n * deltaMinus i j * projPerpOne n := fun i j => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, l11_projPerpOne_isSymm.eq, hDt,
      Matrix.mul_assoc]
  refine PosSemidef.l2_opNorm_le (posSemidef_sum _ fun x _ => ?_) hc fun y => ?_
  · split_ifs
    · exact PosSemidef.zero
    · exact (sdp2_sq_posSemidef (hPt _ _)).smul hv
  set z := projPerpOne n *ᵥ y with hz
  -- `yᵀ (P Δ⁻ P)² y ≤ (P y)ᵀ (Δ⁻)² (P y) = (P y)ᵀ (-2 Δ⁻) (P y)`
  have hterm : ∀ x : PairIdx n, y ⬝ᵥ ((if σ x.1.1 = σ x.1.2 then 0 else (4 * q * (1 - q)) •
      (projPerpOne n * deltaMinus x.1.1 x.1.2 * projPerpOne n *
        (projPerpOne n * deltaMinus x.1.1 x.1.2 * projPerpOne n))) *ᵥ y) ≤
      4 * q * (1 - q) * 2 *
        (z ⬝ᵥ ((if σ x.1.1 = σ x.1.2 then 0 else -deltaMinus x.1.1 x.1.2) *ᵥ z)) := by
    intro x
    split_ifs
    · simp
    · have h1 := sdp2_projPerpOne_contract (deltaMinus x.1.1 x.1.2 *ᵥ z)
      rw [← sdp2_quad_sq (hDt _ _), sdp2_deltaMinus_sq x.2.ne, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul] at h1
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sdp2_quad_sq (hPt _ _),
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hz, Matrix.neg_mulVec, dotProduct_neg]
      have := mul_le_mul_of_nonneg_left h1 hv
      linarith
  rw [sdp2_quad_sum]
  refine (sum_le_sum fun x _ => hterm x).trans ?_
  rw [← mul_sum, ← sdp2_quad_sum]
  have h2 := sdp2_quad_across_le σ hσ z (sdp2_sum_projPerpOne hn y)
  have h3 := mul_le_mul_of_nonneg_left (sdp2_projPerpOne_contract y)
    (by positivity : (0 : ℝ) ≤ n / 2)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : 0 ≤ 4 * q * (1 - q) * 2)
  linarith

open scoped Matrix.Norms.L2Operator in
/-- `σ² ≤ σ₁² + σ₂²` in Lemma 13, by the triangle inequality; the paper writes `σ² = σ₁² + σ₂²`. -/
private lemma sdp2_variance_perp (hn : 0 < n) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) :
    ‖∑ x : PairIdx n, (4 * pairWeight p q σ x.1 * (1 - pairWeight p q σ x.1)) •
      (projPerpOne n * sdp2_delta σ x * projPerpOne n *
        (projPerpOne n * sdp2_delta σ x * projPerpOne n))‖ ≤
      4 * (n * p) * (1 - p) + 4 * (n * q) * (1 - q) := by
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans
    (add_le_add (sdp2_variance_within hp σ hσ) (sdp2_variance_across hn hq σ hσ)))
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold sdp2_delta pairWeight
  split_ifs <;> simp

/-! ### Lemmas 12 and 13, and Theorem 3 -/

/-- `y_i² + y_j² ≤ yᵀ y` for `i ≠ j`. -/
private lemma sdp2_sq_add_sq_le {i j : Fin n} (hij : i ≠ j) (y : Fin n → ℝ) :
    y i ^ 2 + y j ^ 2 ≤ y ⬝ᵥ y := by
  classical
  have h := sum_le_univ_sum_of_nonneg (s := {i, j}) (f := fun k => y k ^ 2)
    (fun k => sq_nonneg (y k))
  rw [sum_pair hij] at h
  simpa [dotProduct, sq] using h

/-- `λ_max(-(4/n)(2q - 1 - α⁻_{ij}) Q) ≤ (4/n)(2 - 2q) = R` for a pair across the communities
(proof of Lemma 12); the matrix of a pair inside a community is `0`. -/
private lemma sdp2_lambdaMax_one {p q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (x : PairIdx n) (b : Bool) :
    External.Tropp2012.lambdaMax (sdp2_coef (pairWeight p q σ x.1) b •
      (projOne n * sdp2_delta σ x * projOne n)) ≤ 4 / n * (2 - 2 * q) := by
  have hR : 0 ≤ 4 / (n : ℝ) * (2 - 2 * q) := mul_nonneg (by positivity) (by linarith [hq.2])
  refine sSup_spectrum_le hR fun y => ?_
  have hyy : 0 ≤ y ⬝ᵥ y := (sdp2_quad_projOne_mem y).1.trans (sdp2_quad_projOne_mem y).2
  unfold sdp2_delta pairWeight
  split_ifs with hs
  · rw [sdp2_projOne_deltaPlus, smul_zero, Matrix.zero_mulVec, dotProduct_zero]
    exact mul_nonneg hR hyy
  · obtain ⟨h0, h1⟩ := sdp2_quad_projOne_mem y
    have hc : sdp2_coef q b * -(4 / n) ≤ 4 / n * (2 - 2 * q) := by
      have hn : 0 ≤ 4 / (n : ℝ) := by positivity
      cases b
      · simp only [sdp2_coef, Bool.false_eq_true, ite_false]
        nlinarith [mul_nonneg hn hq.1]
      · simp only [sdp2_coef, ite_true]
        linarith
    rw [sdp2_projOne_deltaMinus, smul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc h0).trans (mul_le_mul_of_nonneg_left h1 hR)

/-- `R₁` of Lemma 13: `λ_max((2p - 1 - α⁺_{ij}) Δ⁺_{ij}) ≤ 4p`. -/
private lemma sdp2_lambdaMax_within {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {i j : Fin n}
    (hij : i ≠ j) (b : Bool) :
    External.Tropp2012.lambdaMax (sdp2_coef p b • deltaPlus i j) ≤ 4 * p := by
  refine sSup_spectrum_le (by linarith [hp.1]) fun y => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sdp2_quad_deltaPlus]
  have hc : sdp2_coef p b ≤ 2 * p := by
    cases b <;> simp only [sdp2_coef, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  have hy := sdp2_sq_add_sq_le hij y
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (y i - y j))
  have h2 : (y i - y j) ^ 2 ≤ 2 * (y ⬝ᵥ y) := by nlinarith [sq_nonneg (y i + y j)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [hp.1] : 0 ≤ 2 * p)
  linarith

/-- `R₂` of Lemma 13:
`λ_max((2q - 1 - α⁻_{ij}) P Δ⁻_{ij} P) ≤ λ_max((2q - 1 - α⁻_{ij}) Δ⁻_{ij}) ≤ 4`. -/
private lemma sdp2_lambdaMax_across {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {i j : Fin n}
    (hij : i ≠ j) (b : Bool) :
    External.Tropp2012.lambdaMax
      (sdp2_coef q b • (projPerpOne n * deltaMinus i j * projPerpOne n)) ≤ 4 := by
  refine sSup_spectrum_le (by norm_num) fun y => ?_
  have hquad : ∀ z : Fin n → ℝ, z ⬝ᵥ ((sdp2_coef q b • deltaMinus i j) *ᵥ z) ≤ 4 * (z ⬝ᵥ z) := by
    intro z
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sdp2_quad_deltaMinus]
    have hc : -sdp2_coef q b ≤ 2 := by
      cases b <;> simp only [sdp2_coef, Bool.false_eq_true, ite_false, ite_true] <;>
        linarith [hq.1]
    have hz := sdp2_sq_add_sq_le hij z
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (z i + z j))
    nlinarith [sq_nonneg (z i - z j)]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, l11_projPerpOne_isSymm.dotProduct_conj_mulVec]
  refine (hquad _).trans ?_
  linarith [sdp2_projPerpOne_contract y]

/-- `λ_max ≤ R = max(R₁, R₂) = 4` for the terms of `Γ^{⊥1}` (proof of Lemma 13). -/
private lemma sdp2_lambdaMax_perp {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (x : PairIdx n) (b : Bool) :
    External.Tropp2012.lambdaMax (sdp2_coef (pairWeight p q σ x.1) b •
      (projPerpOne n * sdp2_delta σ x * projPerpOne n)) ≤ 4 := by
  unfold sdp2_delta pairWeight
  split_ifs with hs
  · rw [sdp2_projPerpOne_deltaPlus]
    exact (sdp2_lambdaMax_within hp x.2.ne b).trans (by linarith [hp.2])
  · exact sdp2_lambdaMax_across hq x.2.ne b

/-- `c log n / n → 0` for `n = 2m`. -/
private lemma sdp2_eventually_lt (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, c * log (2 * m) / (2 * m) < δ := by
  have h0 : Tendsto (fun x : ℝ => c * (log x / x)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h.const_mul c
  have h2 : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [(h0.comp h2).eventually (gt_mem_nhds hδ)] with m hm
  rw [mul_div_assoc]
  exact hm

open External.Tropp2012 in
/-- **Lemma 12** (`lemma:proj1`), with a margin: for `0 ≤ η ≤ 1/2` and `n` big enough,
`P((1 - η)(n - 2β log n) ≤ λ_max(Γ^1)) < n^{-ε}` for some `ε > 0`. The paper states the case `η = 0`
(`lemma12`); the computation is the paper's, the matrix Bernstein inequality with `t` multiplied by
`1 - η`, and Lemma 11 needs `η > 0` (`lemma11_margin`). -/
theorem lemma12_margin {α β η : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => (1 - η) * (2 * m - 2 * β * log (2 * m)) ≤
        lambdaMax (gammaOne α β m G)) < (2 * m : ℝ) ^ (-ε) := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 160, sdp2_eventually_lt β (δ := 1 / 4) (by norm_num)]
    with m hm h14
  have hm0 : 0 < 2 * m := by omega
  have hmR : (160 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hqeq : edgeProb β (2 * m) = β * log (2 * m) / (2 * m) := by
    rw [edgeProb, min_eq_right] <;> push_cast
    · rfl
    · linarith
  set q := edgeProb β (2 * m) with hqdef
  rw [← hqeq] at h14
  -- `t = (1 - η)(n - 2β log n) = (1 - η) n(1 - 2q)`
  have ht : 2 * (m : ℝ) - 2 * β * log (2 * m) = 2 * m * (1 - 2 * q) := by
    rw [hqeq]; field_simp
  have ht0 : 0 < (1 - η) * (2 * (m : ℝ) * (1 - 2 * q)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hq1 : 0 ≤ q := hq.1
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; rfl
  -- the matrix Bernstein inequality with `R = (4/n)(2 - 2q)` and `σ² = 16 q (1 - q)`
  have hB := sdp2_bernstein (n := 2 * m) (S := projOne (2 * m)) hp hq hm0 (stdLabelling m)
    (stdLabelling_mem m) l11_projOne_isSymm
    (R := 4 / ((2 * m : ℕ) : ℝ) * (2 - 2 * q)) (s := 16 * q * (1 - q))
    (t := (1 - η) * (2 * m * (1 - 2 * q)))
    (by rw [hcast]; exact mul_pos (by positivity) (by linarith)) ht0
    (sdp2_lambdaMax_one hq (stdLabelling m)) (by
      have hv : 0 ≤ 16 * q * (1 - q) := mul_nonneg (by linarith) (by linarith [hq.2])
      rw [sdp2_variance_one hm0 _ (stdLabelling_mem m)]
      refine PosSemidef.l2_opNorm_le ((sdp2_projOne_posSemidef hm0).smul hv) hv fun y => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sdp2_quad_projOne_mem y).2 hv)
  rw [hcast] at hB
  rw [ht]
  refine lt_of_le_of_lt hB ?_
  -- the exponent is at most `-n²/224`
  have hD0 : 0 < 16 * q * (1 - q) + 4 / (2 * (m : ℝ)) * (2 - 2 * q) *
      ((1 - η) * (2 * m * (1 - 2 * q))) / 3 := by
    have h1 : 0 ≤ 16 * q * (1 - q) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < 4 / (2 * (m : ℝ)) * (2 - 2 * q) * ((1 - η) * (2 * m * (1 - 2 * q))) / 3 :=
      div_pos (mul_pos (mul_pos (by positivity) (by linarith)) ht0) (by norm_num)
    linarith
  have hD : 16 * q * (1 - q) + 4 / (2 * (m : ℝ)) * (2 - 2 * q) *
      ((1 - η) * (2 * m * (1 - 2 * q))) / 3 ≤ 7 := by
    have h1 : 4 / (2 * (m : ℝ)) * (2 - 2 * q) * ((1 - η) * (2 * m * (1 - 2 * q))) / 3 =
        4 / 3 * ((1 - η) * ((2 - 2 * q) * (1 - 2 * q))) := by
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp
    have h2 : (1 - η) * ((2 - 2 * q) * (1 - 2 * q)) ≤ (2 - 2 * q) * (1 - 2 * q) :=
      mul_le_of_le_one_left (mul_nonneg (by linarith) (by linarith)) (by linarith)
    rw [h1]
    nlinarith
  have hexp : -(((1 - η) * (2 * (m : ℝ) * (1 - 2 * q))) ^ 2 / 2) /
      (16 * q * (1 - q) + 4 / (2 * (m : ℝ)) * (2 - 2 * q) *
        ((1 - η) * (2 * m * (1 - 2 * q))) / 3) ≤ -((2 * (m : ℝ)) ^ 2 / 224) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hD0]
    have h1 : 2 * (m : ℝ) / 4 ≤ (1 - η) * (2 * (m : ℝ) * (1 - 2 * q)) := by
      have h3 : (2 * (m : ℝ)) * (1 / 2) ≤ 2 * (m : ℝ) * (1 - 2 * q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 := mul_le_mul (by linarith : 1 / 2 ≤ 1 - η) h3 (by positivity) (by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (2 * (m : ℝ)) ^ 2 / 224)
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) (by positivity)) ?_
  -- `n e^{-n²/224} < 1/n` for `n ≥ 320`
  have hx := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ)) ^ 2 / 224)
  have hbig : (2 * (m : ℝ)) ^ 2 < exp ((2 * (m : ℝ)) ^ 2 / 224) := by
    have h320 : (320 : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  have hm2 : 0 < 2 * (m : ℝ) := by linarith
  rw [rpow_neg_one, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), inv_mul_eq_div,
    lt_div_iff₀ hm2]
  nlinarith

open External.Tropp2012 in
/-- **Lemma 12** (`lemma:proj1`): for `n` big enough, `P(n - 2β log n ≤ λ_max(Γ^1)) < n^{-ε}`
for some `ε > 0`. -/
theorem lemma12 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => 2 * m - 2 * β * log (2 * m) ≤ lambdaMax (gammaOne α β m G)) <
        (2 * m : ℝ) ^ (-ε) := by
  simpa only [sub_zero, one_mul] using lemma12_margin hβ hβα le_rfl (by norm_num)

open External.Tropp2012 in
/-- **Lemma 13** (`lemma:projorth1`), with a margin: if `0 ≤ η < 1` and
`(1 - η)² (α - β)² > 8(α + β) + (8/3)(α - β)`, then
`P(λ_max(Γ^{⊥1}) ≥ (1 - η)(α - β) log n) < n^{-ε}` for some `ε > 0`, for every `n` at which
`α log n / n ≤ 1`. The paper states the case `η = 0` (`lemma13`); the computation is the paper's,
the matrix Bernstein inequality with `R = 4`, `σ² ≤ σ₁² + σ₂²` and `t` multiplied by `1 - η`, and
Lemma 11 needs `η > 0` (`lemma11_margin`).

The last display of the paper's proof prints `Γ₂^{⊥1}`, the part of the pairs across the
communities, for `Γ^{⊥1}`. -/
theorem lemma13_margin {α β η : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (1 - η) ^ 2 * (α - β) ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, 0 < m → α * log (2 * m) ≤ 2 * m →
      stdProb α β m (fun G => (1 - η) * ((α - β) * log (2 * m)) ≤
        lambdaMax (gammaPerpOne α β m G)) < (2 * m : ℝ) ^ (-ε) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  have hD0 : 0 < 8 * (α + β) + 8 / 3 * (α - β) := by linarith
  -- the exponent `r > 1`
  set r := (1 - η) ^ 2 * (α - β) ^ 2 / (8 * (α + β) + 8 / 3 * (α - β)) with hr
  have hr1 : 1 < r := (one_lt_div hD0).2 h
  refine ⟨(r - 1) / 2, by linarith, fun m hm hαm => ?_⟩
  have hm0 : 0 < 2 * m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 0 < 2 * (m : ℝ) := by linarith
  have hL : 0 < log (2 * (m : ℝ)) := log_pos (by linarith)
  have hp := edgeProb_mem_Icc hα.le (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; rfl
  -- `n p = α log n` and `n q = β log n`
  have hnp : ((2 * m : ℕ) : ℝ) * edgeProb α (2 * m) = α * log (2 * m) := by
    rw [edgeProb, hcast, min_eq_right ((div_le_one hm2).2 hαm)]
    field_simp
  have hnq : ((2 * m : ℕ) : ℝ) * edgeProb β (2 * m) = β * log (2 * m) := by
    have : β * log (2 * (m : ℝ)) ≤ 2 * m :=
      (mul_le_mul_of_nonneg_right hβα.le hL.le).trans hαm
    rw [edgeProb, hcast, min_eq_right ((div_le_one hm2).2 this)]
    field_simp
  have ht1 : 0 < (α - β) * log (2 * (m : ℝ)) := mul_pos (by linarith) hL
  have ht0 : 0 < (1 - η) * ((α - β) * log (2 * (m : ℝ))) := mul_pos (by linarith) ht1
  -- the matrix Bernstein inequality with `R = 4` and
  -- `σ² ≤ 4 α log n (1 - p) + 4 β log n (1 - q)`
  have hB := sdp2_bernstein (n := 2 * m) (S := projPerpOne (2 * m)) hp hq hm0 (stdLabelling m)
    (stdLabelling_mem m) l11_projPerpOne_isSymm (R := 4) (by norm_num) ht0
    (sdp2_lambdaMax_perp hp hq (stdLabelling m))
    (sdp2_variance_perp hm0 hp hq _ (stdLabelling_mem m))
  rw [hnp, hnq, hcast] at hB
  refine lt_of_le_of_lt hB ?_
  set p := edgeProb α (2 * m) with hpdef
  set q := edgeProb β (2 * m) with hqdef
  set L := log (2 * (m : ℝ)) with hLdef
  have hs0 : 0 ≤ 4 * (α * L) * (1 - p) + 4 * (β * L) * (1 - q) := by
    have h1 := mul_nonneg (mul_nonneg hα.le hL.le) (sub_nonneg.2 hp.2)
    have h2 := mul_nonneg (mul_nonneg hβ hL.le) (sub_nonneg.2 hq.2)
    linarith
  have hden : 0 < 4 * (α * L) * (1 - p) + 4 * (β * L) * (1 - q) +
      4 * ((1 - η) * ((α - β) * L)) / 3 := by
    linarith
  -- the exponent is at most `-r log n`
  have hexp : -(((1 - η) * ((α - β) * L)) ^ 2 / 2) /
      (4 * (α * L) * (1 - p) + 4 * (β * L) * (1 - q) + 4 * ((1 - η) * ((α - β) * L)) / 3) ≤
        -(r * L) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
    have hle : 4 * (α * L) * (1 - p) + 4 * (β * L) * (1 - q) + 4 * ((1 - η) * ((α - β) * L)) / 3 ≤
        (8 * (α + β) + 8 / 3 * (α - β)) * L / 2 := by
      have h1 := mul_nonneg (mul_nonneg hα.le hL.le) hp.1
      have h2 := mul_nonneg (mul_nonneg hβ hL.le) hq.1
      have h3 := mul_nonneg hη0 ht1.le
      linarith
    have hr' : r * (8 * (α + β) + 8 / 3 * (α - β)) = (1 - η) ^ 2 * (α - β) ^ 2 :=
      div_mul_cancel₀ _ hD0.ne'
    calc r * L * (4 * (α * L) * (1 - p) + 4 * (β * L) * (1 - q) + 4 * ((1 - η) * ((α - β) * L)) / 3)
        ≤ r * L * ((8 * (α + β) + 8 / 3 * (α - β)) * L / 2) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (by linarith) hL.le)
      _ = r * (8 * (α + β) + 8 / 3 * (α - β)) * L ^ 2 / 2 := by ring
      _ = ((1 - η) * ((α - β) * L)) ^ 2 / 2 := by rw [hr']; ring
  calc 2 * (m : ℝ) * exp (-(((1 - η) * ((α - β) * L)) ^ 2 / 2) /
        (4 * (α * L) * (1 - p) + 4 * (β * L) * (1 - q) + 4 * ((1 - η) * ((α - β) * L)) / 3))
      ≤ 2 * (m : ℝ) * exp (-(r * L)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp) hm2.le
    _ = exp (L * (1 - r)) := by
        nth_rw 1 [← exp_log hm2]
        rw [← hLdef, ← exp_add]; ring_nf
    _ < exp (L * (-((r - 1) / 2))) := by
        refine exp_lt_exp.2 (mul_lt_mul_of_pos_left ?_ hL)
        linarith
    _ = (2 * m : ℝ) ^ (-((r - 1) / 2)) := by rw [rpow_def_of_pos hm2]

open External.Tropp2012 in
/-- **Lemma 13** (`lemma:projorth1`): if `(α - β)² > 8(α + β) + (8/3)(α - β)`, then
`P(λ_max(Γ^{⊥1}) ≥ (α - β) log n) < n^{-ε}` for some `ε > 0`, for every `n` at which
`α log n / n ≤ 1`. -/
theorem lemma13 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, 0 < m → α * log (2 * m) ≤ 2 * m →
      stdProb α β m (fun G => (α - β) * log (2 * m) ≤ lambdaMax (gammaPerpOne α β m G)) <
        (2 * m : ℝ) ^ (-ε) := by
  simpa only [sub_zero, one_mul] using lemma13_margin hβ hβα le_rfl one_pos (by simpa using h)

/-- The dual certificate of Theorem 3: under its condition, condition (21) holds with high
probability, given the standard labelling. Lemmas 12 and 13 give the hypotheses of Lemma 11, with a
margin `η > 0` that the strict inequality allows (`lemma12_margin`, `lemma13_margin`,
`lemma11_margin`). -/
theorem condition21_tendsto {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    Tendsto (fun m => stdProb α β m
        (Condition21 (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 1) := by
  -- the margin: `(1 - η)² (α - β)²` is still greater than `8(α + β) + (8/3)(α - β)`
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      8 * (α + β) + 8 / 3 * (α - β) < (1 - η) ^ 2 * (α - β) ^ 2 := by
    have hsq : 0 < (α - β) ^ 2 := pow_pos (sub_pos.2 hβα) 2
    set r := ((α - β) ^ 2 - (8 * (α + β) + 8 / 3 * (α - β))) / (4 * (α - β) ^ 2) with hr
    have hr0 : 0 < r := div_pos (sub_pos.2 h) (by positivity)
    have hr1 : r * (4 * (α - β) ^ 2) = (α - β) ^ 2 - (8 * (α + β) + 8 / 3 * (α - β)) :=
      div_mul_cancel₀ _ (by positivity)
    refine ⟨min (1 / 2) r, lt_min (by norm_num) hr0, min_le_left _ _, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) r) hsq.le
    have h2 := mul_nonneg (sq_nonneg (min (1 / 2) r)) hsq.le
    linarith
  obtain ⟨ε₁, hε₁, h12⟩ := lemma12_margin hβ hβα hη0.le hη1
  obtain ⟨ε₂, hε₂, h13⟩ := lemma13_margin hβ hβα hη0.le (by linarith) hη
  exact lemma11_margin hβ hβα hη0 ⟨min ε₁ ε₂, lt_min hε₁ hε₂, by
    filter_upwards [h12, eventually_ge_atTop 1, sdp2_eventually_lt α one_pos] with m h1 hm hαm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm2 : 0 < 2 * (m : ℝ) := by linarith
    refine ⟨h1.trans_le ?_, (h13 m hm ((div_lt_one hm2).1 hαm).le).trans_le ?_⟩
    · exact rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _))
    · exact rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right _ _))⟩

/-- **Theorem 3** (`theorem:main_SDP_provenintheappendix`) given the standard labelling: if
`(α - β)² > 8(α + β) + (8/3)(α - β)`, the SDP (17) has the unique solution `g gᵀ` with high
probability. The proof is the paper's: Lemmas 11, 12 and 13 give condition (21)
(`condition21_tendsto`), which is condition (18), and Lemma 6 applies.

The paper concludes that full recovery is possible in polynomial time, since a semidefinite program
can be solved in polynomial time; the clause "in polynomial time" is not part of this statement. -/
theorem theorem3_std {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    Tendsto (fun m => stdProb α β m (fun G => SDPUniqueSolution (sdpMatrix G)
        (vecMulVec (signVector (stdLabelling m)) (signVector (stdLabelling m)))))
      atTop (𝓝 1) := by
  have hα : 0 ≤ α := by linarith
  -- condition (21) is condition (18), and Lemma 6 applies
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (condition21_tendsto hβ hβα h)
    tendsto_const_nhds ?_
    (Eventually.of_forall fun m =>
      condProb_le_one (edgeProb_mem_Icc hα _) (edgeProb_mem_Icc hβ _) _ _)
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine condProb_mono (edgeProb_mem_Icc hα _) (edgeProb_mem_Icc hβ _) _ fun G hG => ?_
  obtain ⟨hpsd, hlam⟩ :=
    (condition21_iff (stdLabelling m) (stdLabelling_mem m) (by omega) _ _ G).1 hG
  exact lemma6 (stdLabelling m) (stdLabelling_mem m) (by omega) G hpsd hlam

end Abbe2016
