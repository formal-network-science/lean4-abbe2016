module

public import Abbe2016.SDP.Decomposition
public import Abbe2016.Model.Asymptotics
public import Abbe2016.External.FeigeOfek2005.SpectralNorm

/-! # The dual certificate of the semidefinite relaxation at the threshold

For `α > β ≥ 0` with `f(α, β) > 1`, condition (21) holds with high probability
(`sharp_certificate`): the certificate matrix `2 L_SBM + 11ᵀ` of Lemma 6 is positive semidefinite
with a positive second smallest eigenvalue, up to the information-theoretic threshold. The result is
Theorem 2 of Hajek, Wu and Xu (2016) and Corollary 3.15 of Bandeira (2018), cited at the theorem;
the argument is that of Hajek, Wu and Xu, with Feige and Ofek's theorem in place of their Theorem 5:

- the quadratic form of `2 L_SBM + 11ᵀ` on the orthogonal complement of `g` is bounded below by
  `2 (min_i δ_i - ‖A - E A‖) |v|²`, where `δ_i = (D⁺)_{ii} - (D⁻)_{ii}`
  (`l11_condition21_of_bounds`);
- Chernoff's bound for the degrees of a vertex (`l11_degree_tail`) gives `min_i δ_i ≥ η log n`
  (`l11_min_degree`) and degrees of order `log n` (`l11_max_degree`) with high probability;
- the theorem of Feige and Ofek then gives `‖A - E A‖ = O(√(log n))` (`l11_opNorm_sub_le`). -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Filter Topology Real

variable {n : ℕ}

/-! ### The quadratic form of the certificate matrix -/

/-- The entries of `2 L_SBM + 11ᵀ` in matrix form: `2 diag(δ) - 2 A + 11ᵀ`, where
`δ_i = (D⁺)_{ii} - (D⁻)_{ii}`. -/
theorem l11_certMatrix_eq (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    certMatrix σ G = (2 : ℝ) • diagonal (fun i => degPlus σ G i i - degMinus σ G i i) -
      (2 : ℝ) • adjMatrix G + vecMulVec (fun _ => 1) (fun _ => 1) := by
  ext i j
  simp only [certMatrix, sbmLaplacian, onesMatrix, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, vecMulVec_apply, diagonal_apply, smul_eq_mul, mul_one]
  by_cases hij : i = j
  · subst hij; simp only [ite_true, nsmul_eq_mul, Nat.cast_ofNat]; ring
  · simp [hij, degPlus, degMinus]

/-- `xᵀ (2 L_SBM + 11ᵀ) x = 2 ∑ δ_i x_i² - 2 xᵀ A x + (∑ x_i)²`. -/
theorem l11_quad_certMatrix (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    x ⬝ᵥ (certMatrix σ G *ᵥ x) =
      2 * ∑ i, (degPlus σ G i i - degMinus σ G i i) * x i ^ 2 - 2 * (x ⬝ᵥ (adjMatrix G *ᵥ x)) +
        (∑ i, x i) ^ 2 := by
  have h1 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ x = ∑ i, x i := by simp [dotProduct]
  have h2 : x ⬝ᵥ (diagonal (fun i => degPlus σ G i i - degMinus σ G i i) *ᵥ x) =
      ∑ i, (degPlus σ G i i - degMinus σ G i i) * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [l11_certMatrix_eq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, h2, dotProduct_comm x (fun _ => 1), h1]
  simp only [smul_eq_mul]
  ring

/-- The expectation `E A` of the adjacency matrix: `p` inside the communities, `q` across, and `0`
on the diagonal. -/
def l11_meanAdj (σ : Fin n → Bool) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else pairWeight p q σ (i, j)

/-- `xᵀ (E A) x = ((p + q)/2) (∑ x_i)² + ((p - q)/2) (gᵀ x)² - p |x|²`, from
`E A = ((p + q)/2) 11ᵀ + ((p - q)/2) g gᵀ - p I`. -/
theorem l11_quad_meanAdj (σ : Fin n → Bool) (p q : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (l11_meanAdj σ p q *ᵥ x) = (p + q) / 2 * (∑ i, x i) ^ 2 +
      (p - q) / 2 * (signVector σ ⬝ᵥ x) ^ 2 - p * (x ⬝ᵥ x) := by
  have hE : l11_meanAdj σ p q = ((p + q) / 2) • vecMulVec (fun _ => 1) (fun _ => 1) +
      ((p - q) / 2) • vecMulVec (signVector σ) (signVector σ) -
        p • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [l11_meanAdj, Matrix.of_apply, pairWeight, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul, signVector]
    by_cases hij : i = j
    · subst hij
      cases σ i <;> simp <;> ring
    · cases hi : σ i <;> cases hj : σ j <;> simp [hij] <;> ring
  have h1 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ x = ∑ i, x i := by simp [dotProduct]
  rw [hE, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    op_smul_eq_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_comm x (fun _ => 1),
    dotProduct_comm x (signVector σ), h1]
  simp only [smul_eq_mul]
  ring

open scoped Matrix.Norms.L2Operator in
/-- `|xᵀ M x| ≤ ‖M‖ |x|²` for the spectral norm. -/
theorem l11_abs_quad_le (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x with hy
  set z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M *ᵥ x) with hz
  have h1 : ‖z‖ ≤ ‖M‖ * ‖y‖ := Matrix.l2_opNorm_mulVec M y
  have h2 : x ⬝ᵥ (M *ᵥ x) = inner ℝ z y := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, hy, hz]
  have h3 : x ⬝ᵥ x = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, hy]
  rw [h2, h3]
  calc |inner ℝ z y| ≤ ‖z‖ * ‖y‖ := abs_real_inner_le_norm z y
    _ ≤ ‖M‖ * ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
    _ = ‖M‖ * ‖y‖ ^ 2 := by ring

/-- The certificate matrix is symmetric. -/
theorem l11_certMatrix_transpose (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    (certMatrix σ G)ᵀ = certMatrix σ G := by
  have hA : (adjMatrix G)ᵀ = adjMatrix G := by
    ext i j
    simp only [adjMatrix, transpose_apply, Matrix.of_apply]
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · simpa [h] using fun h' : G.Adj j i => h h'.symm
  rw [l11_certMatrix_eq, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, diagonal_transpose, hA, transpose_vecMulVec]

/-- Condition (21) is the positivity of the quadratic form of `C - Γ = 2 L_SBM + 11ᵀ` on the nonzero
vectors orthogonal to `g`: since `(2 L_SBM + 11ᵀ) g = 0`, the form takes the same value at `x` and
at its projection on the orthogonal complement of `g`. -/
theorem l11_condition21_of_pos (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 0 < n)
    (p q : ℝ) (G : SimpleGraph (Fin n))
    (h : ∀ x : Fin n → ℝ, x ≠ 0 → signVector σ ⬝ᵥ x = 0 → 0 < x ⬝ᵥ (certMatrix σ G *ᵥ x)) :
    Condition21 σ p q G := by
  have hCG : cMatrix σ p q - gammaMatrix σ p q G = certMatrix σ G := by
    rw [gammaMatrix, sub_sub_cancel]
  unfold Condition21
  rw [hCG]
  refine ⟨.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, h⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact l11_certMatrix_transpose σ G
  set M := certMatrix σ G with hM
  set g := signVector σ with hg
  have hMt : M.IsSymm := l11_certMatrix_transpose σ G
  have hMg : M *ᵥ g = 0 := sdp_certMatrix_mulVec_signVector σ hσ G
  have hgg : g ⬝ᵥ g = n := by simp [hg, dotProduct, sdp_signVector_mul_self]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- `x = y + t g` with `y` orthogonal to `g`, and `xᵀ M x = yᵀ M y`
  set t := (g ⬝ᵥ x) / n with ht
  set y := x - t • g with hy
  have hgy : g ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, hgg, smul_eq_mul, ht, div_mul_cancel₀ _ hn', sub_self]
  have hMy : M *ᵥ y = M *ᵥ x := by
    rw [hy, Matrix.mulVec_sub, Matrix.mulVec_smul, hMg, smul_zero, sub_zero]
  have hq : y ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (M *ᵥ x) := by
    rw [hMy, hy, sub_dotProduct, smul_dotProduct, hMt.dotProduct_mulVec_comm (x := g), hMg,
      dotProduct_zero, smul_zero, sub_zero]
  rw [star_trivial, ← hq]
  rcases eq_or_ne y 0 with hy0 | hy0
  · rw [hy0, zero_dotProduct]
  · exact (h y hy0 hgy).le

open scoped Matrix.Norms.L2Operator in
/-- The deterministic part of the certificate: for a balanced labelling, `0 ≤ p`, `p + q ≤ 1`, if
`δ_i ≥ c` for every vertex `i` and `‖A - E A‖ < c`, then condition (21) holds. For `v` orthogonal
to `g`,
`vᵀ (2 L_SBM + 11ᵀ) v = 2 ∑ δ_i v_i² - 2 vᵀ (A - E A) v + 2 p |v|² + (1 - (p + q)) (1ᵀ v)²`,
at least `2 (c - ‖A - E A‖) |v|²`; and `(2 L_SBM + 11ᵀ) g = 0`. -/
theorem l11_condition21_of_bounds (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 0 < n)
    {p q c : ℝ} (hp : 0 ≤ p) (hpq : p + q ≤ 1) (G : SimpleGraph (Fin n))
    (hδ : ∀ i, c ≤ degPlus σ G i i - degMinus σ G i i)
    (hA : ‖adjMatrix G - l11_meanAdj σ p q‖ < c) : Condition21 σ p q G := by
  refine l11_condition21_of_pos σ hσ hn p q G fun x hx0 hgx => ?_
  have hpos : 0 < x ⬝ᵥ x := by
    have := dotProduct_star_self_pos_iff.2 hx0
    simpa using this
  have h1 := l11_quad_certMatrix σ G x
  have h2 := l11_quad_meanAdj σ p q x
  have h3 := (le_abs_self _).trans (l11_abs_quad_le (adjMatrix G - l11_meanAdj σ p q) x)
  rw [Matrix.sub_mulVec, dotProduct_sub] at h3
  rw [hgx] at h2
  have h4 : c * (x ⬝ᵥ x) ≤ ∑ i, (degPlus σ G i i - degMinus σ G i i) * x i ^ 2 := by
    rw [dotProduct, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg _)
  have h5 : 0 ≤ p * (x ⬝ᵥ x) := mul_nonneg hp hpos.le
  have h6 : 0 ≤ (1 - (p + q)) * (∑ i, x i) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h7 : 0 < (c - ‖adjMatrix G - l11_meanAdj σ p q‖) * (x ⬝ᵥ x) :=
    mul_pos (by linarith) hpos
  rw [h1]
  nlinarith

/-! ### Chernoff's bound for the degrees of a vertex -/

/-- `(D⁺)_{jj}` is the number of neighbours of `j` among the other vertices of its community. -/
theorem l11_degPlus_eq (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (j : Fin n) :
    degPlus σ G j j = nbrsIn G j (({u | σ u = σ j} : Finset (Fin n)).erase j) := by
  classical
  simp only [degPlus, diagonal_apply_eq, nbrsIn]
  norm_cast
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨h, hσ⟩; exact ⟨⟨(G.ne_of_adj h).symm, hσ.symm⟩, h⟩
  · rintro ⟨⟨_, hσ⟩, h⟩; exact ⟨h, hσ.symm⟩

/-- `(D⁻)_{jj}` is the number of neighbours of `j` in the other community. -/
theorem l11_degMinus_eq (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (j : Fin n) :
    degMinus σ G j j = nbrsIn G j {u | σ u ≠ σ j} := by
  classical
  simp only [degMinus, diagonal_apply_eq, nbrsIn]
  norm_cast
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hσ⟩; exact ⟨Ne.symm hσ, h⟩
  · rintro ⟨hσ, h⟩; exact ⟨h, Ne.symm hσ⟩

/-- The moment generating function of `Bin(N, p)`: `∑_k e^{sk} P(k) = (p e^s + 1 - p)^N`. -/
theorem l11_binPMF_mgf (N : ℕ) (p s : ℝ) :
    ∑ k ∈ range (N + 1), exp (s * k) * binPMF N p k = (p * exp s + (1 - p)) ^ N := by
  rw [add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [binPMF, mul_comm s, exp_natCast_mul]
  ring

/-- Chernoff's bound for the degrees `(D⁺)_{jj} ∼ Bin(n/2 - 1, p)` and `(D⁻)_{jj} ∼ Bin(n/2, q)` of
a vertex, which are independent: for all real `s`, `t` and `x`,
`P(s (D⁺)_{jj} + t (D⁻)_{jj} ≥ x) ≤ exp(1 - x + (n/2) p (e^s - 1) + (n/2) q (e^t - 1))`. The
term `1` bounds `p (1 - e^s)`, for the missing pair `(j, j)`. -/
theorem l11_chernoff_degrees {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) (j : Fin (2 * m)) (s t x : ℝ) :
    condProb p q (stdLabelling m) (fun G => x ≤ s * degPlus (stdLabelling m) G j j +
        t * degMinus (stdLabelling m) G j j) ≤
      exp (1 - x + m * p * (exp s - 1) + m * q * (exp t - 1)) := by
  classical
  set σ := stdLabelling m with hσ
  set S := ({u | σ u = σ j} : Finset (Fin (2 * m))).erase j with hS
  set T : Finset (Fin (2 * m)) := {u | σ u ≠ σ j} with hT
  obtain ⟨h1, h2⟩ := sdp_card_same σ (stdLabelling_mem m) j
  have hcS : #S = m - 1 := by
    rw [hS, card_erase_of_mem (by simp)]
    have : ({u | σ u = σ j} : Finset (Fin (2 * m))) =
        ({u | σ j = σ u} : Finset (Fin (2 * m))) := by
      ext u; simp [eq_comm]
    rw [this]; omega
  have hcT : #T = m := by
    have : T = ({u | σ j ≠ σ u} : Finset (Fin (2 * m))) := by
      ext u; simp [hT, eq_comm]
    rw [this]; omega
  have hb : ∀ {N k : ℕ} {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ binPMF N r k := by
    intro N k r hr
    have h1 : 0 ≤ 1 - r := by linarith [hr.2]
    have := hr.1
    unfold binPMF
    positivity
  have hbase : ∀ {r y : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ r * exp y + (1 - r) := fun hr =>
    add_nonneg (mul_nonneg hr.1 (exp_pos _).le) (by linarith [hr.2])
  have hexp : ∀ (r y : ℝ), r * exp y + (1 - r) ≤ exp (r * (exp y - 1)) := by
    intro r y
    have := add_one_le_exp (r * (exp y - 1))
    linarith
  calc condProb p q σ (fun G => x ≤ s * degPlus σ G j j + t * degMinus σ G j j)
      = condProb p q σ (fun G => (fun k l : ℕ => x ≤ s * k + t * l) #{u ∈ S | G.Adj j u}
          #{u ∈ T | G.Adj j u}) := by
        congr 1
        funext G
        rw [l11_degPlus_eq, l11_degMinus_eq]
        rfl
    _ = ∑ k ∈ range (#S + 1), ∑ l ∈ range (#T + 1),
          if x ≤ s * k + t * l then binPMF #S p k * binPMF #T q l else 0 :=
        condProb_nbrs σ j S T (notMem_erase j _)
          (fun u hu => by simpa using (mem_erase.1 hu).2) (fun u hu => by simpa [hT] using hu)
          (fun k l : ℕ => x ≤ s * k + t * l)
    _ ≤ ∑ k ∈ range (#S + 1), ∑ l ∈ range (#T + 1),
          exp (-x) * ((exp (s * k) * binPMF #S p k) * (exp (t * l) * binPMF #T q l)) := by
        refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
        have h0 : 0 ≤ binPMF #S p k * binPMF #T q l := mul_nonneg (hb hp) (hb hq)
        have he : exp (-x) * ((exp (s * k) * binPMF #S p k) * (exp (t * l) * binPMF #T q l)) =
            exp (s * k + t * l - x) * (binPMF #S p k * binPMF #T q l) := by
          rw [show s * k + t * l - x = -x + s * k + t * l by ring, exp_add, exp_add]
          ring
        rw [he]
        split_ifs with h
        · exact le_mul_of_one_le_left h0 (one_le_exp (by linarith))
        · exact mul_nonneg (exp_pos _).le h0
    _ = exp (-x) * ((p * exp s + (1 - p)) ^ (m - 1) * (q * exp t + (1 - q)) ^ m) := by
        rw [← l11_binPMF_mgf, ← l11_binPMF_mgf, sum_mul_sum, hcS, hcT, mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ ≤ exp (-x) * (exp (p * (exp s - 1)) ^ (m - 1) * exp (q * (exp t - 1)) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        exact mul_le_mul (pow_le_pow_left₀ (hbase hp) (hexp p s) _)
          (pow_le_pow_left₀ (hbase hq) (hexp q t) _) (pow_nonneg (hbase hq) _)
          (pow_nonneg (exp_pos _).le _)
    _ ≤ exp (1 - x + m * p * (exp s - 1) + m * q * (exp t - 1)) := by
        rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_one]
        have h3 : p * (1 - exp s) ≤ 1 := by
          have := mul_nonneg hp.1 (exp_pos s).le
          linarith [hp.2]
        rw [hm1]
        linarith

/-- Chernoff's bound for the degrees of a vertex with `p = α log n / n` and `q = β log n / n`:
`P(s (D⁺)_{jj} + t (D⁻)_{jj} ≥ x) ≤ exp(1 - x + ((α/2)(e^s - 1) + (β/2)(e^t - 1)) log n)`, for `n`
large. -/
theorem l11_degree_tail {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ᶠ m : ℕ in atTop, ∀ (j : Fin (2 * m)) (s t x : ℝ),
      stdProb α β m (fun G => x ≤ s * degPlus (stdLabelling m) G j j +
        t * degMinus (stdLabelling m) G j j) ≤
      exp (1 - x + (α / 2 * (exp s - 1) + β / 2 * (exp t - 1)) * log (2 * m)) := by
  filter_upwards [edgeProb_two_mul_eventually_eq α, edgeProb_two_mul_eventually_eq β,
    eventually_gt_atTop 0] with m hpα hpβ hm j s t x
  refine (l11_chernoff_degrees (edgeProb_mem_Icc hα (2 * m)) (edgeProb_mem_Icc hβ (2 * m)) hm j
    s t x).trans (le_of_eq ?_)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hpα, hpβ]
  congr 1
  field_simp
  ring

/-- For `f(α, β) > 1` there is `t > 0` with `(α/2)(1 - e^{-t}) + (β/2)(1 - e^t) > 1`: for `β > 0`,
`e^t = √(α/β)` gives `f(α, β)`; for `β = 0`, `f(α, 0) = α/2` and `t` large suffices. -/
theorem l11_exists_rate {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < thresholdF α β) :
    ∃ t : ℝ, 0 < t ∧ 1 < α / 2 * (1 - exp (-t)) + β / 2 * (1 - exp t) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  rcases hβ.lt_or_eq with hβ0 | hβ0
  · have ha : 0 < √α := Real.sqrt_pos.2 hα
    have hb : 0 < √β := Real.sqrt_pos.2 hβ0
    have ha2 : √α ^ 2 = α := Real.sq_sqrt hα.le
    have hb2 : √β ^ 2 = β := Real.sq_sqrt hβ
    have hab : 0 < √α / √β := div_pos ha hb
    refine ⟨log (√α / √β), log_pos ((one_lt_div hb).2 (Real.sqrt_lt_sqrt hβ hβα)), ?_⟩
    rw [exp_neg, exp_log hab, inv_div]
    rw [thresholdF, Real.sqrt_mul hα.le] at h
    have e1 : α * (√β / √α) = √α * √β := by
      calc α * (√β / √α) = √α ^ 2 * (√β / √α) := by rw [ha2]
        _ = √α * √β := by field_simp
    have e2 : β * (√α / √β) = √α * √β := by
      calc β * (√α / √β) = √β ^ 2 * (√α / √β) := by rw [hb2]
        _ = √α * √β := by field_simp
    linarith
  · subst hβ0
    have hα2 : 2 < α := by
      simp only [thresholdF, mul_zero, Real.sqrt_zero, sub_zero, add_zero] at h
      linarith
    have hinv : α * (1 / α) = 1 := by field_simp
    have h1 : 1 / α < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hα2
    have h0 : 0 < 1 / α := by positivity
    have hu : 0 < 1 / 2 - 1 / α := by linarith
    refine ⟨-log (1 / 2 - 1 / α), neg_pos.2 (log_neg hu (by linarith)), ?_⟩
    rw [neg_neg, exp_log hu]
    linarith

/-- The number `n = 2m` of vertices as `e^{log n}`. -/
theorem l11_exp_log {m : ℕ} (hm : 0 < m) : exp (log (2 * m : ℝ)) = 2 * m :=
  exp_log (by positivity)

/-- With high probability every vertex has `δ_i ≥ η log n`, for some `η > 0` when `f(α, β) > 1`:
the union bound over the vertices and Chernoff's bound. -/
theorem l11_min_degree {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < thresholdF α β) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => ∃ i ∈ (univ : Finset (Fin (2 * m))),
        degPlus (stdLabelling m) G i i - degMinus (stdLabelling m) G i i < η * log (2 * m)) ≤
      exp (1 - κ * log (2 * m)) := by
  obtain ⟨t, ht, hr⟩ := l11_exists_rate hβ hβα h
  have hα : 0 ≤ α := by linarith
  set r := α / 2 * (1 - exp (-t)) + β / 2 * (1 - exp t) with hrdef
  refine ⟨(r - 1) / (2 * t), (r - 1) / 2, by have := sub_pos.2 hr; positivity, by linarith, ?_⟩
  filter_upwards [l11_degree_tail hα hβ, eventually_gt_atTop 0] with m htail hm
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  set L := log (2 * m : ℝ) with hL
  have htη : t * ((r - 1) / (2 * t) * L) = (r - 1) / 2 * L := by field_simp
  have hone : ∀ i ∈ (univ : Finset (Fin (2 * m))), condProb (edgeProb α (2 * m))
      (edgeProb β (2 * m)) (stdLabelling m) (fun G => degPlus (stdLabelling m) G i i -
        degMinus (stdLabelling m) G i i < (r - 1) / (2 * t) * L) ≤
      exp (1 + (r - 1) / 2 * L - r * L) := by
    intro i _
    refine (condProb_mono hp hq _ fun G hG => ?_).trans
      ((htail i (-t) t (-((r - 1) / 2 * L))).trans (le_of_eq ?_))
    · rw [← htη]
      have := mul_le_mul_of_nonneg_left hG.le ht.le
      linarith
    · congr 1
      rw [hrdef]
      ring
  refine (condProb_exists_le hp hq _ univ _).trans ((sum_le_sum hone).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← l11_exp_log hm, ← hL, ← exp_add]
  congr 1
  ring

/-- With high probability every vertex has degree less than `(α + β + 2) log n`: the union bound
over the vertices and Chernoff's bound. -/
theorem l11_max_degree {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => ∃ i ∈ (univ : Finset (Fin (2 * m))), (α + β + 2) * log (2 * m) ≤
        degPlus (stdLabelling m) G i i + degMinus (stdLabelling m) G i i) ≤
      exp (1 - log (2 * m)) := by
  filter_upwards [l11_degree_tail hα hβ, eventually_gt_atTop 0] with m htail hm
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL0 : 0 ≤ log (2 * m : ℝ) := log_nonneg (by linarith)
  set L := log (2 * m : ℝ) with hL
  have he : exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hone : ∀ i ∈ (univ : Finset (Fin (2 * m))), condProb (edgeProb α (2 * m))
      (edgeProb β (2 * m)) (stdLabelling m) (fun G => (α + β + 2) * L ≤
        degPlus (stdLabelling m) G i i + degMinus (stdLabelling m) G i i) ≤
      exp (1 - 2 * L) := by
    intro i _
    refine (condProb_mono hp hq _ fun G hG => ?_).trans
      ((htail i 1 1 ((α + β + 2) * L)).trans (exp_le_exp.2 ?_))
    · rw [one_mul, one_mul]; exact hG
    · have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (α + β) / 2 * L)
      linarith
  refine (condProb_exists_le hp hq _ univ _).trans ((sum_le_sum hone).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← l11_exp_log hm, ← hL, ← exp_add]
  congr 1
  ring

/-! ### The spectral norm of the centred adjacency matrix -/

open Classical in
/-- The adjacency matrix of the graph of a family of edge indicators, at a pair `i < j`. -/
theorem l11_adjMatrix_graphOfFun (ω : PairIdx n → Bool) (x : PairIdx n) :
    adjMatrix (graphOfFun ω) x.1.1 x.1.2 = if ω x = true then 1 else 0 := by
  simp only [adjMatrix, Matrix.of_apply]
  exact if_congr (graphOfFun_adj ω x) rfl rfl

/-- The adjacency matrix is symmetric. -/
theorem l11_adjMatrix_symm (G : SimpleGraph (Fin n)) (i j : Fin n) :
    adjMatrix G i j = adjMatrix G j i := by
  simp only [adjMatrix, Matrix.of_apply]
  by_cases h : G.Adj i j
  · simp [h, h.symm]
  · simpa [h] using fun h' : G.Adj j i => h h'.symm

/-- The rows of the adjacency matrix sum to the degrees. -/
theorem l11_sum_adjMatrix (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (i : Fin n) :
    ∑ j, adjMatrix G i j = degPlus σ G i i + degMinus σ G i i := by
  classical
  simp only [adjMatrix, Matrix.of_apply, degPlus, degMinus, diagonal_apply_eq, ← sum_boole,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : G.Adj i j <;> by_cases h2 : σ i = σ j <;> simp [h1, h2]

open MeasureTheory ProbabilityTheory in
/-- The law of an entry of the adjacency matrix above the diagonal: the expectation of a function
of the state of the pair. -/
theorem l11_integral_pair {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (x : PairIdx n) (f : Bool → ℝ) :
    ∫ ω, f (ω x) ∂(edgeMeasure p q σ) =
      pairWeight p q σ x.1 * f true + (1 - pairWeight p q σ x.1) * f false := by
  unfold edgeMeasure
  rw [integral_comp_eval (μ := pairBernoulli p q σ) (i := x) (f := f)
      (measurable_of_finite f).aestronglyMeasurable, integral_fintype (Integrable.of_finite)]
  simp [pairBernoulli_real_singleton hp hq]

open MeasureTheory ProbabilityTheory in
/-- The expectation of the adjacency matrix is `l11_meanAdj`. -/
theorem l11_integral_adjMatrix {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (i j : Fin n) :
    ∫ ω, adjMatrix (graphOfFun ω) i j ∂(edgeMeasure p q σ) = l11_meanAdj σ p q i j := by
  classical
  have hlt : ∀ i j : Fin n, i < j →
      ∫ ω, adjMatrix (graphOfFun ω) i j ∂(edgeMeasure p q σ) = pairWeight p q σ (i, j) := by
    intro i j hij
    have h := l11_integral_pair hp hq σ ⟨(i, j), hij⟩ (fun b => if b = true then (1 : ℝ) else 0)
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      l11_adjMatrix_graphOfFun ω ⟨(i, j), hij⟩)
  simp only [l11_meanAdj, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [ite_eq_right hij.ne, hlt i j hij]
  · subst hij; simp [adjMatrix]
  · simp only [l11_adjMatrix_symm _ i j]
    rw [ite_eq_right hij.ne', hlt j i hij]
    simp [pairWeight, eq_comm]

open MeasureTheory ProbabilityTheory in
open scoped Matrix.Norms.L2Operator in
/-- The theorem of Feige and Ofek for the model: if `p, q ≤ d / n` and every degree is at most
`K d`, then `‖A - E A‖ ≤ C √d`, with probability at least `1 - n^{-r}`. -/
theorem l11_opNorm_sub_le {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (d p q : ℝ) (σ : Fin n → Bool), 2 ≤ n → 1 ≤ d →
      p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → p ≤ d / n → q ≤ d / n →
        1 - (n : ℝ) ^ (-r) ≤ condProb p q σ (fun G =>
          (∀ i, degPlus σ G i i + degMinus σ G i i ≤ K * d) →
            ‖adjMatrix G - l11_meanAdj σ p q‖ ≤ C * √d) := by
  classical
  obtain ⟨C, hC, h⟩ := External.FeigeOfek2005.opNorm_restrict_sub_le hr hK
  refine ⟨C, hC, fun n d p q σ hn hd hp hq hpd hqd => ?_⟩
  have hd0 : 0 ≤ d / n := by positivity
  have hw : ∀ x, pairWeight p q σ x ≤ d / n := fun x => by
    unfold pairWeight; split_ifs <;> assumption
  have hentry : ∀ (ω : PairIdx n → Bool) (i j : Fin n),
      adjMatrix (graphOfFun ω) i j = 0 ∨ adjMatrix (graphOfFun ω) i j = 1 := by
    intro ω i j
    simp only [adjMatrix, Matrix.of_apply]
    split_ifs <;> simp
  -- `P(A_{ij} = 1) = E A_{ij}`
  have hprob : ∀ i j, (edgeMeasure p q σ).real {ω | adjMatrix (graphOfFun ω) i j = 1} =
      l11_meanAdj σ p q i j := by
    intro i j
    rw [← l11_integral_adjMatrix hp hq, ← integral_indicator_one (Set.toFinite _).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    rcases hentry ω i j with h0 | h0 <;> simp [Set.indicator, h0]
  have hind : iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) (ω : PairIdx n → Bool) =>
      adjMatrix (graphOfFun ω) e.1.1 e.1.2) (edgeMeasure p q σ) := by
    have h1 := (iIndepFun_eval p q σ).comp (fun _ b => if b = true then (1 : ℝ) else 0)
      (fun _ => measurable_of_finite _)
    refine h1.congr fun e => Filter.Eventually.of_forall fun ω => ?_
    exact (l11_adjMatrix_graphOfFun ω e).symm
  have key := h n d hn hd (edgeMeasure p q σ) (fun ω => adjMatrix (graphOfFun ω))
    (measurable_of_finite _) (fun ω => by ext i j; exact l11_adjMatrix_symm _ j i)
    (fun ω i => by simp [adjMatrix]) hentry hind (fun i j => by
      rw [hprob]
      simp only [l11_meanAdj, Matrix.of_apply]
      split_ifs
      · exact hd0
      · exact hw _)
  rw [condProb_eq_edgeMeasure hp hq]
  refine key.trans (measureReal_mono (fun ω hω hdeg => ?_) (measure_ne_top _ _))
  have h2 := hω univ fun i _ => by rw [l11_sum_adjMatrix σ]; exact hdeg i
  have h3 : (Matrix.of fun i j => if i ∈ (univ : Finset (Fin n)) ∧ j ∈ (univ : Finset (Fin n)) then
      adjMatrix (graphOfFun ω) i j - ∫ ω', adjMatrix (graphOfFun ω') i j ∂(edgeMeasure p q σ)
      else 0) = adjMatrix (graphOfFun ω) - l11_meanAdj σ p q := by
    ext i j
    simp only [mem_univ, and_self, ite_true, Matrix.of_apply, Matrix.sub_apply,
      l11_integral_adjMatrix hp hq]
  rwa [h3] at h2

/-! ### The certificate above the threshold -/

open scoped Matrix.Norms.L2Operator in
/-- **The dual certificate is sharp**: for `α > β ≥ 0` with `f(α, β) > 1`, condition (21) holds with
high probability, that is, `2 L_SBM + 11ᵀ ⪰ 0` with a positive second smallest eigenvalue. The
result is Theorem 2 of B. Hajek, Y. Wu, J. Xu, *Achieving exact cluster recovery threshold via
semidefinite programming*, IEEE Trans. Inf. Theory 62(5), 2788-2797 (2016), and Corollary 3.15 of
A. S. Bandeira, *Random Laplacian matrices and convex relaxations*, Found. Comput. Math. 18, 345-379
(2018); the argument is that of Hajek, Wu and Xu, with Feige and Ofek's theorem in place of their
Theorem 5.

With `δ_i = (D⁺)_{ii} - (D⁻)_{ii}`, the quadratic form of `2 L_SBM + 11ᵀ` on the orthogonal
complement of `g` is at least `2 (min_i δ_i - ‖A - E A‖) |v|²` once `p + q ≤ 1`
(`l11_condition21_of_bounds`). By Chernoff's bound and the union bound `min_i δ_i ≥ η log n` with
high probability (`l11_min_degree`), and by the theorem of Feige and Ofek, all the degrees being
`O(log n)` (`l11_max_degree`), `‖A - E A‖ = O(√(log n))` with high probability. -/
theorem sharp_certificate {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < thresholdF α β) :
    Tendsto (fun m => stdProb α β m
        (Condition21 (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 1) := by
  have hα0 : 0 < α := lt_of_le_of_lt hβ hβα
  obtain ⟨η, κ, hη, hκ, hmin⟩ := l11_min_degree hβ hβα h
  have hK : 0 < (α + β + 2) / α := by positivity
  obtain ⟨C, hC, hnorm⟩ := l11_opNorm_sub_le (r := 1) one_pos hK
  have hL := tendsto_log_two_mul_atTop
  -- the probabilities of the three exceptional events tend to `0`
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun m : ℕ => exp (1 - c * log (2 * m))) atTop (𝓝 0) := by
    intro c hc
    refine tendsto_exp_atBot.comp ?_
    exact tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp (hL.const_mul_atTop hc))
      |>.congr fun m => by simp [sub_eq_add_neg]
  have hlow : Tendsto (fun m : ℕ => 1 - (exp (1 - κ * log (2 * m)) + exp (1 - 1 * log (2 * m)) +
      exp (1 - 1 * log (2 * m)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (((hexp κ hκ).add (hexp 1 one_pos)).add (hexp 1 one_pos))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun m => condProb_le_one (edgeProb_mem_Icc hα0.le _)
      (edgeProb_mem_Icc hβ _) _ _)
  -- `C √(α log n) < η log n`
  have hsqrt : ∀ᶠ m : ℕ in atTop, C * √(α * log (2 * m)) < η * log (2 * m) := by
    filter_upwards [hL.eventually_gt_atTop (C ^ 2 * α / η ^ 2), hL.eventually_gt_atTop 0]
      with m h1 h2
    rw [div_lt_iff₀ (by positivity)] at h1
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  filter_upwards [hmin, l11_max_degree hα0.le hβ, hsqrt, hL.eventually_ge_atTop (1 / α),
    edgeProb_two_mul_eventually_eq α, edgeProb_two_mul_eventually_eq β, eventually_ge_atTop 1,
    (tendsto_edgeProb_two_mul α).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_edgeProb_two_mul β).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with m hmin hmax hsq hL1 hpα hpβ hm hp2 hq2
  have hp := edgeProb_mem_Icc hα0.le (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd1 : 1 ≤ α * log (2 * m : ℝ) := by
    rw [div_le_iff₀ hα0] at hL1; linarith
  have hL0 : 0 < log (2 * m : ℝ) := lt_of_lt_of_le (by positivity) hL1
  have hN := hnorm (2 * m) (α * log (2 * m)) _ _ (stdLabelling m) (by omega) hd1 hp hq
    (by rw [hpα]; push_cast; exact le_rfl)
    (by
      rw [hpβ]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβα.le hL0.le) (by positivity))
  have hrpow : ((2 * m : ℕ) : ℝ) ^ (-1 : ℝ) ≤ exp (1 - 1 * log (2 * m)) := by
    push_cast
    rw [rpow_def_of_pos (by positivity)]
    exact exp_le_exp.2 (by linarith)
  -- off the exceptional events, the bounds of `l11_condition21_of_bounds` hold
  set σ := stdLabelling m with hσ
  set p := edgeProb α (2 * m) with hpdef
  set q := edgeProb β (2 * m) with hqdef
  set E₁ : SimpleGraph (Fin (2 * m)) → Prop := fun G => ∃ i ∈ (univ : Finset (Fin (2 * m))),
    degPlus σ G i i - degMinus σ G i i < η * log (2 * m) with hE₁
  set E₂ : SimpleGraph (Fin (2 * m)) → Prop := fun G => ∃ i ∈ (univ : Finset (Fin (2 * m))),
    (α + β + 2) * log (2 * m) ≤ degPlus σ G i i + degMinus σ G i i with hE₂
  set E₃ : SimpleGraph (Fin (2 * m)) → Prop := fun G =>
    (∀ i, degPlus σ G i i + degMinus σ G i i ≤ (α + β + 2) / α * (α * log (2 * m))) →
      ‖adjMatrix G - l11_meanAdj σ p q‖ ≤ C * √(α * log (2 * m)) with hE₃
  have hcover : ∀ G, ¬ Condition21 σ p q G → (E₁ G ∨ E₂ G) ∨ ¬ E₃ G := by
    intro G hG
    by_contra hno
    push Not at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    simp only [hE₁, hE₂, mem_univ, true_and, not_exists, not_lt, not_le] at h1 h2
    refine hG (l11_condition21_of_bounds σ (stdLabelling_mem m) (by omega) hp.1 (by linarith) G h1
      (lt_of_le_of_lt (h3 fun i => ?_) hsq))
    have e : (α + β + 2) / α * (α * log (2 * m : ℝ)) = (α + β + 2) * log (2 * m) := by field_simp
    rw [e]
    exact (h2 i).le
  have hadd := condProb_add_condProb_not p q σ (Condition21 σ p q)
  have hadd3 := condProb_add_condProb_not p q σ E₃
  have hmono := condProb_mono hp hq σ hcover
  have hu1 := condProb_or_le hp hq σ (fun G => E₁ G ∨ E₂ G) (fun G => ¬ E₃ G)
  have hu2 := condProb_or_le hp hq σ E₁ E₂
  unfold stdProb at hmin hmax ⊢
  rw [one_mul] at *
  linarith

end Abbe2016
