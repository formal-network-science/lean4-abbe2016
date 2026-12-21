module

public import Abbe2016.SDP.SharpCertificate

/-! # Lemma 11: from the projections of `Γ` to condition (21)

Lemma 11 (`lemma11`) derives condition (21) from bounds on the probabilities that the largest
eigenvalues of the projections `Γ^1` and `Γ^{⊥1}` reach `n - 2β log n` and `(α - β) log n`. The two
cases of the proof are separated by the threshold `f(α, β) = 1`. Above it, condition (21) holds with
high probability (`sharp_certificate`). At and below it, the hypothesis on `Γ^{⊥1}` fails
(`l11_perp_prob_ge`):

- a vertex `i` with `δ_i + 4 (D⁻)_{ii} / n ≤ 0`, where `δ_i = (D⁺)_{ii} - (D⁻)_{ii}`, gives
  `λ_max(Γ^{⊥1}) ≥ (α - β) log n` (`l11_le_lambdaMax`);
- there is such a vertex with probability at least `n^{-ε}`, for every `ε > 0` and `n` large. For
  `β > 0` it is a vertex with more neighbours in the other community than in its own, which the
  events of Section V give (`l11_vertex_prob_of_pos`); for `β = 0` it is an isolated vertex
  (`l11_vertex_prob_zero`). -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Filter Topology Real

variable {n : ℕ}

/-! ### A vertex that makes the projection of `Γ` large -/

open scoped MatrixOrder in
/-- The largest eigenvalue of a symmetric matrix bounds its Rayleigh quotients:
`xᵀ A x ≤ λ_max(A) |x|²`. -/
theorem l11_quad_le_lambdaMax {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (x : Fin d → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ External.Tropp2012.lambdaMax A * (x ⬝ᵥ x) := by
  have hsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hA]
  have h : A ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℝ) (External.Tropp2012.lambdaMax A) :=
    le_algebraMap_of_spectrum_le
      (fun μ hμ => le_csSup A.finite_real_spectrum.bddAbove hμ) hsa
  have h2 := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg x
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, star_trivial] at h2
  linarith

/-- `(2 L_SBM + 11ᵀ) 1 = n 1 - 4 (deg⁻)`, where `deg⁻` is the vector of the degrees across the
communities. -/
theorem l11_certMatrix_mulVec_one (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (j : Fin n) :
    (certMatrix σ G *ᵥ fun _ => 1) j = n - 4 * degMinus σ G j j := by
  have h1 : (adjMatrix G *ᵥ fun _ => (1 : ℝ)) j = degPlus σ G j j + degMinus σ G j j := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact l11_sum_adjMatrix σ G j
  have h2 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = n := by simp [dotProduct]
  rw [l11_certMatrix_eq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, h2]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, h1, mul_one]
  ring

/-- The diagonal entries of `2 L_SBM + 11ᵀ` are `2 δ_i + 1`. -/
theorem l11_certMatrix_diag (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (i : Fin n) :
    certMatrix σ G i i = 2 * (degPlus σ G i i - degMinus σ G i i) + 1 := by
  rw [l11_certMatrix_eq]
  simp [adjMatrix, vecMulVec_apply]

/-- If some vertex `i` satisfies `δ_i + 4 (D⁻)_{ii} / n ≤ 0`, where `δ_i = (D⁺)_{ii} - (D⁻)_{ii}`,
then `λ_max(P Γ P) ≥ n (p - q)`. The vector `w = e_i - (1/n) 1 - (g_i/n) g` is orthogonal to `1` and
to `g`, so `P w = w`, `C w = n (p - q) w`, and
`wᵀ (2 L_SBM + 11ᵀ) w = 2 (δ_i + 4 (D⁻)_{ii} / n - (2/n²) ∑_j (D⁻)_{jj}) ≤ 0`; hence
`wᵀ Γ w ≥ n (p - q) |w|²`. -/
theorem l11_le_lambdaMax (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 2 < n)
    (p q : ℝ) (G : SimpleGraph (Fin n)) (i : Fin n)
    (hi : degPlus σ G i i - degMinus σ G i i + 4 * degMinus σ G i i / n ≤ 0) :
    n * (p - q) ≤ External.Tropp2012.lambdaMax
      (projPerpOne n * gammaMatrix σ p q G * projPerpOne n) := by
  classical
  have hnR : (2 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  set M := certMatrix σ G with hM
  set g := signVector σ with hg
  set o : Fin n → ℝ := fun _ => 1 with ho
  set u : Fin n → ℝ := Pi.single i 1 - (1 / (n : ℝ)) • o with hu
  set w : Fin n → ℝ := u - (g i / n) • g with hw
  have hMt : Mᵀ = M := l11_certMatrix_transpose σ G
  have hMg : M *ᵥ g = 0 := sdp_certMatrix_mulVec_signVector σ hσ G
  have hgg : g ⬝ᵥ g = n := by simp [hg, dotProduct, sdp_signVector_mul_self]
  have hoo : o ⬝ᵥ o = n := by simp [ho, dotProduct]
  have hgi : g i * g i = 1 := sdp_signVector_mul_self σ i
  have hsymm : ∀ x y : Fin n → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hMt, dotProduct_comm]
  -- the communities have the same size: `1ᵀ g = 0`
  have hog : o ⬝ᵥ g = 0 := by
    have h1 := (cMatrix_eigen σ hσ 0 0).1
    have h2 := (cMatrix_eigen σ hσ 0 0).2.1
    have hCt : (cMatrix σ 0 0)ᵀ = cMatrix σ 0 0 := by
      ext a b
      rw [transpose_apply, cMatrix_apply σ hσ, cMatrix_apply σ hσ]
      simp only [eq_comm (a := b), eq_comm (a := σ b)]
    have h3 : g ⬝ᵥ (cMatrix σ 0 0 *ᵥ o) = o ⬝ᵥ (cMatrix σ 0 0 *ᵥ g) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hCt, dotProduct_comm]
    rw [h1, h2, dotProduct_zero, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h3
    have h4 : (n : ℝ) * (1 - 2 * 0) ≠ 0 := by simpa using hn0
    exact (mul_eq_zero.1 h3).resolve_left h4
  have how : o ⬝ᵥ w = 0 := by
    rw [hw, hu, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hoo, hog,
      dotProduct_single]
    simp only [ho, smul_eq_mul]
    field_simp
    ring
  have hgw : g ⬝ᵥ w = 0 := by
    rw [hw, hu, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hgg,
      dotProduct_comm g o, hog, dotProduct_single]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hww : w ⬝ᵥ w = 1 - 2 / n := by
    have h1 : w ⬝ᵥ w = w i := by
      conv_lhs => rw [hw, hu]
      rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, how, hgw,
        single_dotProduct, smul_zero, smul_zero, sub_zero, sub_zero, one_mul]
    rw [h1]
    simp only [hw, hu, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, ho, smul_eq_mul]
    have : g i / n * g i = 1 / n := by
      rw [div_mul_eq_mul_div, hgi]
    rw [this]
    ring
  have hww0 : 0 < w ⬝ᵥ w := by
    rw [hww, sub_pos, div_lt_one (by linarith)]
    exact hnR
  -- the quadratic form of the certificate matrix at `w`
  have hMw : w ⬝ᵥ (M *ᵥ w) ≤ 0 := by
    have h1 : M *ᵥ w = M *ᵥ u := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hMg, smul_zero, sub_zero]
    have h2 : w ⬝ᵥ (M *ᵥ w) = u ⬝ᵥ (M *ᵥ u) := by
      rw [h1, hw, sub_dotProduct, smul_dotProduct, hsymm g u, hMg, dotProduct_zero, smul_zero,
        sub_zero]
    have h3 : (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) =
        2 * (degPlus σ G i i - degMinus σ G i i) + 1 := by
      rw [← l11_certMatrix_diag, single_dotProduct, one_mul, mulVec_single_one]
      rfl
    have h4 : (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ (M *ᵥ o) = n - 4 * degMinus σ G i i := by
      rw [single_dotProduct, one_mul]
      exact l11_certMatrix_mulVec_one σ G i
    have h5 : o ⬝ᵥ (M *ᵥ o) = n ^ 2 - 4 * ∑ j, degMinus σ G j j := by
      have : ∀ j, (M *ᵥ o) j = n - 4 * degMinus σ G j j := l11_certMatrix_mulVec_one σ G
      simp only [dotProduct, this]
      simp only [ho, one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      ring
    have h6 : 0 ≤ ∑ j, degMinus σ G j j :=
      sum_nonneg fun j _ => by simp only [degMinus, diagonal_apply_eq]; positivity
    have h7 : u ⬝ᵥ (M *ᵥ u) = 2 * (degPlus σ G i i - degMinus σ G i i + 4 * degMinus σ G i i / n) -
        4 / (n : ℝ) ^ 2 * ∑ j, degMinus σ G j j := by
      rw [hu, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hsymm o (Pi.single i 1), h3, h4, h5]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [h2, h7]
    have h8 : 0 ≤ 4 / (n : ℝ) ^ 2 * ∑ j, degMinus σ G j j := by positivity
    linarith
  -- `P w = w` and `C w = n (p - q) w`
  have hPw : projPerpOne n *ᵥ w = w := by
    have h1 : projOne n *ᵥ w = 0 := by
      ext k
      have : ∑ l, w l = 0 := by simpa [dotProduct, ho] using how
      simp [projOne, onesMatrix, Matrix.mulVec, dotProduct, ← mul_sum, this]
    rw [projPerpOne, Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_zero]
  have hPt : (projPerpOne n)ᵀ = projPerpOne n := by
    ext a b
    simp [projPerpOne, projOne, onesMatrix, Matrix.one_apply, eq_comm]
  have hCt : (cMatrix σ p q)ᵀ = cMatrix σ p q := by
    ext a b
    rw [transpose_apply, cMatrix_apply σ hσ, cMatrix_apply σ hσ]
    simp only [eq_comm (a := b), eq_comm (a := σ b)]
  have hΓt : (gammaMatrix σ p q G)ᵀ = gammaMatrix σ p q G := by
    rw [gammaMatrix, Matrix.transpose_sub, hCt, l11_certMatrix_transpose]
  have hAt : (projPerpOne n * gammaMatrix σ p q G * projPerpOne n)ᵀ =
      projPerpOne n * gammaMatrix σ p q G * projPerpOne n := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt, hΓt, Matrix.mul_assoc]
  have hquad : w ⬝ᵥ ((projPerpOne n * gammaMatrix σ p q G * projPerpOne n) *ᵥ w) =
      n * (p - q) * (w ⬝ᵥ w) - w ⬝ᵥ (M *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw, dotProduct_mulVec,
      ← mulVec_transpose, hPt, hPw, gammaMatrix, Matrix.sub_mulVec, dotProduct_sub,
      (cMatrix_eigen σ hσ p q).2.2 w how hgw, dotProduct_smul, smul_eq_mul]
  have hR := l11_quad_le_lambdaMax hAt w
  rw [hquad] at hR
  exact le_of_mul_le_mul_right (by linarith) hww0

/-! ### The probability of such a vertex at and below the threshold -/

/-- For a vertex `j` of `A`, `(D⁺)_{jj}` and `(D⁻)_{jj}` are its numbers of neighbours in `A` and
in `B`. -/
theorem l11_degrees_commA {m : ℕ} (G : SimpleGraph (Fin (2 * m))) {j : Fin (2 * m)}
    (hj : j ∈ commA m) : degPlus (stdLabelling m) G j j = nbrsIn G j (commA m) ∧
      degMinus (stdLabelling m) G j j = nbrsIn G j (commB m) := by
  classical
  have hjA : stdLabelling m j = true := dis_mem_commA.1 hj
  simp only [degPlus, degMinus, diagonal_apply_eq, nbrsIn, commA, commB, hjA]
  constructor
  · norm_cast
    congr 1
    ext u
    by_cases h : stdLabelling m u = true <;> simp [h]
  · norm_cast
    congr 1
    ext u
    by_cases h : stdLabelling m u = true <;> simp [h]

/-- For `log n ≥ 2`, `H ⊆ A` has at least `n / log³ n` vertices, the vertex `0` among them. -/
theorem l11_setH {m : ℕ} (hm : 0 < m) (hL : 2 ≤ log (2 * m : ℝ)) :
    setH m ⊆ commA m ∧ (2 * m : ℝ) / log (2 * m) ^ 3 ≤ #(setH m) ∧
      (⟨0, by omega⟩ : Fin (2 * m)) ∈ setH m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hγ : gammaN (2 * m) = log (2 * m : ℝ) ^ 3 := by simp [gammaN]
  have hL3 : 8 ≤ log (2 * m : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3
    norm_num at this
    exact this
  have hx : 0 < (2 * m : ℝ) / log (2 * m) ^ 3 := by positivity
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · simp only [setH, mem_filter, mem_univ, true_and] at hv
    simp only [commA, stdLabelling, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    exact lt_of_lt_of_le hv (min_le_left _ _)
  · have hcard : #(setH m) = min m ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ := by
      unfold setH
      rw [Fin.card_filter_val_lt]
      omega
    rw [hcard, hγ, Nat.cast_min]
    refine le_min ?_ (Nat.le_ceil _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · simp only [setH, mem_filter, mem_univ, true_and, lt_min_iff]
    exact ⟨hm, Nat.ceil_pos.2 (by rw [hγ]; exact hx)⟩

/-- `y / 2 ≤ 1 - (1 - ρ)^h` when `y ≤ ρ h`, `0 ≤ y ≤ 1` and `ρ ≤ 1`: the probability that one of `h`
independent events of probability `ρ` occurs. -/
theorem l11_half_le_one_sub_pow {ρ y : ℝ} {h : ℕ} (hρ1 : ρ ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hy : y ≤ ρ * h) : y / 2 ≤ 1 - (1 - ρ) ^ h := by
  have h1 : (1 - ρ) ^ h ≤ exp (-y) := by
    calc (1 - ρ) ^ h ≤ exp (-ρ) ^ h := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg ρ) h
      _ = exp (-(ρ * h)) := by rw [← exp_natCast_mul]; ring_nf
      _ ≤ exp (-y) := exp_le_exp.2 (by linarith)
  have h2 : exp (-y) * (1 + y) ≤ 1 := by
    calc exp (-y) * (1 + y) ≤ exp (-y) * exp y :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp y]) (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  have h3 : exp (-y) ≤ 1 - y / 2 := by
    have : (1 : ℝ) ≤ (1 - y / 2) * (1 + y) := by nlinarith
    exact le_of_mul_le_mul_right (h2.trans this) (by linarith)
  linarith

/-- For `α > β > 0` with `f(α, β) ≤ 1` and every `ε > 0`, some vertex `i` has
`δ_i + 4 (D⁻)_{ii} / n ≤ 0` with probability at least `n^{-ε}`, for `n` large.

By Section V, on `Δ ∩ F_H` some vertex of `H` has more neighbours in `B` than in `A`
(`eventDelta_and_eventFH_imp`), so `δ_i ≤ -1`, and `4 (D⁻)_{ii} / n ≤ 1` when the degrees are
`O(log n)`. The events `F_H^{(j)}`, `j ∈ H`, are independent, of probability `ρ ≥ n^{-f - o(1)}`
(Eqs. (7) and (8), Lemma 4), and `|H| ≥ n / log³ n`, so `P(F_H) ≥ n^{-o(1)}`, while `Δ` fails with
probability at most `n^{-1}` (Lemma 10). -/
theorem l11_vertex_prob_of_pos {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hf : thresholdF α β ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (2 * m : ℝ) ^ (-ε) ≤ stdProb α β m (fun G => ∃ i,
      degPlus (stdLabelling m) G i i - degMinus (stdLabelling m) G i i +
        4 * degMinus (stdLabelling m) G i i / (2 * m : ℕ) ≤ 0) := by
  have hα : 0 < α := hβ.trans hβα
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  set η := ε' / 4 with hη
  have hη0 : 0 < η := by positivity
  have hL := dis_tendsto_log_two_mul
  -- `log³ n ≤ n^η` and `10 ≤ n^{ε'/2}`
  have hpow : ∀ᶠ m : ℕ in atTop, log (2 * m : ℝ) ^ 3 ≤ exp (η * log (2 * m)) := by
    have hb := (isLittleO_pow_exp_pos_mul_atTop 3 hη0).bound one_pos
    filter_upwards [hL.eventually hb, hL.eventually_ge_atTop 0] with m h1 h2
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 3),
      abs_of_pos (exp_pos _), one_mul] at h1
  have hten : ∀ᶠ m : ℕ in atTop, 10 ≤ exp (2 * η * log (2 * m)) :=
    (tendsto_exp_atTop.comp (hL.const_mul_atTop (by positivity))).eventually_ge_atTop 10
  -- the degrees are at most `n / 4`
  have hdeg : ∀ᶠ m : ℕ in atTop, 4 * ((α + β + 2) * log (2 * m : ℝ)) ≤ 2 * m := by
    have h0 := dis_tendsto_log_two_mul_div.const_mul (2 * (α + β + 2))
    rw [mul_zero] at h0
    filter_upwards [h0.eventually (eventually_le_nhds one_pos), eventually_gt_atTop 0] with m h1 hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← mul_div_assoc, div_le_one hm0] at h1
    linarith
  filter_upwards [lemma4 hβ hβα hη0, lemma10_rate hα.le β (η := 1) one_pos,
    l11_max_degree hα.le hβ.le, hpow, hten, hdeg, hL.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with m h4 h10 hmax hpow hten hdeg hL2 hm
  have hp := edgeProb_mem_Icc hα.le (2 * m)
  have hq := edgeProb_mem_Icc hβ.le (2 * m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hHA, hcard, h0H⟩ := l11_setH hm hL2
  set j : Fin (2 * m) := ⟨0, by omega⟩
  have hnL := l11_exp_log hm
  set L := log (2 * m : ℝ) with hLdef
  -- `ρ = P(F_H^{(j)}) ≥ n^{-1 - η}`
  have hδ : deltaN (2 * m) = L / log L := by simp [deltaN, hLdef]
  have hρ : exp (-((1 + η) * L)) ≤ stdProb α β m (EventFHj m j) := by
    rw [eq7 α β hα.le hβ.le hHA j h0H, hδ]
    refine le_trans (exp_le_exp.2 ?_) (h4.trans (eq8 hp hq m #(setH m) _))
    have := mul_le_mul_of_nonneg_right hf (by linarith : (0 : ℝ) ≤ L)
    linarith
  set ρ := stdProb α β m (EventFHj m j) with hρdef
  have hρ1 : ρ ≤ 1 := condProb_le_one hp hq _ _
  -- `ρ |H| ≥ n^{-2η}`
  have hρH : exp (-(2 * η * L)) ≤ ρ * #(setH m) := by
    have hL30 : 0 < L ^ 3 := by positivity
    calc exp (-(2 * η * L)) = exp (-((1 + η) * L)) * (exp L / exp (η * L)) := by
          rw [← exp_sub, ← exp_add]; congr 1; ring
      _ ≤ exp (-((1 + η) * L)) * (exp L / L ^ 3) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (exp_pos _).le hL30 hpow)
            (exp_pos _).le
      _ ≤ ρ * #(setH m) := by
          rw [hnL]
          exact mul_le_mul hρ hcard (by positivity) ((exp_pos _).le.trans hρ)
  have hFH := l11_half_le_one_sub_pow hρ1 (exp_pos _).le
    (exp_le_one_iff.2 (by have := mul_pos hη0 (by linarith : 0 < L); linarith)) hρH
  rw [hρdef, ← stdProb_eventFH α β hHA j h0H] at hFH
  -- off the exceptional events, a vertex of `H` satisfies the condition
  set Q : SimpleGraph (Fin (2 * m)) → Prop := fun G => ∃ i,
    degPlus (stdLabelling m) G i i - degMinus (stdLabelling m) G i i +
      4 * degMinus (stdLabelling m) G i i / (2 * m : ℕ) ≤ 0 with hQ
  set D : SimpleGraph (Fin (2 * m)) → Prop := fun G => ∃ i ∈ (univ : Finset (Fin (2 * m))),
    (α + β + 2) * L ≤ degPlus (stdLabelling m) G i i + degMinus (stdLabelling m) G i i with hD
  have hcover : ∀ G, EventFH m G → (Q G ∨ D G) ∨ ¬ EventDelta m G := by
    intro G hG
    by_contra hno
    simp only [not_or, not_not] at hno
    obtain ⟨⟨hnQ, hnD⟩, hΔ⟩ := hno
    obtain ⟨i, hiA, hi⟩ := eventDelta_and_eventFH_imp G hHA hΔ hG
    refine hnQ ⟨i, ?_⟩
    obtain ⟨e1, e2⟩ := l11_degrees_commA G hiA
    have h1 : degPlus (stdLabelling m) G i i + 1 ≤ degMinus (stdLabelling m) G i i := by
      rw [e1, e2]; exact_mod_cast hi
    have h2 : 0 ≤ degPlus (stdLabelling m) G i i := by rw [e1]; exact Nat.cast_nonneg _
    simp only [hD, mem_univ, true_and, not_exists, not_le] at hnD
    have h3 := hnD i
    have h4 : 4 * degMinus (stdLabelling m) G i i / ((2 * m : ℕ) : ℝ) ≤ 1 := by
      push_cast
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hmono := condProb_mono hp hq (stdLabelling m) hcover
  have hu1 := condProb_or_le hp hq (stdLabelling m) (fun G => Q G ∨ D G)
    (fun G => ¬ EventDelta m G)
  have hu2 := condProb_or_le hp hq (stdLabelling m) Q D
  have hadd := condProb_add_condProb_not hp hq (stdLabelling m) (EventDelta m)
  -- the arithmetic of the rates
  have hrpow : (2 * m : ℝ) ^ (-ε) ≤ exp (-(4 * η * L)) := by
    rw [rpow_def_of_pos (by positivity)]
    refine exp_le_exp.2 ?_
    have h1 : 4 * η ≤ ε := by rw [hη]; linarith [min_le_left ε 1]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ L)
    linarith
  have hr1 : exp (-((2 - 1) * L)) ≤ exp (-(4 * η * L)) := by
    refine exp_le_exp.2 ?_
    have h1 : 4 * η ≤ 1 := by rw [hη]; linarith [min_le_right ε 1]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ L)
    linarith
  have hr2 : exp (1 - L) ≤ 3 * exp (-(4 * η * L)) := by
    have e : exp (1 - L) = exp 1 * exp (-((2 - 1) * L)) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) hr1 (exp_pos _).le (by norm_num)
  have hr3 : 10 * exp (-(4 * η * L)) ≤ exp (-(2 * η * L)) := by
    calc 10 * exp (-(4 * η * L)) ≤ exp (2 * η * L) * exp (-(4 * η * L)) :=
          mul_le_mul_of_nonneg_right hten (exp_pos _).le
      _ = exp (-(2 * η * L)) := by rw [← exp_add]; congr 1; ring
  unfold stdProb at hFH h10 hmax ⊢
  linarith

/-- For `β = 0` and `0 < α ≤ 2`, some vertex is isolated with probability at least `1/18`, for `n`
large, and an isolated vertex `i` satisfies `δ_i + 4 (D⁻)_{ii} / n = 0`. The expected number of
isolated vertices of a community, `μ = m (1 - p)^{m - 1}`, is at least its value at `α = 2`, itself
at least `1/6`, and the second moment method gives `μ (1 - p) ≤ (1 - p + μ) P` (`dis_iso_bound`). -/
theorem l11_vertex_prob_zero {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    ∀ᶠ m : ℕ in atTop, 1 / 18 ≤ stdProb α 0 m (fun G => ∃ i,
      degPlus (stdLabelling m) G i i - degMinus (stdLabelling m) G i i +
        4 * degMinus (stdLabelling m) G i i / (2 * m : ℕ) ≤ 0) := by
  classical
  filter_upwards [dis_mu_at_two] with m hm2
  obtain ⟨hp2, hμ2⟩ := hm2
  have hp := edgeProb_mem_Icc hα.le (2 * m)
  have hq := edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  have hq0 : edgeProb 0 (2 * m) = 0 := by simp [edgeProb]
  have hple := edgeProb_mono_of_le hα.le hα2 (2 * m)
  set p := edgeProb α (2 * m) with hpdef
  have hbound := dis_iso_bound hp hq (by linarith) (stdLabelling m) (C := commA m) (D := commB m)
    (b := true) (fun u hu => dis_mem_commA.1 hu) (fun u hu => by rw [dis_mem_commB.1 hu]; simp)
  rw [dis_card_commA, dis_card_commB, hq0, sub_zero, one_pow, mul_one] at hbound
  have hμ : 1 / 6 ≤ (m : ℝ) * (1 - p) ^ (m - 1) :=
    hμ2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (Nat.cast_nonneg m))
  set μ := (m : ℝ) * (1 - p) ^ (m - 1) with hμdef
  set P := condProb p 0 (stdLabelling m)
    (fun G => ∃ i ∈ commA m, ∀ u ∈ commA m ∪ commB m, ¬ G.Adj i u) with hPdef
  have hP0 : 0 ≤ P := condProb_nonneg hp ⟨le_rfl, zero_le_one⟩ _ _
  have hP : 1 / 18 ≤ P := by
    have e1 : μ / 2 ≤ μ * (1 - p) := by nlinarith
    have e2 : (1 - p + μ) * P ≤ (1 + μ) * P := by nlinarith [hp.1]
    have h3 : μ / 2 ≤ (1 + μ) * P := by linarith
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (show 0 < 1 + μ by linarith) (show 0 < 1 / 18 - P by linarith)]
  refine hP.trans ?_
  unfold stdProb
  rw [hq0]
  refine condProb_mono hp ⟨le_rfl, zero_le_one⟩ _ fun G ⟨i, hi, hiso⟩ => ⟨i, le_of_eq ?_⟩
  have hnb : ∀ u, ¬ G.Adj i u := fun u =>
    hiso u (by rw [dis_commA_union_commB]; exact mem_univ u)
  simp [degPlus, degMinus, hnb]

/-- For `α > β ≥ 0` with `f(α, β) ≤ 1` and every `ε > 0`,
`P(λ_max(Γ^{⊥1}) ≥ (α - β) log n) ≥ n^{-ε}` for `n` large: the second hypothesis of Lemma 11 fails
at and below the threshold. -/
theorem l11_perp_prob_ge {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hf : thresholdF α β ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (2 * m : ℝ) ^ (-ε) ≤ stdProb α β m (fun G =>
      (α - β) * log (2 * m) ≤ External.Tropp2012.lambdaMax (gammaPerpOne α β m G)) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  have hvertex : ∀ᶠ m : ℕ in atTop, (2 * m : ℝ) ^ (-ε) ≤ stdProb α β m (fun G => ∃ i,
      degPlus (stdLabelling m) G i i - degMinus (stdLabelling m) G i i +
        4 * degMinus (stdLabelling m) G i i / (2 * m : ℕ) ≤ 0) := by
    rcases hβ.lt_or_eq with hβ0 | hβ0
    · exact l11_vertex_prob_of_pos hβ0 hβα hf hε
    · subst hβ0
      have hα2 : α ≤ 2 := by
        simp only [thresholdF, mul_zero, Real.sqrt_zero, sub_zero, add_zero] at hf
        linarith
      have h2m : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
      filter_upwards [l11_vertex_prob_zero hα hα2, ((tendsto_rpow_neg_atTop hε).comp h2m).eventually
        (eventually_le_nhds (show (0 : ℝ) < 1 / 18 by norm_num))] with m h1 h2
      exact le_trans h2 h1
  filter_upwards [hvertex, dis_edgeProb_two_mul_eq α, dis_edgeProb_two_mul_eq β,
    eventually_ge_atTop 2] with m hv hpα hpβ hm
  refine hv.trans (condProb_mono (edgeProb_mem_Icc hα.le _) (edgeProb_mem_Icc hβ _) _
    fun G ⟨i, hi⟩ => ?_)
  refine le_trans (le_of_eq ?_)
    (l11_le_lambdaMax (stdLabelling m) (stdLabelling_mem m) (by omega) _ _ G i hi)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [hpα, hpβ]
  push_cast
  field_simp

open External.Tropp2012 in
/-- **Lemma 11** (`lemma:lemma2SDP`): if `P(λ_max(Γ^1) ≥ n - 2β log n) < n^{-ε}` and
`P(λ_max(Γ^{⊥1}) ≥ (α - β) log n) < n^{-ε}` for some `ε > 0` and `n` large, then condition (21)
holds with high probability.

Departure from the paper: the paper bounds the quadratic form of `C - Γ` on the line of `1` by the
first hypothesis, and on the orthogonal complement of `1` and `g` by the second, and concludes that
`C - Γ` is positive definite on the orthogonal complement of `g`. That conclusion also needs a bound
on the cross terms `1ᵀ Γ v`, for `v` orthogonal to `1` and `g`, which do not vanish and which the
hypotheses do not control: on six vertices there are graphs where both bounds hold and `C - Γ` is
not positive semidefinite. The proof here splits on the threshold `f(α, β)` instead. For
`f(α, β) > 1` the conclusion holds without the hypotheses, by the analysis of the dual certificate
of Hajek, Wu and Xu (2016) and of Bandeira (2018) (`sharp_certificate`). For `f(α, β) ≤ 1` the
second hypothesis fails for every `ε > 0` (`l11_perp_prob_ge`): with probability at least `n^{-ε}`
some vertex `i` has more neighbours in the other community than in its own, or is isolated when
`β = 0`, and the vector `e_i - (1/n) 1 - (g_i/n) g` gives `λ_max(Γ^{⊥1}) ≥ (α - β) log n`. -/
theorem lemma11 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => 2 * m - 2 * β * log (2 * m) ≤ lambdaMax (gammaOne α β m G)) <
          (2 * m : ℝ) ^ (-ε) ∧
        stdProb α β m (fun G => (α - β) * log (2 * m) ≤ lambdaMax (gammaPerpOne α β m G)) <
          (2 * m : ℝ) ^ (-ε)) :
    Tendsto (fun m => stdProb α β m
        (Condition21 (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 1) := by
  rcases lt_or_ge 1 (thresholdF α β) with hf | hf
  · exact sharp_certificate hβ hβα hf
  · obtain ⟨ε, hε, hev⟩ := h
    obtain ⟨m, h1, h2⟩ := (hev.and (l11_perp_prob_ge hβ hβα hf hε)).exists
    exact absurd h1.2 (not_lt.2 h2)

end Abbe2016
