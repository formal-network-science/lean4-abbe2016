module

public import Abbe2016.SDP.SharpCertificate
public import Abbe2016.Model.Isolated

/-! # Lemma 11: from the projections of `Γ` to condition (21)

Lemma 11 derives condition (21) from bounds on the probabilities that the largest eigenvalues of the
projections `Γ^1` and `Γ^{⊥1}` reach `n - 2β log n` and `(α - β) log n`, the eigenvalues of `C` on
`1` and on the orthogonal complement of `1` and `g`.

`lemma11_margin`, the form that Theorem 3 uses, takes the bounds with a margin, at
`(1 - η)(n - 2β log n)` and `(1 - η)(α - β) log n` for some `η > 0`. Its proof bounds the quadratic
form of `C - Γ` on the line of `1` and on the orthogonal complement of `1` and `g`, as the paper
does, and the margins absorb the cross terms between the two (`l11_condition21_of_gap`).

`lemma11` is the statement of the paper, without a margin. The two cases of its proof are separated
by the threshold `f(α, β) = 1`. Above it, condition (21) holds with high probability
(`sharp_certificate`). At and below it, the hypothesis on `Γ^{⊥1}` fails (`l11_perp_prob_ge`):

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

/-! ### The projections on the line of `1` and on its orthogonal complement -/

/-- `Q v` is constant, the mean of the entries of `v`. -/
theorem l11_projOne_mulVec (v : Fin n → ℝ) : projOne n *ᵥ v = fun _ => (∑ i, v i) / n := by
  ext k
  simp only [projOne, onesMatrix, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one, ← mul_sum]
  ring

/-- `Qᵀ = Q`. -/
theorem l11_projOne_isSymm : (projOne n).IsSymm := by
  ext i j
  simp [projOne, onesMatrix]

/-- `Pᵀ = P`. -/
theorem l11_projPerpOne_isSymm : (projPerpOne n).IsSymm := by
  rw [Matrix.IsSymm, projPerpOne, Matrix.transpose_sub, Matrix.transpose_one,
    l11_projOne_isSymm.eq]

/-- `P w = w` for `w` orthogonal to `1`. -/
theorem l11_projPerpOne_mulVec {w : Fin n → ℝ} (hw : (fun _ => (1 : ℝ)) ⬝ᵥ w = 0) :
    projPerpOne n *ᵥ w = w := by
  have h : ∑ i, w i = 0 := by simpa [dotProduct] using hw
  rw [projPerpOne, Matrix.sub_mulVec, Matrix.one_mulVec, l11_projOne_mulVec, h, zero_div]
  ext
  simp

/-- `Cᵀ = C`. -/
theorem l11_cMatrix_isSymm (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ) :
    (cMatrix σ p q).IsSymm := by
  ext a b
  rw [transpose_apply, cMatrix_apply σ hσ, cMatrix_apply σ hσ]
  simp only [eq_comm (a := b), eq_comm (a := σ b)]

/-- `1ᵀ g = 0`: the communities have the same size. -/
theorem l11_one_dotProduct_signVector (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) :
    (fun _ => (1 : ℝ)) ⬝ᵥ signVector σ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dotProduct]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨h1, h2, -⟩ := cMatrix_eigen σ hσ 0 0
  have h3 : signVector σ ⬝ᵥ (cMatrix σ 0 0 *ᵥ fun _ => 1) =
      (fun _ => (1 : ℝ)) ⬝ᵥ (cMatrix σ 0 0 *ᵥ signVector σ) :=
    (l11_cMatrix_isSymm σ hσ 0 0).dotProduct_mulVec_comm
  rw [h1, h2, dotProduct_zero, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by simpa using hn')

/-- `Γᵀ = Γ`. -/
theorem l11_gammaMatrix_isSymm (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (G : SimpleGraph (Fin n)) : (gammaMatrix σ p q G).IsSymm := by
  rw [Matrix.IsSymm, gammaMatrix, Matrix.transpose_sub, (l11_cMatrix_isSymm σ hσ p q).eq,
    l11_certMatrix_transpose]

/-- The largest eigenvalue of the projection `S Γ S` bounds the quadratic form of `Γ` on the range
of `S`: `wᵀ Γ w ≤ λ_max(S Γ S) |w|²` when `S w = w`. -/
theorem l11_quad_gammaMatrix_le (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (G : SimpleGraph (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) {w : Fin n → ℝ}
    (hw : S *ᵥ w = w) : w ⬝ᵥ (gammaMatrix σ p q G *ᵥ w) ≤
      External.Tropp2012.lambdaMax (S * gammaMatrix σ p q G * S) * (w ⬝ᵥ w) := by
  have hsymm : (S * gammaMatrix σ p q G * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS.eq,
      (l11_gammaMatrix_isSymm σ hσ p q G).eq, Matrix.mul_assoc]
  have h := hsymm.dotProduct_mulVec_le_sSup_spectrum w
  rwa [hS.dotProduct_conj_mulVec, hw] at h

/-- `C - Γ = 2 L_SBM + 11ᵀ`, as quadratic forms. -/
theorem l11_quad_certMatrix_eq_sub (σ : Fin n → Bool) (p q : ℝ) (G : SimpleGraph (Fin n))
    (x : Fin n → ℝ) : x ⬝ᵥ (certMatrix σ G *ᵥ x) =
      x ⬝ᵥ (cMatrix σ p q *ᵥ x) - x ⬝ᵥ (gammaMatrix σ p q G *ᵥ x) := by
  rw [gammaMatrix, Matrix.sub_mulVec, dotProduct_sub, sub_sub_cancel]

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

/-! ### Condition (21) from bounds with a margin -/

/-- The deterministic part of Lemma 11 with a margin. If `λ_max(Γ^1) ≤ n (1 - 2q) - s` and
`λ_max(Γ^{⊥1}) ≤ n (p - q) - t`, where `n (1 - 2q)` and `n (p - q)` are the eigenvalues of `C` on
`1` and on the orthogonal complement of `1` and `g`, and if `s > 0` and `16 |deg⁻|² < n s t`, then
condition (21) holds. For `x = a 1 + v` with `v` orthogonal to `1` and `g`,
`xᵀ (C - Γ) x = a² 1ᵀ (C - Γ) 1 - 8 a (deg⁻)ᵀ v + vᵀ (C - Γ) v ≥ n s a² - 8 a (deg⁻)ᵀ v + t |v|²`,
since `(C - Γ) 1 = n 1 - 4 (deg⁻)`, and the discriminant of the right side is negative by the
Cauchy-Schwarz inequality. -/
theorem l11_condition21_of_gap (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) {p q s t : ℝ}
    (hs : 0 < s) (G : SimpleGraph (Fin n))
    (h1 : External.Tropp2012.lambdaMax (projOne n * gammaMatrix σ p q G * projOne n) ≤
      n * (1 - 2 * q) - s)
    (h2 : External.Tropp2012.lambdaMax (projPerpOne n * gammaMatrix σ p q G * projPerpOne n) ≤
      n * (p - q) - t)
    (hd : 16 * ∑ j, degMinus σ G j j ^ 2 < n * s * t) : Condition21 σ p q G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine l11_condition21_of_pos σ hσ hn p q G fun x hx0 hgx => ?_
  set M := certMatrix σ G with hM
  set g := signVector σ with hg
  set o : Fin n → ℝ := fun _ => 1 with ho
  have hMt : M.IsSymm := l11_certMatrix_transpose σ G
  have hoo : o ⬝ᵥ o = n := by simp [ho, dotProduct]
  have hog : o ⬝ᵥ g = 0 := l11_one_dotProduct_signVector σ hσ
  -- `x = a 1 + v` with `v` orthogonal to `1` and to `g`
  set a := (o ⬝ᵥ x) / n with ha
  set v := x - a • o with hv
  have hxv : x = a • o + v := by rw [hv, add_sub_cancel]
  have hov : o ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, hoo, smul_eq_mul, ha, div_mul_cancel₀ _ hn0.ne',
      sub_self]
  have hgv : g ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_comm g o, hog, hgx, smul_zero, sub_zero]
  have hvv : 0 ≤ v ⬝ᵥ v := sum_nonneg fun j _ => mul_self_nonneg (v j)
  -- the form on the line of `1`
  have hline : n * s ≤ o ⬝ᵥ (M *ᵥ o) := by
    have hQ : projOne n *ᵥ o = o := by
      rw [l11_projOne_mulVec]
      simp [ho, div_self hn0.ne']
    have h := l11_quad_gammaMatrix_le σ hσ p q G l11_projOne_isSymm hQ
    have h' := mul_le_mul_of_nonneg_right h1 hn0.le
    rw [hoo] at h
    rw [hM, l11_quad_certMatrix_eq_sub σ p q, (cMatrix_eigen σ hσ p q).1, dotProduct_smul, hoo,
      smul_eq_mul]
    linarith
  -- the form on the orthogonal complement of `1` and `g`
  have hperp : t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
    have h := l11_quad_gammaMatrix_le σ hσ p q G l11_projPerpOne_isSymm (l11_projPerpOne_mulVec hov)
    have h' := mul_le_mul_of_nonneg_right h2 hvv
    rw [hM, l11_quad_certMatrix_eq_sub σ p q, (cMatrix_eigen σ hσ p q).2.2 v hov hgv,
      dotProduct_smul, smul_eq_mul]
    linarith
  -- the cross term
  set c := ∑ j, v j * degMinus σ G j j with hc
  have hcross : v ⬝ᵥ (M *ᵥ o) = -4 * c := by
    have h : ∀ j, (M *ᵥ o) j = n - 4 * degMinus σ G j j := l11_certMatrix_mulVec_one σ G
    have h0 : ∑ j, v j = 0 := by simpa [dotProduct, ho] using hov
    simp only [dotProduct, h, mul_sub, sum_sub_distrib, ← sum_mul, h0, hc, mul_sum]
    rw [zero_mul, zero_sub, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hcs : c ^ 2 ≤ (v ⬝ᵥ v) * ∑ j, degMinus σ G j j ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ v fun j => degMinus σ G j j
    have e : v ⬝ᵥ v = ∑ j, v j ^ 2 := by simp [dotProduct, sq]
    rwa [e]
  have hform : x ⬝ᵥ (M *ᵥ x) = a ^ 2 * (o ⬝ᵥ (M *ᵥ o)) - 8 * a * c + v ⬝ᵥ (M *ᵥ v) := by
    rw [hxv, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      hMt.dotProduct_mulVec_comm (x := o) (y := v), hcross]
    simp only [smul_eq_mul]
    ring
  have hlow : n * s * a ^ 2 - 8 * a * c + t * (v ⬝ᵥ v) ≤ x ⬝ᵥ (M *ᵥ x) := by
    have := mul_le_mul_of_nonneg_left hline (sq_nonneg a)
    rw [hform]
    linarith
  refine lt_of_lt_of_le ((mul_pos_iff_of_pos_left (mul_pos hn0 hs)).1 ?_) hlow
  rcases hvv.eq_or_lt with hv0 | hv0
  · -- `v = 0`, so `a ≠ 0`
    have hv0' : v = 0 := dotProduct_self_eq_zero.1 hv0.symm
    have ha0 : a ≠ 0 := by
      rintro h0
      exact hx0 (by rw [hxv, h0, hv0', zero_smul, zero_add])
    have hc0 : c = 0 := by simp [hc, hv0']
    rw [hc0, ← hv0]
    have : 0 < (n * s) * (n * s * a ^ 2) := by positivity
    linarith
  · have h := mul_pos hv0 (sub_pos.2 hd)
    nlinarith [sq_nonneg (n * s * a - 4 * c)]

/-! ### A vertex that makes the projection of `Γ` large -/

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
  have hMt : M.IsSymm := l11_certMatrix_transpose σ G
  have hMg : M *ᵥ g = 0 := sdp_certMatrix_mulVec_signVector σ hσ G
  have hgg : g ⬝ᵥ g = n := by simp [hg, dotProduct, sdp_signVector_mul_self]
  have hoo : o ⬝ᵥ o = n := by simp [ho, dotProduct]
  have hgi : g i * g i = 1 := sdp_signVector_mul_self σ i
  have hog : o ⬝ᵥ g = 0 := l11_one_dotProduct_signVector σ hσ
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
      rw [h1, hw, sub_dotProduct, smul_dotProduct, hMt.dotProduct_mulVec_comm (x := g) (y := u),
        hMg, dotProduct_zero, smul_zero, sub_zero]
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
        hMt.dotProduct_mulVec_comm (x := o) (y := Pi.single i 1), h3, h4, h5]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [h2, h7]
    have h8 : 0 ≤ 4 / (n : ℝ) ^ 2 * ∑ j, degMinus σ G j j := by positivity
    linarith
  -- `P w = w` and `C w = n (p - q) w`
  have hR := l11_quad_gammaMatrix_le σ hσ p q G l11_projPerpOne_isSymm (l11_projPerpOne_mulVec how)
  rw [hM, l11_quad_certMatrix_eq_sub σ p q, (cMatrix_eigen σ hσ p q).2.2 w how hgw,
    dotProduct_smul, smul_eq_mul] at hMw
  exact le_of_mul_le_mul_right (by linarith) hww0

/-! ### The probability of such a vertex at and below the threshold -/

/-- For a vertex `j` of `A`, `(D⁺)_{jj}` and `(D⁻)_{jj}` are its numbers of neighbours in `A` and
in `B`. -/
theorem l11_degrees_commA {m : ℕ} (G : SimpleGraph (Fin (2 * m))) {j : Fin (2 * m)}
    (hj : j ∈ commA m) : degPlus (stdLabelling m) G j j = nbrsIn G j (commA m) ∧
      degMinus (stdLabelling m) G j j = nbrsIn G j (commB m) := by
  classical
  have hjA : stdLabelling m j = true := mem_commA.1 hj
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
  have hL := tendsto_log_two_mul_atTop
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
    have h0 := tendsto_log_two_mul_div.const_mul (2 * (α + β + 2))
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
    rw [eq7 α β hHA j h0H, hδ]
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
  have hadd := condProb_add_condProb_not (edgeProb α (2 * m)) (edgeProb β (2 * m))
    (stdLabelling m) (EventDelta m)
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
at least `1/6`, and the second moment method gives `μ (1 - p) ≤ (1 - p + μ) P`
(`condProb_exists_isolated_ge`). -/
theorem l11_vertex_prob_zero {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2) :
    ∀ᶠ m : ℕ in atTop, 1 / 18 ≤ stdProb α 0 m (fun G => ∃ i,
      degPlus (stdLabelling m) G i i - degMinus (stdLabelling m) G i i +
        4 * degMinus (stdLabelling m) G i i / (2 * m : ℕ) ≤ 0) := by
  classical
  filter_upwards [isolated_mean_at_two] with m hm2
  obtain ⟨hp2, hμ2⟩ := hm2
  have hp := edgeProb_mem_Icc hα.le (2 * m)
  have hq := edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  have hq0 : edgeProb 0 (2 * m) = 0 := by simp [edgeProb]
  have hple := edgeProb_mono_of_le hα2 (2 * m)
  set p := edgeProb α (2 * m) with hpdef
  have hbound := condProb_exists_isolated_ge hp hq (by linarith) (stdLabelling m) (C := commA m)
    (D := commB m) (b := true) (fun u hu => mem_commA.1 hu)
    (fun u hu => by rw [mem_commB.1 hu]; simp)
  rw [card_commA, card_commB, hq0, sub_zero, one_pow, mul_one] at hbound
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
    hiso u (by rw [commA_union_commB]; exact mem_univ u)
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
  filter_upwards [hvertex, edgeProb_two_mul_eventually_eq α, edgeProb_two_mul_eventually_eq β,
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
/-- **Lemma 11** (`lemma:lemma2SDP`), with a margin: if, for some `η > 0` and `ε > 0` and for `n`
large, `P(λ_max(Γ^1) ≥ (1 - η)(n - 2β log n)) < n^{-ε}` and
`P(λ_max(Γ^{⊥1}) ≥ (1 - η)(α - β) log n) < n^{-ε}`, then condition (21) holds with high probability.

As in the paper, the first bound and the eigenvalue `n - 2β log n` of `C` bound the quadratic form
of `C - Γ` on the line of `1`, and the second bound and the eigenvalue `(α - β) log n` bound it on
the orthogonal complement of `1` and `g`.

Departure from the paper: the paper has no margin (`η = 0`), and its proof leaves out the cross
terms `1ᵀ Γ v`, for `v` orthogonal to `1` and `g`. They do not vanish: `(C - Γ) 1 = n 1 - 4 (deg⁻)`,
where `deg⁻` is the vector of the degrees across the communities, so `1ᵀ Γ v = 4 (deg⁻)ᵀ v`. Here
`|1ᵀ Γ v| ≤ 4 |deg⁻| |v|`, where `|deg⁻|² = O(n log² n)` with high probability by Chernoff's bound
for the degrees (`l11_max_degree`), and the margins `η n (n - 2β log n)` on `1` and
`η (α - β) log n` on the complement, whose product is of order `n² log n`, absorb them
(`l11_condition21_of_gap`). Without the margin the two bounds do not imply condition (21): on six
vertices there are graphs where both hold and `C - Γ` is not positive semidefinite. The bounds of
Lemmas 12 and 13 hold with a margin (`lemma12_margin`, `lemma13_margin`), so Theorem 3 uses this
form. It keeps the two hypotheses of the paper's lemma, although the first one always holds, by
`lemma12_margin`. -/
theorem lemma11_margin {α β η : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hη : 0 < η)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => (1 - η) * (2 * m - 2 * β * log (2 * m)) ≤
          lambdaMax (gammaOne α β m G)) < (2 * m : ℝ) ^ (-ε) ∧
        stdProb α β m (fun G => (1 - η) * ((α - β) * log (2 * m)) ≤
          lambdaMax (gammaPerpOne α β m G)) < (2 * m : ℝ) ^ (-ε)) :
    Tendsto (fun m => stdProb α β m
        (Condition21 (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 1) := by
  obtain ⟨ε, hε, hev⟩ := h
  have hα0 : 0 < α := lt_of_le_of_lt hβ hβα
  have hαβ : 0 < α - β := sub_pos.2 hβα
  have hL := tendsto_log_two_mul_atTop
  have h2m : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  -- the probabilities of the three exceptional events tend to `0`
  have hlow : Tendsto (fun m : ℕ => 1 - ((2 * m : ℝ) ^ (-ε) + (2 * m : ℝ) ^ (-ε) +
      exp (1 - log (2 * m)))) atTop (𝓝 1) := by
    have h1 := (tendsto_rpow_neg_atTop hε).comp h2m
    have h2 : Tendsto (fun m : ℕ => exp (1 - log (2 * m))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp hL)
        |>.congr fun m => by simp [sub_eq_add_neg])
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((h1.add h1).add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun m => condProb_le_one (edgeProb_mem_Icc hα0.le _)
      (edgeProb_mem_Icc hβ _) _ _)
  -- the margins absorb the cross terms once `16 (α + β + 2)² log n < η² (α - β) m`
  have hδ : 0 < η ^ 2 * (α - β) / (16 * (α + β + 2) ^ 2) := by positivity
  filter_upwards [hev, l11_max_degree hα0.le hβ,
    tendsto_log_two_mul_div.eventually (gt_mem_nhds hδ), hL.eventually_gt_atTop 0,
    edgeProb_two_mul_eventually_eq α, edgeProb_two_mul_eventually_eq β, eventually_ge_atTop 1,
    (tendsto_edgeProb_two_mul β).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with m hbounds hmax hbig hL0 hpα hpβ hm hq4
  have hp := edgeProb_mem_Icc hα0.le (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; rfl
  have e1 : 2 * (m : ℝ) - 2 * β * log (2 * m) = 2 * m * (1 - 2 * edgeProb β (2 * m)) := by
    rw [hpβ]; field_simp
  have e2 : (α - β) * log (2 * m : ℝ) = 2 * m * (edgeProb α (2 * m) - edgeProb β (2 * m)) := by
    rw [hpα, hpβ]; field_simp
  rw [div_lt_iff₀ hm0, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hbig
  set σ := stdLabelling m with hσ
  set p := edgeProb α (2 * m) with hpdef
  set q := edgeProb β (2 * m) with hqdef
  set L := log (2 * m : ℝ) with hLdef
  set E₁ : SimpleGraph (Fin (2 * m)) → Prop := fun G =>
    (1 - η) * (2 * m - 2 * β * L) ≤ lambdaMax (gammaOne α β m G) with hE₁
  set E₂ : SimpleGraph (Fin (2 * m)) → Prop := fun G =>
    (1 - η) * ((α - β) * L) ≤ lambdaMax (gammaPerpOne α β m G) with hE₂
  set E₃ : SimpleGraph (Fin (2 * m)) → Prop := fun G => ∃ i ∈ (univ : Finset (Fin (2 * m))),
    (α + β + 2) * L ≤ degPlus σ G i i + degMinus σ G i i with hE₃
  -- off the exceptional events, the bounds of `l11_condition21_of_gap` hold
  have hcover : ∀ G, ¬ Condition21 σ p q G → (E₁ G ∨ E₂ G) ∨ E₃ G := by
    intro G hG
    by_contra hno
    push Not at hno
    obtain ⟨⟨h1, h2⟩, h3⟩ := hno
    simp only [hE₁, hE₂, hE₃, mem_univ, true_and, not_exists, not_le] at h1 h2 h3
    refine hG (l11_condition21_of_gap σ (stdLabelling_mem m) (s := η * (2 * m * (1 - 2 * q)))
      (t := η * ((α - β) * L)) (mul_pos hη (mul_pos (by positivity) (by linarith))) G
      (h1.le.trans (le_of_eq ?_)) (h2.le.trans (le_of_eq ?_)) ?_)
    · rw [hcast, e1]; ring
    · rw [hcast, e2]; ring
    · have hdeg : ∀ j, degMinus σ G j j ^ 2 ≤ ((α + β + 2) * L) ^ 2 := by
        intro j
        have h4 : 0 ≤ degPlus σ G j j := by simp only [degPlus, diagonal_apply_eq]; positivity
        have h5 : 0 ≤ degMinus σ G j j := by simp only [degMinus, diagonal_apply_eq]; positivity
        exact pow_le_pow_left₀ h5 (by linarith [h3 j]) 2
      have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * m)))) => hdeg j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcast] at hsum
      have h6 := mul_lt_mul_of_pos_left hbig (by positivity : 0 < 2 * (m : ℝ) * L)
      have h7 : 0 ≤ (m : ℝ) ^ 2 * η ^ 2 * ((α - β) * L) * (1 / 2 - 2 * q) :=
        mul_nonneg (by positivity) (by linarith)
      rw [hcast]
      nlinarith
  have hadd := condProb_add_condProb_not p q σ (Condition21 σ p q)
  have hmono := condProb_mono hp hq σ hcover
  have hu1 := condProb_or_le hp hq σ (fun G => E₁ G ∨ E₂ G) E₃
  have hu2 := condProb_or_le hp hq σ E₁ E₂
  obtain ⟨hb1, hb2⟩ := hbounds
  unfold stdProb at hb1 hb2 hmax ⊢
  linarith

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
`f(α, β) > 1` the conclusion holds without the hypotheses, by the dual certificate
(`sharp_certificate`). The result is Theorem 2 of Hajek, Wu and Xu (2016) and Corollary 3.15 of
Bandeira (2018); the argument is that of Hajek, Wu and Xu, with Feige and Ofek's theorem in place of
their Theorem 5. For `f(α, β) ≤ 1` the second hypothesis fails for every `ε > 0`
(`l11_perp_prob_ge`): with probability at least `n^{-ε}` some vertex `i` has more neighbours in the
other community than in its own, or is isolated when `β = 0`, and the vector
`e_i - (1/n) 1 - (g_i/n) g` gives `λ_max(Γ^{⊥1}) ≥ (α - β) log n`. With a margin in the hypotheses,
the argument of the paper goes through (`lemma11_margin`). -/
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
