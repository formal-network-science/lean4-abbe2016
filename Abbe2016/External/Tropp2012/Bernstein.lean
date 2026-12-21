module

public import Mathlib

/-! # Tropp (2012): the scalar Bernstein inequality

The proofs of Lemmas 8 and 9 apply "Bernstein's inequality" without a reference. The form they
need, for summands bounded above, is the case of dimension `1` of the paper's Theorem 5, J. A.
Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of Computational
Mathematics 12(4), 389–434 (2012), <https://doi.org/10.1007/s10208-011-9099-z>, Theorem 1.4: for
independent centred real random variables `X_1, …, X_N` with `X_i ≤ b` almost surely and
`∑ E X_i² ≤ v`, and every `t ≥ 0`, `P(∑ X_i ≥ t) ≤ exp(-(t²/2) / (v + b t/3))`.

The proof here is the classical one for scalars, by Chernoff's method, and does not go through
matrices. -/

@[expose] public section

namespace External.Tropp2012

open MeasureTheory ProbabilityTheory Finset Real

/-- `(1 - x/3) e^x ≤ 1 + 2x/3 + x²/6` for every real `x`. The difference
`f(x) = 1 + 2x/3 + x²/6 - (1 - x/3) e^x` vanishes at `0`, and `f' = g/3` with
`g(x) = 2 + x - (2 - x) e^x`, which vanishes at `0` and is nondecreasing, since
`g'(x) = 1 - (1 - x) e^x ≥ 0` by `1 - x ≤ e^{-x}`. -/
private lemma ext_one_sub_mul_exp_le (x : ℝ) :
    (1 - x / 3) * exp x ≤ 1 + 2 * x / 3 + x ^ 2 / 6 := by
  have hgd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 2 + y - (2 - y) * exp y)
      (1 - (1 - y) * exp y) y := by
    intro y
    have h := ((hasDerivAt_const y (2 : ℝ)).add (hasDerivAt_id y)).sub
      (((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y)).mul (hasDerivAt_exp y))
    convert h using 1
    · funext z
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
    · simp only [Pi.sub_apply, id]
      ring
  have hg : Monotone (fun y : ℝ => 2 + y - (2 - y) * exp y) := by
    refine monotone_of_deriv_nonneg (fun y => (hgd y).differentiableAt) fun y => ?_
    rw [(hgd y).deriv]
    have h1 := add_one_le_exp (-y)
    have h2 : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos y]
  have hg0 : (fun y : ℝ => 2 + y - (2 - y) * exp y) 0 = 0 := by simp
  have hfd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 + 2 * y / 3 + y ^ 2 / 6 - (1 - y / 3) * exp y)
      ((2 + y - (2 - y) * exp y) / 3) y := by
    intro y
    have h := (((hasDerivAt_const y (1 : ℝ)).add (((hasDerivAt_id y).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 2 y).div_const 6)).sub
      (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).div_const 3)).mul (hasDerivAt_exp y))
    convert h using 1
    · funext z
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id]
      norm_num
      ring
  set f := fun y : ℝ => 1 + 2 * y / 3 + y ^ 2 / 6 - (1 - y / 3) * exp y with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hf0 : f 0 = 0 := by simp [hf]
  suffices 0 ≤ f x by simp only [hf] at this; linarith
  rw [← hf0]
  rcases le_total 0 x with hx | hx
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hfc.continuousOn
      (fun y _ => (hfd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      Set.self_mem_Ici hx hx
    rw [interior_Ici] at hy
    rw [(hfd y).deriv]
    have := hg (le_of_lt hy)
    rw [hg0] at this
    linarith
  · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hfc.continuousOn
      (fun y _ => (hfd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      hx Set.self_mem_Iic hx
    rw [interior_Iic] at hy
    rw [(hfd y).deriv]
    have := hg (le_of_lt hy)
    rw [hg0] at this
    linarith

/-- Bernstein's bound on the exponential: `e^x ≤ 1 + x + x²/(2(1 - x/3))` for `x < 3`. -/
private lemma ext_exp_le {x : ℝ} (hx : x < 3) :
    exp x ≤ 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
  have h := ext_one_sub_mul_exp_le x
  have hpos : 0 < 1 - x / 3 := by linarith
  rw [← sub_nonneg]
  have e : 1 + x + x ^ 2 / (2 * (1 - x / 3)) - exp x =
      (1 + 2 * x / 3 + x ^ 2 / 6 - (1 - x / 3) * exp x) / (1 - x / 3) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) hpos.le

/-- Bernstein's bound on the moment generating function: for a centred variable `Y ≤ b`, and
`0 ≤ s` with `s b < 3`, `E e^{s Y} ≤ exp(s² E Y² / (2 (1 - s b/3)))`. -/
private lemma ext_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) {b : ℝ} (hbound : ∀ᵐ ω ∂μ, Y ω ≤ b)
    (hint : Integrable (fun ω => Y ω ^ 2) μ) (hcent : ∫ ω, Y ω ∂μ = 0)
    {s : ℝ} (hs : 0 ≤ s) (hsb : s * b < 3) :
    mgf Y μ s ≤ exp (s ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - s * b / 3))) := by
  have hpos : 0 < 1 - s * b / 3 := by linarith
  set c := 1 / (2 * (1 - s * b / 3)) with hc
  have hY1 : Integrable Y μ :=
    ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hint).integrable (by norm_num)
  have hpt : ∀ᵐ ω ∂μ, exp (s * Y ω) ≤ 1 + s * Y ω + c * s ^ 2 * Y ω ^ 2 := by
    filter_upwards [hbound] with ω hω
    have hx : s * Y ω ≤ s * b := mul_le_mul_of_nonneg_left hω hs
    have h1 := ext_exp_le (x := s * Y ω) (by linarith)
    have h2 : (s * Y ω) ^ 2 / (2 * (1 - s * Y ω / 3)) ≤ (s * Y ω) ^ 2 / (2 * (1 - s * b / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h3 : (s * Y ω) ^ 2 / (2 * (1 - s * b / 3)) = c * s ^ 2 * Y ω ^ 2 := by
      rw [hc]; ring
    linarith
  have hint_exp : Integrable (fun ω => exp (s * Y ω)) μ :=
    integrable_exp_mul_of_le s b hs hY.aemeasurable hbound
  have hint_lin : Integrable (fun ω => 1 + s * Y ω) μ := (integrable_const 1).add (hY1.const_mul s)
  have hint_rhs : Integrable (fun ω => 1 + s * Y ω + c * s ^ 2 * Y ω ^ 2) μ :=
    hint_lin.add (hint.const_mul (c * s ^ 2))
  calc mgf Y μ s = ∫ ω, exp (s * Y ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + s * Y ω + c * s ^ 2 * Y ω ^ 2) ∂μ := integral_mono_ae hint_exp hint_rhs hpt
    _ = 1 + c * s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
        rw [integral_add hint_lin (hint.const_mul _), integral_add (integrable_const 1)
          (hY1.const_mul s), integral_const_mul, integral_const_mul, hcent]
        simp
    _ ≤ exp (c * s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) := by
        linarith [add_one_le_exp (c * s ^ 2 * ∫ ω, Y ω ^ 2 ∂μ)]
    _ = exp (s ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - s * b / 3))) := by
        rw [hc]; ring_nf

/-- **Bernstein's inequality** (Tropp 2012, Theorem 1.4, in dimension `1`): for independent
centred real random variables bounded above by `b`, with `∑ E X_i² ≤ v`,
`P(∑ X_i ≥ t) ≤ exp(-(t²/2) / (v + b t/3))`.

Proof: Chernoff's method. Bernstein's bound `E e^{s X_i} ≤ exp(s² E X_i² / (2 (1 - s b/3)))` for
`0 ≤ s < 3/b` (from `e^x ≤ 1 + x + x²/(2 (1 - x/3))` for `x < 3`, and `1 + y ≤ e^y`), and the
moment generating function of the sum, the product of those of the independent summands, give
`P(∑ X_i ≥ t) ≤ exp(-s t + s² v / (2 (1 - s b/3)))`; then `s = t/(v + b t/3)`. When `v = 0`
this `s` is `3/b`, outside the range, and `s = 3/(2b)` gives the same bound. -/
theorem bernstein {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (X : Fin N → Ω → ℝ) (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    {b v : ℝ} (hb : 0 ≤ b) (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hint : ∀ i, Integrable (fun ω => X i ω ^ 2) μ) (hcent : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hv : ∑ i, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, X i ω} ≤ exp (-(t ^ 2 / 2) / (v + b * t / 3)) := by
  have hv0 : 0 ≤ v :=
    le_trans (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (X i ω)) hv
  -- Chernoff's bound `P(S ≥ t) ≤ e^{-s t} E e^{s S}`, with the moment generating function of the
  -- sum the product of those of the summands, each bounded by Bernstein's bound
  have hchernoff : ∀ s : ℝ, 0 ≤ s → s * b < 3 →
      μ.real {ω | t ≤ ∑ i, X i ω} ≤ exp (-s * t + s ^ 2 * v / (2 * (1 - s * b / 3))) := by
    intro s hs hsb
    have hpos : 0 < 1 - s * b / 3 := by linarith
    have hint_i : ∀ i, Integrable (fun ω => exp (s * X i ω)) μ := fun i =>
      integrable_exp_mul_of_le s b hs (hmeas i).aemeasurable (hbound i)
    have hint_sum : Integrable (fun ω => exp (s * (∑ i, X i) ω)) μ :=
      hindep.integrable_exp_mul_sum hmeas fun i _ => hint_i i
    have h1 := measure_ge_le_exp_mul_mgf (X := ∑ i, X i) t hs hint_sum
    have hset : {ω | t ≤ ∑ i, X i ω} = {ω | t ≤ (∑ i, X i) ω} := by
      ext ω; simp [Finset.sum_apply]
    rw [hset, exp_add]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    rw [hindep.mgf_sum hmeas]
    calc ∏ i, mgf (X i) μ s
        ≤ ∏ i, exp (s ^ 2 * (∫ ω, X i ω ^ 2 ∂μ) / (2 * (1 - s * b / 3))) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ =>
            ext_mgf_le (hmeas i) (hbound i) (hint i) (hcent i) hs hsb
      _ = exp (s ^ 2 * (∑ i, ∫ ω, X i ω ^ 2 ∂μ) / (2 * (1 - s * b / 3))) := by
          rw [← exp_sum, Finset.mul_sum, Finset.sum_div]
      _ ≤ exp (s ^ 2 * v / (2 * (1 - s * b / 3))) := by
          gcongr
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  rcases hv0.eq_or_lt with rfl | hvpos
  · rcases hb.eq_or_lt with rfl | hbpos
    · simp
    -- with `v = 0` the optimal `s = 3/b` is not admissible; `s = 3/(2b)` gives the bound
    have h := hchernoff (3 / (2 * b)) (by positivity) (by field_simp; norm_num)
    convert h using 2
    field_simp
    ring
  -- the optimal `s = t/(v + b t/3)`
  have hD : 0 < v + b * t / 3 := by positivity
  have hsb : t / (v + b * t / 3) * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    linarith
  have h := hchernoff (t / (v + b * t / 3)) (by positivity) hsb
  have e : 1 - t / (v + b * t / 3) * b / 3 = v / (v + b * t / 3) := by
    field_simp
    ring
  rw [e] at h
  convert h using 2
  field_simp
  ring

end External.Tropp2012
