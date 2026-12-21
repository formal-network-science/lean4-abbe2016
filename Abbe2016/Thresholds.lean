module

public import Abbe2016.Tail.Defs

/-! # The thresholds of Sections III, V, VI and VIII

The arithmetic claims about the thresholds: the forms of the condition `f(α, β) > 1` of
Theorem 2 and of `f(α, β) < 1` of Theorem 1, Eq. (1), the properties of `f` that Section III asks
of a threshold, the detection threshold of Massoulié and Mossel, Neeman, Sly, the comparisons of the
SDP's condition (Theorem 3) with the optimal one, and the curves of Fig. 4.

Section III says that the SDP's condition `(α - β)² > 8(α + β) + (8/3)(α - β)` "is implied by
`(α - β)² > 31/3 (α + β)`": false (`not_sdp_condition_of_thirtyOne`, `α = 10.5`, `β = 0.01`). The
sharp constant is `32/3` (`sdp_condition_of_thirtyTwo`, `thirtyTwo_sharp`). -/

@[expose] public section

namespace Abbe2016

open Real Filter Topology

/-- `f(α, β) = (√α - √β)² / 2`. -/
theorem thresholdF_eq_sq {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    thresholdF α β = (√α - √β) ^ 2 / 2 := by
  have h1 := Real.sq_sqrt hα
  have h2 := Real.sq_sqrt hβ
  rw [thresholdF, Real.sqrt_mul hα]
  nlinarith [h1, h2]

/-- The "i.e." of Theorem 2 and the rewriting of Section III (`rt:ml-rewrite`):
`f(α, β) > 1` exactly when `α + β > 2` and `(α - β)² > 4(α + β) - 4`. -/
theorem one_lt_thresholdF_iff {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    1 < thresholdF α β ↔ 2 < α + β ∧ 4 * (α + β) - 4 < (α - β) ^ 2 := by
  have hP : 0 ≤ α * β := mul_nonneg hα hβ
  have hs := Real.sqrt_nonneg (α * β)
  have hsq := Real.sq_sqrt hP
  rw [thresholdF]
  constructor
  · intro h
    have h2 : 2 < α + β := by linarith
    refine ⟨h2, ?_⟩
    have : √(α * β) < (α + β) / 2 - 1 := by linarith
    have h3 : α * β < ((α + β) / 2 - 1) ^ 2 := by
      rw [← hsq]; exact pow_lt_pow_left₀ this hs (by norm_num)
    nlinarith
  · rintro ⟨h2, h3⟩
    have hy : 0 < (α + β) / 2 - 1 := by linarith
    have h4 : α * β < ((α + β) / 2 - 1) ^ 2 := by nlinarith
    have : √(α * β) < (α + β) / 2 - 1 := (Real.sqrt_lt' hy).2 h4
    linarith

/-- **Eq. (1)** (`eq:1`): the recovery requirement `(α + β)/2 > 1 + √(αβ)`, equivalent to
`√α - √β > √2` for `α > β`. -/
theorem eq1 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    (1 < thresholdF α β ↔ 1 + √(α * β) < (α + β) / 2) ∧
      (1 < thresholdF α β ↔ √2 < √α - √β) := by
  have hα : 0 ≤ α := by linarith
  refine ⟨by rw [thresholdF]; constructor <;> intro h <;> linarith, ?_⟩
  rw [thresholdF_eq_sq hα hβ]
  have hd : 0 ≤ √α - √β := by
    have := Real.sqrt_le_sqrt hβα.le; linarith
  constructor
  · intro h
    have h2 : 2 < (√α - √β) ^ 2 := by linarith
    calc √2 < √((√α - √β) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h2
      _ = √α - √β := Real.sqrt_sq hd
  · intro h
    have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
    have h2 : (√2) ^ 2 < (√α - √β) ^ 2 := pow_lt_pow_left₀ h h0 (by norm_num)
    rw [Real.sq_sqrt (by norm_num)] at h2
    linarith

/-- The forms of the condition of Theorem 1 (`rt:thm1-equiv`): `f(α, β) < 1` exactly when
`α + β < 2`, or `(α - β)² < 4(α + β) - 4` and `α + β ≥ 2`; and exactly when `|√α - √β| < √2`. -/
theorem thresholdF_lt_one_iff {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (thresholdF α β < 1 ↔ α + β < 2 ∨ ((α - β) ^ 2 < 4 * (α + β) - 4 ∧ 2 ≤ α + β)) ∧
      (thresholdF α β < 1 ↔ |√α - √β| < √2) := by
  have hP : 0 ≤ α * β := mul_nonneg hα hβ
  have hs := Real.sqrt_nonneg (α * β)
  have hsq := Real.sq_sqrt hP
  constructor
  · rw [thresholdF]
    constructor
    · intro h
      by_cases h2 : α + β < 2
      · exact Or.inl h2
      · push Not at h2
        refine Or.inr ⟨?_, h2⟩
        have hy : 0 ≤ (α + β) / 2 - 1 := by linarith
        have : (α + β) / 2 - 1 < √(α * β) := by linarith
        have h3 : ((α + β) / 2 - 1) ^ 2 < α * β := by
          rw [← hsq]; exact pow_lt_pow_left₀ this hy (by norm_num)
        nlinarith
    · rintro (h | ⟨h3, h2⟩)
      · linarith
      · have hy : 0 ≤ (α + β) / 2 - 1 := by linarith
        have h4 : ((α + β) / 2 - 1) ^ 2 < α * β := by nlinarith
        have : (α + β) / 2 - 1 < √(α * β) := by
          calc (α + β) / 2 - 1 = √(((α + β) / 2 - 1) ^ 2) := (Real.sqrt_sq hy).symm
            _ < √(α * β) := Real.sqrt_lt_sqrt (sq_nonneg _) h4
        linarith
  · rw [thresholdF_eq_sq hα hβ]
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    constructor <;> intro h <;> linarith

/-- The properties that Section III asks of the threshold function (`rt:f-properties`):
`f(α, 0) = α/2`, `f(0, β) = β/2`, and `f(α, β) > 1` implies `(α + β)/2 > 1`. -/
theorem thresholdF_properties {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    thresholdF α 0 = α / 2 ∧ thresholdF 0 β = β / 2 ∧ (1 < thresholdF α β → 1 < (α + β) / 2) := by
  refine ⟨by simp [thresholdF], by simp [thresholdF], fun h => ?_⟩
  have := Real.sqrt_nonneg (α * β)
  rw [thresholdF] at h
  linarith

/-- The detection threshold (`rt:detection-equiv`, Section III): `(a + b)/2 > 1 + 2ab/(a + b)` is
equivalent to `(a - b)² > 2(a + b)`, for `a + b > 0`. -/
theorem detection_iff {a b : ℝ} (hab : 0 < a + b) :
    1 + 2 * a * b / (a + b) < (a + b) / 2 ↔ 2 * (a + b) < (a - b) ^ 2 := by
  have key : 2 * a * b / (a + b) * (a + b) = 2 * a * b := div_mul_cancel₀ _ hab.ne'
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hab
    nlinarith
  · intro h
    by_contra h'
    push Not at h'
    have := mul_le_mul_of_nonneg_right h' hab.le
    nlinarith

/-- The rate of the code of Section III (`rt:channel-code`): `n` input bits, `C(n, 2)` output bits,
rate `2/(n - 1)`. -/
theorem channel_rate {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) / n.choose 2 = 2 / (n - 1) := by
  rw [Nat.cast_choose_two]
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) ≠ 0 := by linarith
  field_simp

/-- The SDP's condition implies the optimal one (`rt:sdp-looser`, Section III: "the SDP is hence
provably successful with a slightly looser threshold"). -/
theorem one_lt_thresholdF_of_sdp {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) : 1 < thresholdF α β := by
  rw [one_lt_thresholdF_iff hα hβ]
  have hsq : (α - β) ^ 2 ≤ (α + β) ^ 2 := by nlinarith [mul_nonneg hα hβ]
  have hd : -(α + β) ≤ α - β := by linarith
  have hs : 16 / 3 * (α + β) < (α + β) ^ 2 := by nlinarith
  have hpos : 0 < α + β := by
    by_contra hc; push Not at hc
    have : α + β = 0 := le_antisymm hc (by linarith)
    rw [this] at hs; norm_num at hs
  constructor
  · nlinarith
  · nlinarith

/-- Section III's "the above condition is implied by `(α - β)² > 31/3 (α + β)`" is false:
`α = 10.5`, `β = 0.01` satisfy the second condition and not the first. -/
theorem not_sdp_condition_of_thirtyOne :
    ∃ α β : ℝ, 0 ≤ β ∧ β < α ∧ 31 / 3 * (α + β) < (α - β) ^ 2 ∧
      ¬ 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 :=
  ⟨21 / 2, 1 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The SDP's condition is implied by `(α - β)² > 32/3 (α + β)` (`rt:sdp-31-3`, with the sharp
constant `32/3` in place of the paper's `31/3`). -/
theorem sdp_condition_of_thirtyTwo {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (h : 32 / 3 * (α + β) < (α - β) ^ 2) : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 := by
  linarith

/-- `32/3` is the sharp constant: for every `K < 32/3` some `α > β ≥ 0` satisfy
`(α - β)² > K (α + β)` and not the SDP's condition. -/
theorem thirtyTwo_sharp {K : ℝ} (hK : K < 32 / 3) :
    ∃ α β : ℝ, 0 ≤ β ∧ β < α ∧ K * (α + β) < (α - β) ^ 2 ∧
      ¬ 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 :=
  ⟨32 / 3, 0, le_rfl, by norm_num, by nlinarith, by norm_num⟩

/-- McSherry's condition `(α - β)² > 64(α + β)` implies the SDP's (Section III: Theorem 3
"improves on [30]"). -/
theorem sdp_condition_of_mcSherry {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (h : 64 * (α + β) < (α - β) ^ 2) : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 := by
  linarith

/-- "At high SNR (large `α - β`), the SDP based algorithm succeeds in the regime of the optimal
threshold obtained with ML, up to a factor 2" (`rt:sdp-factor-2`, Section VIII): for `d = α - β`,
the largest `α + β` that the SDP's condition allows, `(d² - (8/3) d)/8`, over the largest that the
optimal condition allows, `(d² + 4)/4`, tends to `1/2` as `d → ∞`. -/
theorem sdp_factor_two :
    Tendsto (fun d : ℝ => ((d ^ 2 - 8 / 3 * d) / 8) / ((d ^ 2 + 4) / 4)) atTop (𝓝 (1 / 2)) := by
  have h : ∀ᶠ d : ℝ in atTop, (1 - 8 / 3 * d⁻¹) / (2 * (1 + 4 * d⁻¹ ^ 2)) =
      ((d ^ 2 - 8 / 3 * d) / 8) / ((d ^ 2 + 4) / 4) := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    field_simp
    ring
  refine Tendsto.congr' h ?_
  have h0 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have : Tendsto (fun d : ℝ => (1 - 8 / 3 * d⁻¹) / (2 * (1 + 4 * d⁻¹ ^ 2))) atTop
      (𝓝 ((1 - 8 / 3 * 0) / (2 * (1 + 4 * 0 ^ 2)))) := by
    refine Tendsto.div (tendsto_const_nhds.sub (h0.const_mul _))
      (tendsto_const_nhds.mul (tendsto_const_nhds.add ((h0.pow 2).const_mul _))) (by norm_num)
  simpa using this

/-- The threshold curve of Fig. 4 (`rt:fig4`): for `α + β > 2`, `f(α, β) = 1` exactly when
`(α - β)² - 4(α + β) + 4 = 0`. The caption prints `(α - β)² - 4(α + β) - 4 = 0`. -/
theorem thresholdF_eq_one_iff {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 2 < α + β) :
    thresholdF α β = 1 ↔ (α - β) ^ 2 - 4 * (α + β) + 4 = 0 := by
  have hP : 0 ≤ α * β := mul_nonneg hα hβ
  have hsq := Real.sq_sqrt hP
  have hy : 0 < (α + β) / 2 - 1 := by linarith
  rw [thresholdF]
  constructor
  · intro h1
    have hs : √(α * β) = (α + β) / 2 - 1 := by linarith
    rw [hs] at hsq
    nlinarith
  · intro h1
    have h4 : α * β = ((α + β) / 2 - 1) ^ 2 := by nlinarith
    rw [h4, Real.sqrt_sq hy.le]
    ring

end Abbe2016
