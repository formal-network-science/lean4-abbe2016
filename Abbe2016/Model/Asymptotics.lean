module

public import Abbe2016.Model.Basic

/-! # Asymptotics of the regime of the paper

The limits and the eventual bounds of `log n`, `log n / n` and of the edge probabilities
`c log n / n` (`edgeProb`), along the integers and along the even integers `n = 2m`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `m ↦ 2 m` tends to infinity. -/
theorem tendsto_two_mul_atTop : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m two_pos) tendsto_id

/-- `log n → ∞`. -/
theorem tendsto_log_natCast_atTop : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `log n / n → 0`. -/
theorem tendsto_log_div_natCast : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simp only [pow_one, one_mul, add_zero] at h
  exact h

/-- `log(2m) → ∞`. -/
theorem tendsto_log_two_mul_atTop : Tendsto (fun m : ℕ => log (2 * m : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

/-- `log(2m)/m → 0`. -/
theorem tendsto_log_two_mul_div : Tendsto (fun m : ℕ => log (2 * m : ℝ) / m) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 1 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, pow_one, add_zero]
  congr 1
  ring

/-- `min 1 (c/(2m)) → 0`. -/
theorem tendsto_min_one_div_two_mul (c : ℝ) :
    Tendsto (fun m : ℕ => min 1 (c / (2 * m))) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => c / (2 * m)) atTop (𝓝 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (c / 2)
    refine this.congr fun m => ?_
    ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h

/-- For `n = 2m` large, `edgeProb c n = c log(2m) / (2m)`. -/
theorem edgeProb_two_mul_eventually_eq (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, edgeProb c (2 * m) = c * log (2 * m) / (2 * m) := by
  filter_upwards [tendsto_two_mul_atTop.eventually (edgeProb_eventually_eq c)] with m hm
  rw [hm]
  push_cast
  ring

/-- `edgeProb c (2m) → 0`. -/
theorem tendsto_edgeProb_two_mul (c : ℝ) :
    Tendsto (fun m : ℕ => edgeProb c (2 * m)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => c * (Real.log n / n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa using h.const_mul c
  refine (h0.comp tendsto_two_mul_atTop).congr' ?_
  filter_upwards [tendsto_two_mul_atTop.eventually (edgeProb_eventually_eq c)] with m hm
  simp only [Function.comp_apply]
  rw [hm, mul_div_assoc]

/-- For `0 < β < α` and `n` large, `0 < q < p < 1`. -/
theorem edgeProb_eventually_lt {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∀ᶠ n : ℕ in atTop, 0 < edgeProb β n ∧ edgeProb β n < edgeProb α n ∧ edgeProb α n < 1 := by
  have h0 : Tendsto (fun n : ℕ => α * (log n / n)) atTop (𝓝 0) := by
    simpa using tendsto_log_div_natCast.const_mul α
  filter_upwards [edgeProb_eventually_eq α, edgeProb_eventually_eq β, eventually_ge_atTop 2,
    h0.eventually (gt_mem_nhds zero_lt_one)] with n hα' hβ' hn hs
  rw [hα', hβ']
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log n := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨by positivity, div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hβα hlog) hn0, ?_⟩
  rwa [mul_div_assoc]

end Abbe2016
