module

public import Mathlib

/-! # Estimates of binomial coefficients and factorials

The estimates that the proofs of Theorem 2 and of Lemma 7 use:

- `Nat.choose_le_mul_exp_div_pow`: `C(n, k) ≤ (n e / k)^k`, the "using `C(n, k) ≤ (ne/k)^k`" of
  the proof of Theorem 2 and Eqs. (32), (33) of Lemma 7;
- `Nat.log_choose_ge`: `log C(N, k) ≥ k log N - log k! - log 4` for `k ≤ √N`, the bound that the
  proof of Lemma 7 takes from its reference [28];
- `Nat.log_factorial_le`: `log k! ≤ (k + 1) log(k + 1) - k`, the standard bound behind the
  paper's `log k! ≤ (k + 1) log((k + 1)/e)`, which holds for `k ≥ 6` only
  (`Nat.log_factorial_le_of_six_le`, `Nat.not_log_factorial_le_one`). -/

@[expose] public section

open Real

namespace Nat

/-- `C(n, k) ≤ (n e / k)^k`. -/
theorem choose_le_mul_exp_div_pow (n k : ℕ) : (n.choose k : ℝ) ≤ (n * Real.exp 1 / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k ! ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hkf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hexp : Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
  have h3 : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k ! := by
    rw [← hexp]; rwa [div_le_iff₀ hkf] at h2
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := h1
    _ ≤ (n * Real.exp 1 / k) ^ k := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hkf (by positivity)]
      calc (n : ℝ) ^ k * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * (Real.exp 1 ^ k * k !) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (n : ℝ) ^ k * Real.exp 1 ^ k * k ! := by ring

/-- `N^k (1 - k(k - 1)/(2N)) ≤ N (N - 1) ⋯ (N - k + 1)` for `k ≤ N`: the product
`∏_{i < k} (1 - i/N)` is at least `1 - ∑_{i < k} i/N`. -/
theorem pow_mul_one_sub_le_descFactorial (N : ℕ) : ∀ k : ℕ, k ≤ N →
    (N : ℝ) ^ k * (1 - (k : ℝ) * (k - 1) / (2 * N)) ≤ N.descFactorial k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hkN : k ≤ N := by omega
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkN]
    have ih' := ih hkN
    have hNk : (0 : ℝ) ≤ (N : ℝ) - k := by
      have : (k : ℝ) ≤ N := by exact_mod_cast hkN
      linarith
    have := mul_le_mul_of_nonneg_right ih' hNk
    calc (N : ℝ) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) / (2 * N))
        ≤ (N : ℝ) ^ k * (1 - (k : ℝ) * (k - 1) / (2 * N)) * ((N : ℝ) - k) := by
          push_cast
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          rw [pow_succ]
          have e1 : (N : ℝ) ^ k * N * (1 - (k + 1) * (k + 1 - 1) / (2 * N)) =
              (N : ℝ) ^ k * (N - (k + 1) * k / 2) := by field_simp; ring
          have e2 : (N : ℝ) ^ k * (1 - k * (k - 1) / (2 * N)) * (N - k) =
              (N : ℝ) ^ k * ((N - k * (k - 1) / 2) * (N - k) / N) := by field_simp
          rw [e1, e2]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hN]
          have hkk : (0 : ℝ) ≤ (k : ℝ) * (k - 1) := by
            rcases Nat.eq_zero_or_pos k with h0 | h0
            · simp [h0]
            · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
              nlinarith
          nlinarith [mul_nonneg hk0 hkk]
      _ ≤ (N.descFactorial k : ℝ) * ((N : ℝ) - k) := this
      _ = ((N : ℝ) - k) * (N.descFactorial k : ℝ) := by ring

/-- `e ≤ ((k + 2)/(k + 1))^{k + 2}`, from `log x ≥ 1 - 1/x`. -/
theorem exp_one_le_add_two_div_add_one_pow (k : ℕ) :
    Real.exp 1 ≤ (((k : ℝ) + 2) / (k + 1)) ^ (k + 2) := by
  have hx : (0 : ℝ) < ((k : ℝ) + 2) / (k + 1) := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  have h2 : (1 : ℝ) ≤ (k + 2 : ℕ) * Real.log (((k : ℝ) + 2) / (k + 1)) := by
    have e : 1 - (((k : ℝ) + 2) / (k + 1))⁻¹ = 1 / (k + 2) := by field_simp; ring
    rw [e] at h1
    push_cast
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  calc Real.exp 1 ≤ Real.exp ((k + 2 : ℕ) * Real.log (((k : ℝ) + 2) / (k + 1))) :=
        Real.exp_le_exp.2 h2
    _ = (((k : ℝ) + 2) / (k + 1)) ^ (k + 2) := by
        rw [Real.exp_natCast_mul, Real.exp_log hx]

/-- `k! e^k ≤ (k + 1)^{k + 1}`. -/
theorem factorial_mul_exp_le_add_one_pow (k : ℕ) :
    (k ! : ℝ) * Real.exp k ≤ ((k : ℝ) + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow := exp_one_le_add_two_div_add_one_pow k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    calc ((k : ℝ) + 1) * k ! * Real.exp (k + 1)
        = ((k : ℝ) + 1) * ((k ! : ℝ) * Real.exp k) * Real.exp 1 := by
          rw [Real.exp_add]; ring
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k + 1) * Real.exp 1 := by gcongr
      _ = ((k : ℝ) + 1) ^ (k + 2) * Real.exp 1 := by ring
      _ ≤ ((k : ℝ) + 1) ^ (k + 2) * (((k : ℝ) + 2) / (k + 1)) ^ (k + 2) := by gcongr
      _ = ((k : ℝ) + 1 + 1) ^ (k + 1 + 1) := by
          rw [← mul_pow]; congr 1; field_simp; ring

/-- `k! e^{k + 1} ≤ (k + 1)^{k + 1}` for `k ≥ 6`. -/
theorem factorial_mul_exp_add_one_le_of_six_le : ∀ k : ℕ, 6 ≤ k →
    (k ! : ℝ) * Real.exp (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have he := Real.exp_one_lt_d9
    have : Real.exp (6 + 1) = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, this]
    have h7 : Real.exp 1 ^ 7 < 2.7182818286 ^ 7 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num [Nat.factorial] at h7 ⊢
    linarith
  | succ k hk ih =>
    have hpow := exp_one_le_add_two_div_add_one_pow k
    rw [Nat.factorial_succ]
    push_cast
    calc ((k : ℝ) + 1) * k ! * Real.exp (k + 1 + 1)
        = ((k : ℝ) + 1) * ((k ! : ℝ) * Real.exp (k + 1)) * Real.exp 1 := by
          rw [Real.exp_add]; ring
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k + 1) * Real.exp 1 := by gcongr
      _ = ((k : ℝ) + 1) ^ (k + 2) * Real.exp 1 := by ring
      _ ≤ ((k : ℝ) + 1) ^ (k + 2) * (((k : ℝ) + 2) / (k + 1)) ^ (k + 2) := by gcongr
      _ = ((k : ℝ) + 1 + 1) ^ (k + 1 + 1) := by
          rw [← mul_pow]; congr 1; field_simp; ring

/-- `log C(N, k) ≥ k log N - log k! - log 4` for `k² ≤ N`: the binomial estimate that the proof of
Lemma 7 takes from its reference [28]. -/
theorem log_choose_ge {N k : ℕ} (hk : k ^ 2 ≤ N) :
    (k : ℝ) * Real.log N - Real.log (k ! : ℝ) - Real.log 4 ≤ Real.log (N.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp; positivity
  have hkN : k ≤ N := le_trans (Nat.le_self_pow two_ne_zero k) hk
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hD := pow_mul_one_sub_le_descFactorial N k hkN
  have hhalf : (1 : ℝ) / 2 ≤ 1 - (k : ℝ) * (k - 1) / (2 * N) := by
    have : (k : ℝ) * (k - 1) ≤ N := by
      have : ((k ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      push_cast at this; nlinarith
    have h2 : (k : ℝ) * (k - 1) / (2 * N) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hC : (N.choose k : ℝ) * k ! = N.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hlow : (N : ℝ) ^ k / 4 ≤ (N.choose k : ℝ) * k ! := by
    rw [hC]
    calc (N : ℝ) ^ k / 4 ≤ (N : ℝ) ^ k * (1 / 2) := by
          have : (0 : ℝ) ≤ (N : ℝ) ^ k := by positivity
          linarith
      _ ≤ (N : ℝ) ^ k * (1 - (k : ℝ) * (k - 1) / (2 * N)) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ ≤ _ := hD
  have hCpos : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
  have := Real.log_le_log (by positivity) hlow
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
    Real.log_mul hCpos.ne' hkf.ne'] at this
  linarith

/-- `log k! ≤ (k + 1) log(k + 1) - k`. -/
theorem log_factorial_le (k : ℕ) : Real.log (k ! : ℝ) ≤ (k + 1) * Real.log (k + 1) - k := by
  have hkf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := Real.log_le_log (by positivity) (factorial_mul_exp_le_add_one_pow k)
  rw [Real.log_mul hkf.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h
  push_cast at h
  linarith

/-- The inequality `log k! ≤ (k + 1) log((k + 1)/e)` of the proof of Lemma 7, for `k ≥ 6`. -/
theorem log_factorial_le_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    Real.log (k ! : ℝ) ≤ (k + 1) * Real.log ((k + 1) / Real.exp 1) := by
  have hkf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h := Real.log_le_log (by positivity) (factorial_mul_exp_add_one_le_of_six_le k hk)
  rw [Real.log_mul hkf.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h
  rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  push_cast at h
  linarith

/-- The inequality `log k! ≤ (k + 1) log((k + 1)/e)` of the proof of Lemma 7 fails at `k = 1`:
`log 1! = 0 > 2 log(2/e)`. -/
theorem not_log_factorial_le_one :
    ¬ Real.log ((1 : ℕ) ! : ℝ) ≤ (1 + 1) * Real.log ((1 + 1) / Real.exp 1) := by
  have he := Real.exp_one_gt_d9
  have h : Real.log ((1 + 1) / Real.exp 1) < 0 :=
    Real.log_neg (by positivity) (by rw [div_lt_one (Real.exp_pos 1)]; linarith)
  simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
  linarith

end Nat
