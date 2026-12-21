module

public import Abbe2016.Basic.Binomial
public import Abbe2016.Tail.Defs

/-! # Lemma 7: the dominant term `T*`

Lemma 7 bounds `-log T*(m, p, q, ε)` by `(m/n) log n · g(α, β, ε)` up to `o((m/n) log n)`, from
below for every `m` (Eq. (29)) and from above for `c n ≤ m < c' n^{3/2}` (Eq. (30)), with
`p = α log n / n` and `q = β log n / n`. The paper takes `ε = O(1)`, and its proofs use `ε = 0`
(Lemma 8), `ε = 1/log log n` (Lemma 4) and `ε = -2γδ` (Lemma 9), each with `m` depending on `n`:
the statements here hold uniformly in `m` and in the offset `d = ε (m/n) log n` with `|ε| ≤ E`,
the reading those proofs need. A term `o((m/n) log n)` is `η (m/n) log n` for every `η > 0` and
`n` large. The bounds on `-log T*` are stated as bounds on `T*`, which say the same for `T* > 0`
and are not vacuous at `T* = 0`.

The binomial estimates of the proof are in `Abbe2016.Basic.Binomial`: `C(N, k) ≤ (N e / k)^k`
(Eqs. (32), (33)), `log C(N, k) ≥ k log N - log k! - log 4` for `k ≤ √N` (the bound the paper takes
from its reference [28]), and `log k! ≤ (k + 1) log((k + 1)/e)` for `k ≥ 6` (it fails for
`k ≤ 5`), which the proof of Eq. (30) uses at indices that tend to infinity with `n`.

The proof of Eq. (29) bounds every term `V(k, l)` by `exp(-L h(k/L, (l - k)/L) + k p + l q)`, with
`L = (m/n) log n`, and minimises `h` over `τ`. The term `k p + l q`, which Eq. (31) counts in the
`o((m/n) log n)`, is small against `L` only for bounded `τ = k/L`, while the maximum defining `T*`
runs over all `k ≤ m`; it is absorbed uniformly in `τ` by `l7_gFun_sub_le`. Eqs. (29) and (30)
print `g(m, n, ε)` for `g(α, β, ε)`, and Eq. (39) has the factor `τ` for `τ + ε`. The proof of Eq.
(30) takes the binomial index `k = ⌊τ* L⌋` and `l = k + d`, at which the errors of Eqs. (35)-(39)
are `O(log L)`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `b log(b/e) + (a - b) log b ≤ a log(a/e)` for `a ≥ 0` and `b > 0`, with `0 log 0 = 0`: the
convexity of `x log(x/e)` up to the boundary. -/
private theorem l7_mul_log_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b * log (b / exp 1) + (a - b) * log b ≤ a * log (a / exp 1) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [log_div hb.ne' (exp_pos 1).ne', log_exp]
    simp only [zero_mul]
    nlinarith
  · exact mul_log_div_exp_add_le ha hb

/-- `τ*` minimises `h(α, β, ·, ε)` over the `τ ≥ 0` with `τ + ε ≥ 0` (Eq. (42)), with
`0 log 0 = 0` at the boundary. -/
private theorem l7_hFun_tauStar_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ε τ : ℝ) (hτ : 0 ≤ τ)
    (hτε : 0 ≤ τ + ε) : hFun α β (tauStar α β ε) ε ≤ hFun α β τ ε := by
  obtain ⟨h1, h2⟩ := tauStar_pos hα hβ ε
  have hm := tauStar_mul hα hβ ε
  have hlog : log (α * β) = log (tauStar α β ε) + log (tauStar α β ε + ε) := by
    rw [← hm, log_mul h1.ne' h2.ne']
  have k1 := l7_mul_log_le hτε h2
  have k2 := l7_mul_log_le hτ h1
  unfold hFun
  rw [hlog]
  nlinarith [k1, k2]

/-- `h(α, β, τ, ε) - ρ τ ≥ g(α, β, ε) - ρ τ*(α e^ρ, β, ε)` for `τ ≥ 0`, `τ + ε ≥ 0`: the term
`-ρ τ` turns `h` into the `h` of `α e^ρ`, whose minimum is at `τ*(α e^ρ, β, ε)`. -/
private theorem l7_gFun_sub_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ρ ε τ : ℝ) (hτ : 0 ≤ τ)
    (hτε : 0 ≤ τ + ε) :
    gFun α β ε - ρ * tauStar (α * exp ρ) β ε ≤ hFun α β τ ε - ρ * τ := by
  have hα' : 0 < α * exp ρ := mul_pos hα (exp_pos ρ)
  have hlog : log (α * exp ρ * β) = log (α * β) + ρ := by
    rw [mul_right_comm, log_mul (mul_pos hα hβ).ne' (exp_pos ρ).ne', log_exp]
  have key : ∀ t, hFun α β t ε - ρ * t = hFun (α * exp ρ) β t ε + α - α * exp ρ := by
    intro t
    simp only [hFun, hlog]
    ring
  obtain ⟨h1, h2⟩ := tauStar_pos hα' hβ ε
  have e1 := l7_hFun_tauStar_le hα' hβ ε τ hτ hτε
  have e2 := hFun_tauStar_le hα hβ ε (tauStar (α * exp ρ) β ε) h1 h2
  rw [← gFun_eq_hFun_tauStar hα hβ] at e2
  have k1 := key τ
  have k2 := key (tauStar (α * exp ρ) β ε)
  linarith

/-- `τ*(a, b, ε)` and `τ*(a, b, ε) + ε` are at most `|ε| + 1 + ab`. -/
private theorem l7_tauStar_le {a b : ℝ} (hab : 0 ≤ a * b) (ε : ℝ) :
    tauStar a b ε ≤ |ε| + 1 + a * b ∧ tauStar a b ε + ε ≤ |ε| + 1 + a * b := by
  have hs : √((ε / 2) ^ 2 + a * b) ≤ |ε| / 2 + 1 + a * b := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (ε / 2) ^ 2 = (|ε| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
    nlinarith [abs_nonneg ε]
  have h1 := neg_abs_le ε
  have h2 := le_abs_self ε
  unfold tauStar
  constructor <;> linarith

/-- The identity behind Eq. (34): the exponents of the two binomial factors add up to `h`,
with `σ = τ + ε`. -/
private theorem l7_hFun_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ σ : ℝ) :
    hFun α β τ (σ - τ) = (τ * log (τ / exp 1) - τ * log α + α) +
      (σ * log (σ / exp 1) - σ * log β + β) := by
  unfold hFun
  rw [log_mul hα.ne' hβ.ne', show τ + (σ - τ) = σ by ring]
  ring

/-- `L (τ log(τ/e)) = k (log k - log L - 1)` for `τ = k / L`, also at `k = 0`. -/
private theorem l7_mul_div_log (k L : ℝ) (hL : 0 < L) :
    L * (k / L * log (k / L / exp 1)) = k * (log k - log L - 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [log_div (div_ne_zero hk hL.ne') (exp_pos 1).ne', log_div hk hL.ne', log_exp]
    field_simp

/-- Eqs. (32), (33) for one binomial factor: with `m p = α L` and `τ = k / L`,
`C(m, k) p^k (1 - p)^(m - k) ≤ exp(-L (τ log(τ/e) - τ log α + α) + k p)`, from
`C(m, k) ≤ (m e / k)^k` and `1 - p ≤ e^{-p}`. -/
private theorem l7_binPMF_le {m k : ℕ} {p α L : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα : 0 < α)
    (hL : 0 < L) (hmp : m * p = α * L) :
    binPMF m p k ≤ exp (-(L * (k / L * log (k / L / exp 1) - k / L * log α + α)) + k * p) := by
  rcases lt_or_ge m k with hkm | hkm
  · rw [binPMF, Nat.choose_eq_zero_of_lt hkm]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have h1 : (1 - p) ^ (m - k) ≤ exp (-p) ^ (m - k) :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _
  rw [← Real.exp_natCast_mul, Nat.cast_sub hkm] at h1
  have hC := Nat.choose_le_mul_exp_div_pow m k
  have hexp : L * (k / L * log (k / L / exp 1) - k / L * log α + α) =
      k * (log k - log L - 1) - k * log α + L * α := by
    rw [mul_add, mul_sub, l7_mul_div_log k L hL, ← mul_assoc, mul_div_cancel₀ _ hL.ne']
  rw [hexp]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [binPMF, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, zero_mul,
      sub_zero, zero_add, add_zero, CharP.cast_eq_zero] at h1 ⊢
    calc (1 - p) ^ m ≤ exp (-p * m) := by simpa [mul_comm] using h1
      _ = exp (-(L * α)) := by rw [mul_comm L α, ← hmp]; ring_nf
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < α * L * exp 1 / k := by positivity
  have hpow : (m * exp 1 / k : ℝ) ^ k * p ^ k = exp (k * log (α * L * exp 1 / k)) := by
    rw [← mul_pow, Real.exp_natCast_mul, exp_log hx, ← hmp]
    congr 1
    field_simp
  have hlogx : log (α * L * exp 1 / k) = log α + log L + 1 - log k := by
    rw [log_div (by positivity) hk'.ne', log_mul (by positivity) (exp_pos 1).ne',
      log_mul hα.ne' hL.ne', log_exp]
  have hb : binPMF m p k ≤ (m * exp 1 / k : ℝ) ^ k * p ^ k * exp ((m - k) * -p) := by
    rw [binPMF]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) h1 (by positivity)
      (by positivity)
  calc binPMF m p k ≤ (m * exp 1 / k : ℝ) ^ k * p ^ k * exp ((m - k) * -p) := hb
    _ = exp (k * log (α * L * exp 1 / k) + (m - k) * -p) := by rw [hpow, exp_add]
    _ = _ := by
      rw [hlogx]
      congr 1
      linear_combination (-1 : ℝ) * hmp

/-- `binPMF m p k ≥ 0` for `0 ≤ p ≤ 1`. -/
private theorem l7_binPMF_nonneg {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binPMF m p k := by
  have : 0 ≤ 1 - p := by linarith
  unfold binPMF
  positivity

/-- Eqs. (34) and (42) for one pair of indices `(k, l)`: with `m p = α L`, `m q = β L`,
`τ = k / L` and `ε = (l - k) / L`, Eqs. (32), (33) and `-log(1 - p) ≥ p` give
`-log V(k, l) ≥ L h(τ, ε) - (k p + l q)`, where `k p + l q = L ((p + q) τ + q ε)`. By
`l7_gFun_sub_le`, `h(τ, ε) - (p + q) τ ≥ g(ε) - (p + q) τ*(α e^{p + q}, β, ε)` for every `τ ≥ 0`,
and `τ*` is bounded for bounded `ε`: `V(k, l) ≤ exp(-L (g(ε) - η))` once
`(p + q)(2|E| + 1 + αeβ) ≤ η` and `|ε| ≤ E`. -/
private theorem l7_termV_le {α β p q L E η : ℝ} (hα : 0 < α) (hβ : 0 < β) {m k l : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hL : 0 < L)
    (hmp : m * p = α * L) (hmq : m * q = β * L) (hρ1 : p + q ≤ 1)
    (hρη : (p + q) * (2 * |E| + 1 + α * exp 1 * β) ≤ η) (hε : |((l : ℝ) - k) / L| ≤ E) :
    termV m p q k l ≤ exp (-(L * (gFun α β (((l : ℝ) - k) / L) - η))) := by
  set ε := ((l : ℝ) - k) / L with hεdef
  set τ := (k : ℝ) / L with hτdef
  have hτ : 0 ≤ τ := by positivity
  have hστ : (l : ℝ) / L = τ + ε := by rw [hτdef, hεdef]; field_simp; ring
  have hτε : 0 ≤ τ + ε := by rw [← hστ]; positivity
  have h1 := l7_binPMF_le (k := k) hp0 hp1 hα hL hmp
  have h2 := l7_binPMF_le (k := l) hq0 hq1 hβ hL hmq
  rw [hστ] at h2
  have hh := l7_hFun_eq hα hβ τ (τ + ε)
  rw [add_sub_cancel_left] at hh
  have hV : termV m p q k l ≤ exp (-(L * hFun α β τ ε) + k * p + l * q) := by
    unfold termV
    calc binPMF m p k * binPMF m q l
        ≤ exp (-(L * (τ * log (τ / exp 1) - τ * log α + α)) + k * p) *
          exp (-(L * ((τ + ε) * log ((τ + ε) / exp 1) - (τ + ε) * log β + β)) + l * q) :=
          mul_le_mul h1 h2 (l7_binPMF_nonneg hq0 hq1) (exp_pos _).le
      _ = exp (-(L * hFun α β τ ε) + k * p + l * q) := by
          rw [← exp_add, hh]
          ring_nf
  have hk : (k : ℝ) = L * τ := by rw [hτdef]; field_simp
  have hl : (l : ℝ) = L * (τ + ε) := by rw [← hστ]; field_simp
  have hg := l7_gFun_sub_le hα hβ (p + q) ε τ hτ hτε
  have hρ0 : 0 ≤ p + q := by linarith
  have hts := (l7_tauStar_le (mul_pos (mul_pos hα (exp_pos (p + q))) hβ).le ε).1
  have hE : |ε| ≤ |E| := hε.trans (le_abs_self E)
  have hexp : α * exp (p + q) * β ≤ α * exp 1 * β := by
    have := exp_le_exp.2 hρ1
    have hαβ : 0 < α * β := mul_pos hα hβ
    nlinarith
  have hεq : ε * q ≤ |E| * (p + q) :=
    calc ε * q ≤ |ε| * q := mul_le_mul_of_nonneg_right (le_abs_self ε) hq0
      _ ≤ |E| * (p + q) := mul_le_mul hE (by linarith) hq0 (abs_nonneg _)
  have key : gFun α β ε - η ≤ hFun α β τ ε - (p + q) * τ - ε * q := by
    have : (p + q) * tauStar (α * exp (p + q)) β ε ≤ (p + q) * (|E| + 1 + α * exp 1 * β) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ0
    linarith
  refine hV.trans (exp_le_exp.2 ?_)
  rw [hk, hl]
  linarith [mul_le_mul_of_nonneg_left key hL.le]

/-- Eqs. (35)-(39) for one binomial factor: with `m p = α L`, `τ = k / L`, `6 ≤ k`, `k² ≤ m` and
`p ≤ 1/2`, `log(C(m, k) p^k (1 - p)^(m - k)) ≥ -L (τ log(τ/e) - τ log α + α) - O(log(k + 1))
- 2 α L p`, from `log C(m, k) ≥ k log m - log k! - log 4` and `log k! ≤ (k + 1) log((k + 1)/e)`,
merged as in Eq. (35), and `log(1 - p) ≥ -p - 2p²`. The bound on `log k!` holds for `k ≥ 6`
(`Nat.log_factorial_le_of_six_le`); the indices of the proof of Eq. (30) are that large for `n`
large. -/
private theorem l7_binPMF_ge {m k : ℕ} {p α L : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hα : 0 < α) (hL : 0 < L) (hmp : m * p = α * L) (hk6 : 6 ≤ k) (hk : k ^ 2 ≤ m) :
    exp (-(L * (k / L * log (k / L / exp 1) - k / L * log α + α)) - (1 + log (k + 1) + log 4)
      - 2 * α * L * p) ≤ binPMF m p k := by
  have hkm : k ≤ m := (Nat.le_self_pow two_ne_zero k).trans hk
  have hm : (0 : ℝ) < m := by
    have h : (0 : ℝ) < m * p := by rw [hmp]; positivity
    exact pos_of_mul_pos_left h hp0.le
  have hq : 0 < 1 - p := by linarith
  have hC : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hpos : 0 < binPMF m p k := by unfold binPMF; positivity
  rw [← le_log_iff_exp_le hpos, binPMF, log_mul (by positivity) (by positivity),
    log_mul hC.ne' (by positivity), log_pow, log_pow, Nat.cast_sub hkm]
  have hexp : L * (k / L * log (k / L / exp 1) - k / L * log α + α) =
      k * (log k - log L - 1) - k * log α + L * α := by
    rw [mul_add, mul_sub, l7_mul_div_log k L hL, ← mul_assoc, mul_div_cancel₀ _ hL.ne']
  rw [hexp]
  have hlc := Nat.log_choose_ge hk
  have hlf := Nat.log_factorial_le_of_six_le hk6
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp] at hlf
  have hlogp : log p = log α + log L - log m := by
    have : p = α * L / m := by rw [eq_div_iff hm.ne', ← hmp]; ring
    rw [this, log_div (by positivity) hm.ne', log_mul hα.ne' hL.ne']
  rw [hlogp]
  have hlog1p : -p - 2 * p ^ 2 ≤ log (1 - p) := by
    have h := Real.one_sub_inv_le_log_of_pos hq
    have : -p - 2 * p ^ 2 ≤ 1 - (1 - p)⁻¹ := by
      rw [show 1 - (1 - p)⁻¹ = -p / (1 - p) by field_simp; ring, le_div_iff₀ hq]
      nlinarith
    linarith
  have hlog1p' : log (1 - p) ≤ 0 := Real.log_nonpos hq.le (by linarith)
  have hkk : (k : ℝ) * log (k + 1) ≤ k * log k + 1 := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / k by positivity)
    rw [log_div (by positivity) hk'.ne', show ((k : ℝ) + 1) / k - 1 = 1 / k by field_simp; ring]
      at h
    have h' := mul_le_mul_of_nonneg_left h hk'.le
    rw [mul_one_div_cancel hk'.ne'] at h'
    nlinarith
  have h1 : -(α * L) - 2 * α * L * p ≤ ((m : ℝ) - k) * log (1 - p) := by
    have e : (m : ℝ) * (-p - 2 * p ^ 2) = -(α * L) - 2 * α * L * p := by
      have : (m : ℝ) * (-p - 2 * p ^ 2) = -(m * p) - 2 * (m * p) * p := by ring
      rw [this, hmp]
      ring
    have a1 := mul_le_mul_of_nonneg_left hlog1p hm.le
    have a2 : (k : ℝ) * log (1 - p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hlog1p'
    nlinarith
  linarith

/-- Eq. (40) for one pair of indices: with `τ = k / L` and `ε = (l - k) / L`,
`log V(k, l) ≥ -L h(τ, ε) - O(log(k + 1) + log(l + 1)) - 2 L (α p + β q)`. -/
private theorem l7_termV_ge {α β p q L : ℝ} (hα : 0 < α) (hβ : 0 < β) {m k l : ℕ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hL : 0 < L)
    (hmp : m * p = α * L) (hmq : m * q = β * L) (hk6 : 6 ≤ k) (hl6 : 6 ≤ l) (hk : k ^ 2 ≤ m)
    (hl : l ^ 2 ≤ m) :
    exp (-(L * hFun α β (k / L) (((l : ℝ) - k) / L)) -
      (2 + 2 * log 4 + log (k + 1) + log (l + 1)) - 2 * L * (α * p + β * q)) ≤
        termV m p q k l := by
  have h1 := l7_binPMF_ge hp0 hp1 hα hL hmp hk6 hk
  have h2 := l7_binPMF_ge hq0 hq1 hβ hL hmq hl6 hl
  have hh := l7_hFun_eq hα hβ (k / L) (l / L)
  rw [show (l : ℝ) / L - k / L = (l - k) / L by ring] at hh
  have hpos : 0 ≤ binPMF m p k := l7_binPMF_nonneg hp0.le (by linarith)
  unfold termV
  refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 (exp_pos _).le hpos)
  rw [← exp_add, hh]
  ring_nf

/-- The replacement of `τ` by `τ*` (Eq. (42)) at an integer index: rounding `τ* L` down costs
`O(1)` in `L h`. For `τ* - 1/L ≤ τ ≤ τ*` with `τ` and `τ + ε` at least `a/2`,
`L h(τ, ε) ≤ L g(ε) + 4/a + |log(αβ)|`, from the convexity of `x log(x/e)` and
`-log x ≤ 1/x`. -/
private theorem l7_hFun_le {α β L a ε τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L)
    (ha : 0 < a) (h1 : tauStar α β ε - 1 / L ≤ τ) (h2 : τ ≤ tauStar α β ε) (h3 : a / 2 ≤ τ)
    (h4 : a / 2 ≤ τ + ε) :
    L * hFun α β τ ε ≤ L * gFun α β ε + (4 / a + |log (α * β)|) := by
  obtain ⟨t1, t2⟩ := tauStar_pos hα hβ ε
  rw [gFun_eq_hFun_tauStar hα hβ]
  set t := tauStar α β ε
  have hτ : 0 < τ := by linarith
  have hτε : 0 < τ + ε := by linarith
  have c1 := mul_log_div_exp_add_le t1 hτ
  have c2 := mul_log_div_exp_add_le t2 hτε
  have l1 : -log τ ≤ 1 / τ := by
    have := Real.one_sub_inv_le_log_of_pos hτ
    rw [one_div]
    linarith [inv_pos.2 hτ]
  have l2 : -log (τ + ε) ≤ 1 / (τ + ε) := by
    have := Real.one_sub_inv_le_log_of_pos hτε
    rw [one_div]
    linarith [inv_pos.2 hτε]
  have hd0 : 0 ≤ t - τ := by linarith
  have hdL : L * (t - τ) ≤ 1 := by
    have : t - τ ≤ 1 / L := by linarith
    rw [le_div_iff₀ hL] at this
    linarith
  have m1 := mul_le_mul_of_nonneg_left l1 hd0
  have m2 := mul_le_mul_of_nonneg_left l2 hd0
  have m3 := mul_le_mul_of_nonneg_left (le_abs_self (log (α * β))) hd0
  have hS : hFun α β τ ε - hFun α β t ε ≤
      (t - τ) * (1 / τ) + (t - τ) * (1 / (τ + ε)) + (t - τ) * |log (α * β)| := by
    unfold hFun
    have e : t + ε - (τ + ε) = t - τ := by ring
    rw [e] at c2
    nlinarith
  have i1 : 1 / τ ≤ 2 / a := by
    rw [div_le_div_iff₀ hτ ha]; linarith
  have i2 : 1 / (τ + ε) ≤ 2 / a := by
    rw [div_le_div_iff₀ hτε ha]; linarith
  have j1 : L * (t - τ) * (1 / τ) ≤ 2 / a :=
    (mul_le_mul hdL i1 (by positivity) zero_le_one).trans (by rw [one_mul])
  have j2 : L * (t - τ) * (1 / (τ + ε)) ≤ 2 / a :=
    (mul_le_mul hdL i2 (by positivity) zero_le_one).trans (by rw [one_mul])
  have j3 : L * (t - τ) * |log (α * β)| ≤ |log (α * β)| :=
    (mul_le_mul_of_nonneg_right hdL (abs_nonneg _)).trans (by rw [one_mul])
  have h5 := mul_le_mul_of_nonneg_left hS hL.le
  have e1 : L * (hFun α β τ ε - hFun α β t ε) = L * hFun α β τ ε - L * hFun α β t ε := by ring
  have e2 : L * ((t - τ) * (1 / τ) + (t - τ) * (1 / (τ + ε)) + (t - τ) * |log (α * β)|) =
      L * (t - τ) * (1 / τ) + L * (t - τ) * (1 / (τ + ε)) + L * (t - τ) * |log (α * β)| := by
    ring
  rw [e1, e2] at h5
  have h6 : 4 / a = 2 / a + 2 / a := by ring
  linarith [h5, j1, j2, j3, h6]

/-- **Lemma 7**, Eq. (29) (`lemma:result1`, in Lemma 7, `lemma1`): for every `m`,
`-log T*(m, p, q, ε) ≥ (m/n) log n · g(α, β, ε) - o((m/n) log n)`, uniformly in `m` and in the
bounded `ε`.

Departure from the paper: Eq. (31) puts the term `k p + l q` in the `o((m/n) log n)`, which holds
for bounded `τ = k/((m/n) log n)` only, while the maximum in `T*` runs over all `k ≤ m`. Here the
term is kept, and absorbed for every `τ` by the growth of `h(α, β, τ, ε)` in `τ` (`l7_gFun_sub_le`).
-/
theorem lemma7_lower {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ d : ℤ, |(d : ℝ)| ≤ E * (m / n * log n) →
      dominantT m (edgeProb α n) (edgeProb β n) d ≤
        exp (-(m / n * log n * (gFun α β (d / (m / n * log n)) - η))) := by
  set K : ℝ := 2 * |E| + 1 + α * exp 1 * β with hK
  have hKpos : 0 < K := by positivity
  have hlim : Tendsto (fun n : ℕ => (α + β) * log n / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [mul_div_assoc] using h.const_mul (α + β)
  filter_upwards [edgeProb_eventually_eq α, edgeProb_eventually_eq β, eventually_ge_atTop 2,
    hlim.eventually (gt_mem_nhds (lt_min one_pos (div_pos hη hKpos)))] with n hpn hqn hn hρn
  intro m d hd
  have hp01 := edgeProb_mem_Icc hα.le n
  have hq01 := edgeProb_mem_Icc hβ.le n
  set p := edgeProb α n
  set q := edgeProb β n
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < log n := Real.log_pos hn1
  have hρ : p + q = (α + β) * log n / n := by rw [hpn, hqn]; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_div, zero_mul, neg_zero, exp_zero]
    have h0 : ∀ (r : ℝ) (j : ℕ), binPMF 0 r j ≤ 1 ∧ 0 ≤ binPMF 0 r j := by
      intro r j
      cases j <;> simp [binPMF]
    refine Finset.sup'_le _ _ fun k _ => ?_
    split_ifs
    · exact (mul_le_of_le_one_left (h0 q _).2 (h0 p k).1).trans (h0 q _).1
    · exact zero_le_one
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set L := (m : ℝ) / n * log n with hLdef
  have hL : 0 < L := by positivity
  have hmp : (m : ℝ) * p = α * L := by rw [hpn, hLdef]; field_simp
  have hmq : (m : ℝ) * q = β * L := by rw [hqn, hLdef]; field_simp
  have hρ1 : p + q ≤ 1 := by rw [hρ]; exact (lt_min_iff.1 hρn).1.le
  have hρη : (p + q) * K ≤ η := by
    have := (lt_min_iff.1 hρn).2
    rw [lt_div_iff₀ hKpos] at this
    rw [hρ]
    linarith
  refine Finset.sup'_le _ _ fun k _ => ?_
  split_ifs with hkd
  · set l := ((k : ℤ) + d).toNat with hl
    have hlR : (l : ℝ) = k + d := by
      have : ((l : ℤ) : ℝ) = (((k : ℤ) + d : ℤ) : ℝ) := by rw [hl, Int.toNat_of_nonneg hkd]
      push_cast at this
      exact this
    have hε : ((l : ℝ) - k) / L = d / L := by rw [hlR]; ring
    have := l7_termV_le (E := E) (k := k) (l := l) hα hβ hp01.1 hp01.2 hq01.1 hq01.2 hL hmp hmq
      hρ1 hρη ?_
    · rwa [hε] at this
    · rw [hε, abs_div, abs_of_pos hL, div_le_iff₀ hL]
      exact hd
  · exact (exp_pos _).le

/-- Eq. (30) for one `n`: the conditions on `n` that the proof of `lemma7_upper` collects, with
`B = |E| + 1 + αβ` (a bound on `τ*` and `τ* + ε`), `a = αβ / B` (a lower bound on them) and
`C` the constant of the errors, give the bound for every `m` and `d`. The binomial index is
`k = ⌊τ* L⌋`, as in the proof of Lemma 4. -/
private theorem l7_upper_core {α β c c' E η B a C L0 : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 < c) (hB : B = |E| + 1 + α * β) (ha : a = α * β / B)
    (hC : C = 4 / a + |log (α * β)| + 2 + 2 * log 4)
    (hL0 : ∀ L ≥ L0, C + 2 * log (B * L + 1) ≤ η / 2 * L) {n : ℕ} (hn : 2 ≤ n)
    (hpn : edgeProb α n = α * log n / n) (hqn : edgeProb β n = β * log n / n)
    (hpα : α * (log n / n) < 1 / 2) (hqβ : β * (log n / n) < 1 / 2)
    (hpqη : 2 * (α * (α * (log n / n)) + β * (β * (log n / n))) < η / 2)
    (hcL : max L0 (7 / a) ≤ c * log n)
    (hsqn : c' * B ^ 2 * log n ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (m : ℕ) (hcm : c * n ≤ m) (hmc : (m : ℝ) < c' * (n : ℝ) ^ ((3 : ℝ) / 2))
    (d : ℤ) (hd : |(d : ℝ)| ≤ E * (m / n * log n)) :
    exp (-(m / n * log n * (gFun α β (d / (m / n * log n)) + η))) ≤
      dominantT m (edgeProb α n) (edgeProb β n) d := by
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hBpos : 0 < B := by rw [hB]; positivity
  have hapos : 0 < a := by rw [ha]; exact div_pos hαβ hBpos
  set p := edgeProb α n
  set q := edgeProb β n
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < log n := Real.log_pos hn1
  have hm : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hcm
  have hp0 : 0 < p := by rw [hpn]; positivity
  have hq0 : 0 < q := by rw [hqn]; positivity
  have hp1 : p ≤ 1 / 2 := by rw [hpn, mul_div_assoc]; exact hpα.le
  have hq1 : q ≤ 1 / 2 := by rw [hqn, mul_div_assoc]; exact hqβ.le
  set L := (m : ℝ) / n * log n with hLdef
  have hL : 0 < L := by positivity
  have hLc : c * log n ≤ L := by
    have : c ≤ m / n := by rw [le_div_iff₀ hn0]; exact hcm
    exact mul_le_mul_of_nonneg_right this hlogn.le
  have hLL0 : L0 ≤ L := (le_max_left _ _).trans (hcL.trans hLc)
  have haL : 7 ≤ a * L := by
    have := (le_max_right _ _).trans (hcL.trans hLc)
    rw [div_le_iff₀ hapos] at this
    linarith
  have hmp : (m : ℝ) * p = α * L := by rw [hpn, hLdef]; field_simp
  have hmq : (m : ℝ) * q = β * L := by rw [hqn, hLdef]; field_simp
  -- `ε`, `τ*` and its bounds
  set ε := (d : ℝ) / L with hεdef
  have hdε : (d : ℝ) = ε * L := by rw [hεdef]; field_simp
  have hε : |ε| ≤ |E| := by
    have : |ε| ≤ E := by rw [hεdef, abs_div, abs_of_pos hL, div_le_iff₀ hL]; exact hd
    exact this.trans (le_abs_self E)
  obtain ⟨t1, t2⟩ := tauStar_pos hα hβ ε
  have htm := tauStar_mul hα hβ ε
  obtain ⟨tb1, tb2⟩ := l7_tauStar_le hαβ.le ε
  set t := tauStar α β ε with htdef
  have htB : t ≤ B := by rw [hB]; linarith
  have htεB : t + ε ≤ B := by rw [hB]; linarith
  have hta : a ≤ t := by
    rw [ha, div_le_iff₀ hBpos, ← htm]
    exact mul_le_mul_of_nonneg_left htεB t1.le
  have htεa : a ≤ t + ε := by
    rw [ha, div_le_iff₀ hBpos, ← htm, mul_comm]
    exact mul_le_mul_of_nonneg_left htB t2.le
  -- the index `k = ⌊τ* L⌋` and `l = k + d`
  set k := ⌊t * L⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ t * L := Nat.floor_le (by positivity)
  have hk2 : t * L < k + 1 := Nat.lt_floor_add_one _
  have htεL : (t + ε) * L = t * L + ε * L := by ring
  have haLt := mul_le_mul_of_nonneg_right htεa hL.le
  have hBLt := mul_le_mul_of_nonneg_right htεB hL.le
  have hkdR : (0 : ℝ) < k + d := by
    rw [hdε]
    linarith
  have hkd : 0 ≤ (k : ℤ) + d := by
    have : (0 : ℝ) < (((k : ℤ) + d : ℤ) : ℝ) := by push_cast; exact hkdR
    exact_mod_cast this.le
  set l := ((k : ℤ) + d).toNat with hldef
  have hlR : (l : ℝ) = k + d := by
    have : ((l : ℤ) : ℝ) = (((k : ℤ) + d : ℤ) : ℝ) := by rw [hldef, Int.toNat_of_nonneg hkd]
    push_cast at this
    exact this
  -- `k² ≤ m` and `l² ≤ m`, from `m < c' n^{3/2}`
  have hBm : B ^ 2 * m * log n ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn0, show (3 : ℝ) / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have h1 : B ^ 2 * m * log n ^ 2 ≤ B ^ 2 * (c' * (n : ℝ) ^ ((3 : ℝ) / 2)) * log n ^ 2 := by
      gcongr
    have h2 : (n : ℝ) ^ ((3 : ℝ) / 2) * (c' * B ^ 2 * log n ^ 2) ≤
        (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hsqn (by positivity)
    have e : B ^ 2 * (c' * (n : ℝ) ^ ((3 : ℝ) / 2)) * log n ^ 2 =
        (n : ℝ) ^ ((3 : ℝ) / 2) * (c' * B ^ 2 * log n ^ 2) := by ring
    linarith
  have hBL : (B * L) ^ 2 ≤ m := by
    have e : (B * L) ^ 2 = (B ^ 2 * m * log n ^ 2) * m / (n : ℝ) ^ 2 := by
      rw [hLdef]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hBm hm.le
    linarith [mul_comm ((n : ℝ) ^ 2) (m : ℝ)]
  have hkB : (k : ℝ) ≤ B * L := hk1.trans (mul_le_mul_of_nonneg_right htB hL.le)
  have hlB : (l : ℝ) ≤ B * L := by
    rw [hlR, hdε]
    linarith
  have hk2m : k ^ 2 ≤ m := by
    have : (k : ℝ) ^ 2 ≤ m := (pow_le_pow_left₀ (Nat.cast_nonneg k) hkB 2).trans hBL
    exact_mod_cast this
  have hl2m : l ^ 2 ≤ m := by
    have : (l : ℝ) ^ 2 ≤ m := (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans hBL
    exact_mod_cast this
  -- `k, l ≥ 6`, from `a L ≥ 7`
  have haLk := mul_le_mul_of_nonneg_right hta hL.le
  have hk6 : 6 ≤ k := by
    have : (6 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hl6 : 6 ≤ l := by
    have : (6 : ℝ) ≤ l := by rw [hlR, hdε]; linarith
    exact_mod_cast this
  have hkmem : k ∈ range (m + 1) :=
    mem_range.2 (Nat.lt_succ_of_le ((Nat.le_self_pow two_ne_zero k).trans hk2m))
  -- `T* ≥ V(k, l)`
  refine le_trans ?_ (Finset.le_sup' (fun k : ℕ =>
    if 0 ≤ (k : ℤ) + d then termV m p q k ((k : ℤ) + d).toNat else 0) hkmem)
  simp only [hkd, ↓reduceIte, ← hldef]
  refine le_trans ?_ (l7_termV_ge hα hβ hp0 hp1 hq0 hq1 hL hmp hmq hk6 hl6 hk2m hl2m)
  apply exp_le_exp.2
  have hεl : ((l : ℝ) - k) / L = ε := by rw [hlR, hεdef]; ring
  rw [hεl]
  have hL1 : 1 / L ≤ a / 2 := by rw [div_le_iff₀ hL]; linarith
  have hτ1 : t - 1 / L ≤ k / L := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL]
    linarith
  have hτ2 : (k : ℝ) / L ≤ t := by rw [div_le_iff₀ hL]; exact hk1
  have hτ3 : a / 2 ≤ k / L := by linarith
  have hτ4 : a / 2 ≤ k / L + ε := by linarith
  have hh := l7_hFun_le hα hβ hL hapos hτ1 hτ2 hτ3 hτ4
  have hlk : log (k + 1) ≤ log (B * L + 1) := log_le_log (by positivity) (by linarith)
  have hll : log (l + 1) ≤ log (B * L + 1) := log_le_log (by positivity) (by linarith)
  have hL0b := hL0 L hLL0
  have hpq : 2 * L * (α * p + β * q) ≤ η / 2 * L := by
    have e : 2 * L * (α * p + β * q) =
        (2 * (α * (α * (log n / n)) + β * (β * (log n / n)))) * L := by
      rw [hpn, hqn]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hpqη.le hL.le
  have e1 : L * (gFun α β ε + η) = L * gFun α β ε + η / 2 * L + η / 2 * L := by ring
  rw [e1]
  rw [hC] at hL0b
  linarith

/-- **Lemma 7**, Eq. (30) (`lemma:result2`, in Lemma 7, `lemma1`): for every `c, c' > 0` and
`c n ≤ m < c' n^{3/2}`, `-log T*(m, p, q, ε) ≤ (m/n) log n · g(α, β, ε) + o((m/n) log n)`,
uniformly in `m` and in the bounded `ε`. -/
theorem lemma7_upper {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, c * n ≤ m → (m : ℝ) < c' * (n : ℝ) ^ ((3 : ℝ) / 2) →
      ∀ d : ℤ, |(d : ℝ)| ≤ E * (m / n * log n) →
        exp (-(m / n * log n * (gFun α β (d / (m / n * log n)) + η))) ≤
          dominantT m (edgeProb α n) (edgeProb β n) d := by
  have hαβ : 0 < α * β := mul_pos hα hβ
  set B : ℝ := |E| + 1 + α * β with hB
  have hBpos : 0 < B := by positivity
  set a : ℝ := α * β / B with ha
  have hapos : 0 < a := div_pos hαβ hBpos
  set C : ℝ := 4 / a + |log (α * β)| + 2 + 2 * log 4 with hC
  -- the errors `O(log L)` are `o(L)`
  have hlo : (fun L : ℝ => C + 2 * log (B * L + 1)) =o[atTop] id := by
    have hT : Tendsto (fun L : ℝ => B * L + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_id.const_mul_atTop hBpos)
    have hO : (fun L : ℝ => B * L + 1) =O[atTop] id :=
      (Asymptotics.isBigO_const_mul_self B id atTop).add
        (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).isBigO
    have h1 : (fun L : ℝ => log (B * L + 1)) =o[atTop] id :=
      (Real.isLittleO_log_id_atTop.comp_tendsto hT).trans_isBigO hO
    exact (Asymptotics.isLittleO_const_id_atTop C).add (h1.const_mul_left 2)
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (hlo.bound (half_pos hη))
  have hL0' : ∀ L ≥ max L0 0, C + 2 * log (B * L + 1) ≤ η / 2 * L := by
    intro L hL
    have h := hL0 L ((le_max_left _ _).trans hL)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg ((le_max_right _ _).trans hL)] at h
    exact (le_abs_self _).trans h
  -- `p, q → 0`, `log n → ∞` and `(log n)² = o(n^{1/2})`
  have hr : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hrα : ∀ᶠ n : ℕ in atTop, α * (log n / n) < 1 / 2 := by
    have := hr.const_mul α
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hrβ : ∀ᶠ n : ℕ in atTop, β * (log n / n) < 1 / 2 := by
    have := hr.const_mul β
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hrη : ∀ᶠ n : ℕ in atTop,
      2 * (α * (α * (log n / n)) + β * (β * (log n / n))) < η / 2 := by
    have := (((hr.const_mul α).const_mul α).add ((hr.const_mul β).const_mul β)).const_mul 2
    simp only [mul_zero, add_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hη))
  have hlogn : ∀ᶠ n : ℕ in atTop, max (max L0 0) (7 / a) ≤ c * log n :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hc).eventually_ge_atTop _
  have hsq : ∀ᶠ n : ℕ in atTop, c' * B ^ 2 * log n ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (c := 1 / (c' * B ^ 2)) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn0 _),
      abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hn
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hn
    linarith
  filter_upwards [edgeProb_eventually_eq α, edgeProb_eventually_eq β, eventually_ge_atTop 2, hrα,
    hrβ, hrη, hlogn, hsq] with n hpn hqn hn hpα hqβ hpqη hcL hsqn
  exact l7_upper_core hα hβ hc hB ha hC hL0' hn hpn hqn hpα hqβ hpqη hcL hsqn

end Abbe2016
