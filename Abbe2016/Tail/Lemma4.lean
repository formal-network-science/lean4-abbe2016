module

public import Abbe2016.Tail.Lemma7

/-! # Lemma 4: the lower bound on `T(n/2, p, q, log n / log log n)`

Stated in Section V and proved in Appendix A, from Eq. (30) of Lemma 7 with `m = n/2`. The
theorem takes `n = 2m`, and states the bound on `-log T` as a bound on `T`, which says the same for
`T > 0`.

The proof applies Eq. (30) at the integer offset `δ = ⌈log n / log log n⌉`, which is
`ε (m/n) log n` for `ε = 2δ / log n`, of order `2 / log log n`. The paper writes
`ε = 1/log log n`, which misses the factor `m/n = 1/2` (and `q = α log n / n` for
`q = β log n / n`); the proof uses only `ε → 0`, through the
continuity of `g` at `0` and `g(α, β, 0) = 2 f(α, β)`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `binPMF m p k ≥ 0` for `0 ≤ p ≤ 1`. -/
private theorem l7_binPMF_nonneg_of_mem {m k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binPMF m p k := by
  have : 0 ≤ 1 - p := by linarith [hp.2]
  have := hp.1
  unfold binPMF
  positivity

/-- `T(N_z, N_w, p, q, ε)` decreases in `ε`. -/
private theorem l7_tailTgen_anti {Nz Nw : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {ε ε' : ℝ} (h : ε ≤ ε') :
    tailTgen Nz Nw p q ε' ≤ tailTgen Nz Nw p q ε := by
  unfold tailTgen
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h.trans h1) h2
  · exact mul_nonneg (l7_binPMF_nonneg_of_mem hp) (l7_binPMF_nonneg_of_mem hq)
  · exact le_rfl

/-- The dominant term `T*(m, p, q, δ)` at the integer offset `δ ≥ 0` is at most the sum
of Eq. (44), whose terms are nonnegative. The term of `T*` at `k` is the term of the sum at `k` for
`k ≤ m - δ`, and is `0` for `k > m - δ`, where `C(m, k + δ) = 0`. -/
private theorem l7_dominantT_le {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (m δ : ℕ) :
    dominantT m p q δ ≤ ∑ k ∈ range (m - δ + 1), binPMF m p k * binPMF m q (k + δ) := by
  have hnn : ∀ k ∈ range (m - δ + 1), 0 ≤ binPMF m p k * binPMF m q (k + δ) :=
    fun k _ => mul_nonneg (l7_binPMF_nonneg_of_mem hp) (l7_binPMF_nonneg_of_mem hq)
  refine Finset.sup'_le _ _ fun k _ => ?_
  have hkd : (0 : ℤ) ≤ (k : ℤ) + (δ : ℤ) := by positivity
  simp only [hkd, ↓reduceIte, show ((k : ℤ) + (δ : ℤ)).toNat = k + δ by omega]
  rcases le_or_gt (k + δ) m with h | h
  · exact single_le_sum hnn (mem_range.2 (by omega))
  · have h0 : binPMF m q (k + δ) = 0 := by
      rw [binPMF, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
    rw [termV, h0, mul_zero]
    exact sum_nonneg hnn

/-- `g(α, β, ·)` is continuous at `0`, the step "`ε log β = o(1)`, `2 √((ε/2)² + αβ) = 2 √(αβ)
+ o(1)`, `(ε/2) log(…) = o(1)`" of the proof of Lemma 4. -/
private theorem l7_gFun_continuousAt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousAt (gFun α β) 0 := by
  have hP : 0 < α * β := mul_pos hα hβ
  have hs : 0 < √((0 / 2 : ℝ) ^ 2 + α * β) := by
    rw [zero_div, zero_pow two_ne_zero, zero_add]
    exact Real.sqrt_pos.2 hP
  unfold gFun
  apply ContinuousAt.add
  · fun_prop
  · apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.log _ (by simp [hP.ne', (Real.sqrt_pos.2 hP).ne'])
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hs.ne')

/-- **Eq. (44)** (`eq:44`): `T(n/2, p, q, δ)` is at least the probability that `∑ (Z_i - W_i)`
equals the integer `δ`. -/
theorem eq44 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m δ : ℕ) :
    ∑ k ∈ range (m - δ + 1), binPMF m p k * binPMF m q (k + δ) ≤ tailT m p q δ := by
  unfold tailT tailTgen
  have hnn : ∀ k l, 0 ≤ binPMF m p k * binPMF m q l :=
    fun k l => mul_nonneg (l7_binPMF_nonneg_of_mem hp) (l7_binPMF_nonneg_of_mem hq)
  calc ∑ k ∈ range (m - δ + 1), binPMF m p k * binPMF m q (k + δ)
      ≤ ∑ k ∈ range (m + 1), binPMF m p k * binPMF m q (k + δ) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun _ _ _ => hnn _ _)
    _ ≤ ∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1),
          if (δ : ℝ) ≤ (l : ℝ) - k then binPMF m p k * binPMF m q l else 0 := by
        refine sum_le_sum fun k _ => ?_
        have hnn' : ∀ l ∈ range (m + 1),
            0 ≤ if (δ : ℝ) ≤ (l : ℝ) - k then binPMF m p k * binPMF m q l else 0 := by
          intro l _
          split_ifs
          · exact hnn _ _
          · exact le_rfl
        rcases le_or_gt (k + δ) m with h | h
        · refine le_trans (le_of_eq ?_)
            (single_le_sum hnn' (mem_range.2 (by omega : k + δ < m + 1)))
          split_ifs with hc
          · rfl
          · exact (hc (by push_cast; linarith)).elim
        · have h0 : binPMF m q (k + δ) = 0 := by
            rw [binPMF, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
          rw [h0, mul_zero]
          exact sum_nonneg hnn'

/-- **Eq. (45)** (`start`): `T(m, p, q, δ) ≥ T*(m, p, q, δ)` for an integer `δ ≥ 0`: the sum of
Eq. (44) is at least each of its terms. -/
theorem eq45 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m δ : ℕ) :
    dominantT m p q δ ≤ tailT m p q δ :=
  (l7_dominantT_le hp hq m δ).trans (eq44 hp hq m δ)

/-- **Lemma 4** (`lemma-conv`): for `α > β > 0`,
`-log T(n/2, α log n / n, β log n / n, log n / log log n) ≤ f(α, β) log n + o(log n)`. -/
theorem lemma4 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      exp (-((thresholdF α β + η) * log (2 * m))) ≤
        tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (log (2 * m) / log (log (2 * m))) := by
  have hα : 0 < α := hβ.trans hβα
  -- Eq. (30) of Lemma 7 with `c = 1/2`, `c' = 1`, `E = 1`, at `n = 2m`
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m two_pos) tendsto_id
  have h7 := h2m.eventually (lemma7_upper hα hβ (c := 1 / 2) (c' := 1) (by norm_num) one_pos 1 hη)
  -- `x = log n` and `y = log log n` tend to infinity
  have hx : Tendsto (fun m : ℕ => log (2 * (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos)
  have hy : Tendsto (fun m : ℕ => log (log (2 * (m : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  -- `ε = δ / (log n / 2) → 0`, with `δ = ⌈log n / log log n⌉`
  set δ : ℕ → ℕ := fun m => ⌈log (2 * (m : ℝ)) / log (log (2 * (m : ℝ)))⌉₊ with hδ
  have hε : Tendsto (fun m : ℕ => (δ m : ℝ) / (log (2 * (m : ℝ)) / 2)) atTop (𝓝 0) := by
    have hup : Tendsto (fun m : ℕ => 2 / log (log (2 * (m : ℝ))) + 2 / log (2 * (m : ℝ)))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (hy.inv_tendsto_atTop.const_mul 2).add (hx.inv_tendsto_atTop.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hx.eventually_gt_atTop 0] with m hm
      positivity
    · filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with m hm1 hm2
      have hc := Nat.ceil_lt_add_one (div_pos hm1 hm2).le
      rw [div_le_iff₀ (by positivity)]
      have e : (2 / log (log (2 * (m : ℝ))) + 2 / log (2 * (m : ℝ))) *
          (log (2 * (m : ℝ)) / 2) =
          log (2 * (m : ℝ)) / log (log (2 * (m : ℝ))) + 1 := by
        field_simp
      rw [e]
      exact hc.le
  have hg := ((l7_gFun_continuousAt hα hβ).tendsto.comp hε)
  rw [gFun_zero α β hα.le hβ.le] at hg
  filter_upwards [h7, hg.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    hx.eventually_ge_atTop 4, hy.eventually_ge_atTop 4, eventually_ge_atTop 1]
    with m hm7 hmg hx4 hy4 hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set x := log (2 * (m : ℝ)) with hxdef
  set y := log x with hydef
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hp := edgeProb_mem_Icc hα.le (2 * m)
  have hq := edgeProb_mem_Icc hβ.le (2 * m)
  -- `m / n * log n = x / 2`
  have hL : (m : ℝ) / ((2 * m : ℕ) : ℝ) * log ((2 * m : ℕ) : ℝ) = x / 2 := by
    push_cast
    rw [← hxdef]
    field_simp
  -- `δ ≤ log n / 2`, the hypothesis `|ε| ≤ E` of Eq. (30) with `E = 1`
  have hδx : (δ m : ℝ) ≤ x / 2 := by
    have hc := Nat.ceil_lt_add_one (div_pos hx0 hy0).le
    have h1 : x / y ≤ x / 4 := div_le_div_of_nonneg_left hx0.le (by norm_num) hy4
    change (⌈x / y⌉₊ : ℝ) ≤ x / 2
    linarith
  have hT := hm7 m (by push_cast; linarith) (by
      push_cast
      have h3 : (2 * (m : ℝ)) ^ ((3 : ℝ) / 2) = 2 * m * (2 * m) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' (by positivity) (by norm_num)]
        norm_num
      have h4 : (1 : ℝ) ≤ (2 * m) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      rw [h3, one_mul]
      nlinarith) (δ m : ℤ) (by
      rw [hL]
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
      exact hδx)
  rw [hL] at hT
  push_cast at hT
  calc exp (-((thresholdF α β + η) * x))
      ≤ exp (-(x / 2 * (gFun α β (δ m / (x / 2)) + η))) := by
        apply exp_le_exp.2
        have : gFun α β (δ m / (x / 2)) + η ≤ 2 * thresholdF α β + 2 * η := by
          have := hmg
          simp only [Function.comp_apply] at this
          linarith
        nlinarith
    _ ≤ dominantT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (δ m) := hT
    _ ≤ tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (δ m) := eq45 hp hq m (δ m)
    _ ≤ tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (x / y) :=
        l7_tailTgen_anti hp hq (Nat.le_ceil _)

end Abbe2016
