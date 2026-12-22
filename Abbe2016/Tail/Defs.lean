module

public import Abbe2016.Model.Binomial

/-! # The tail of a difference of binomial variables (Appendix A)

Definitions 1 and 3 of the paper: `T(N, p, q, ε) = P(∑_{i ≤ N} (Z_i - W_i) ≥ ε)`, where the `W_i`
are independent `Bernoulli(p)` and the `Z_i` independent `Bernoulli(q)`. Here `T` is the finite
sum over the values `k` of `∑ W_i` and `l` of `∑ Z_i`, with the binomial probabilities
(`tailT`); `tailT_eq_measure` proves that it is the probability of the paper's definition under
the product of Bernoulli laws. The proofs of Lemmas 4 and 9 use sums of different lengths
(`tailTgen`), and Lemma 9 a negative `ε`, which the paper's definition (`ε ≥ 0`) does not cover
but which the formula does.

Lemma 7's dominant term `T*(m, p, q, ε) = max_{τ > 0} V(m, p, q, τ, ε)` takes binomial
coefficients at `τ (m/n) log n` and `(τ + ε)(m/n) log n`, which are not integers; the paper rounds
them down (proof of Lemma 4). Here `V` is a function of two integer indices `k` and `l = k + d`
(`termV`), and `T*` the maximum over `k` at the offset `d` (`dominantT`); the paper's `τ` and `ε`
are `k / ((m/n) log n)` and `d / ((m/n) log n)`.

The functions of the paper: `f(α, β) = (α + β)/2 - √(αβ)` (`thresholdF`, the paper's `c_{α,β}`),
`g` of Eq. (28) (`gFun`), `h` of Eq. (41) (`hFun`), its minimiser `τ*` of Eq. (42) (`tauStar`),
and the function `g` of the proof of Theorem 4 (`gFun4`), which is `gFun` at a doubled argument,
halved (`gFun_two_mul`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- The threshold function `f(α, β) = (α + β)/2 - √(αβ)` of the paper (`c_{α,β}` in the proof of
Theorem 2). -/
noncomputable def thresholdF (α β : ℝ) : ℝ := (α + β) / 2 - √(α * β)

/-- `T(N_z, N_w, p, q, ε) = P(∑_{i ≤ N_z} Z_i - ∑_{i ≤ N_w} W_i ≥ ε)`, with independent
`W_i ∼ Bernoulli(p)` and `Z_i ∼ Bernoulli(q)`: the sum over the values `k` of the `W`-sum and `l`
of the `Z`-sum. -/
noncomputable def tailTgen (Nz Nw : ℕ) (p q ε : ℝ) : ℝ :=
  ∑ k ∈ range (Nw + 1), ∑ l ∈ range (Nz + 1),
    if ε ≤ (l : ℝ) - k then binPMF Nw p k * binPMF Nz q l else 0

/-- **Definition 1** and **Definition 3** (`def:definitionofT`):
`T(N, p, q, ε) = P(∑_{i = 1}^N (Z_i - W_i) ≥ ε)`, where `W_1, …, W_N` are independent
`Bernoulli(p)` and `Z_1, …, Z_N` independent `Bernoulli(q)`, independent of the `W_i`. -/
noncomputable def tailT (N : ℕ) (p q ε : ℝ) : ℝ := tailTgen N N p q ε

/-- `T(N_z, N_w, p, q, ε)` as an iterated expectation. -/
theorem tailTgen_eq_binExp (Nz Nw : ℕ) (p q ε : ℝ) :
    tailTgen Nz Nw p q ε =
      binExp Nz q fun l => binExp Nw p fun k => if ε ≤ (l : ℝ) - k then 1 else 0 := by
  unfold tailTgen binExp
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

section Measure

open scoped ENNReal

open MeasureTheory ProbabilityTheory unitInterval

/-- The point `(1_{i ∈ s})_i` of `ℝ^N`, for `s ⊆ Fin N`. -/
private def l7_pt {N : ℕ} (s : Finset (Fin N)) : Fin N → ℝ := fun i => if i ∈ s then 1 else 0

/-- The mass `r^{|s|} (1 - r)^{N - |s|}` of the point `l7_pt s` under the product of `N` laws
`Bernoulli(r)`. -/
private noncomputable def l7_wt {N : ℕ} (r : I) (s : Finset (Fin N)) : ℝ≥0∞ :=
  (∏ _i ∈ s, (unitInterval.toNNReal r : ℝ≥0∞)) *
    ∏ _i ∈ univ \ s, (unitInterval.toNNReal (σ r) : ℝ≥0∞)

/-- The indicator of a box is the product of the indicators of its sides. -/
private theorem l7_indicator_pi {N : ℕ} (t : Fin N → Set ℝ) (x : Fin N → ℝ) :
    (Set.univ.pi t).indicator (1 : (Fin N → ℝ) → ℝ≥0∞) x = ∏ i, (t i).indicator 1 (x i) := by
  by_cases h : x ∈ Set.univ.pi t
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- The product of `N` laws `Bernoulli(r)` on `{0, 1} ⊆ ℝ` is the sum, over `s ⊆ Fin N`, of the
point masses at `l7_pt s` with the weights `l7_wt r s`. -/
private theorem l7_pi_ber (N : ℕ) (r : I) :
    Measure.pi (fun _ : Fin N => Ber((1 : ℝ), 0, r)) =
      ∑ s : Finset (Fin N), l7_wt r s • Measure.dirac (l7_pt s) := by
  refine Measure.pi_eq fun t ht => ?_
  simp [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht), Measure.dirac_apply' _ (ht _),
    bernoulliMeasure_def]
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [l7_indicator_pi, ← Finset.prod_sdiff (Finset.subset_univ s)]
  have h1 : ∏ i ∈ s, (t i).indicator (1 : ℝ → ℝ≥0∞) (l7_pt s i) =
      ∏ i ∈ s, (t i).indicator 1 1 :=
    Finset.prod_congr rfl fun i hi => by simp [l7_pt, hi]
  have h0 : ∏ i ∈ univ \ s, (t i).indicator (1 : ℝ → ℝ≥0∞) (l7_pt s i) =
      ∏ i ∈ univ \ s, (t i).indicator 1 0 :=
    Finset.prod_congr rfl fun i hi => by simp [l7_pt, (Finset.mem_sdiff.1 hi).2]
  rw [h1, h0, l7_wt, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- The product of the two products of Bernoulli laws is the sum of the point masses at the pairs
`(l7_pt s, l7_pt t)`, with the weights `l7_wt q s * l7_wt p t`. -/
private theorem l7_prod_ber (N : ℕ) (p q : I) :
    (Measure.pi fun _ : Fin N => Ber((1 : ℝ), 0, q)).prod
        (Measure.pi fun _ : Fin N => Ber((1 : ℝ), 0, p)) =
      ∑ s : Finset (Fin N), ∑ t : Finset (Fin N),
        (l7_wt q s * l7_wt p t) • Measure.dirac (l7_pt s, l7_pt t) := by
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [l7_pi_ber, l7_pi_ber]
  simp [Measure.dirac_apply' _ (hA.prod hB), Measure.dirac_apply' _ hA,
    Measure.dirac_apply' _ hB, Set.indicator_prod_one, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Measure

open MeasureTheory ProbabilityTheory unitInterval in
/-- `tailT` is the probability of Definition 1 under the product of the Bernoulli laws. -/
theorem tailT_eq_measure (N : ℕ) (p q : I) (ε : ℝ) :
    tailT N p q ε =
      ((Measure.pi fun _ : Fin N => Ber((1 : ℝ), 0, q)).prod
          (Measure.pi fun _ : Fin N => Ber((1 : ℝ), 0, p))).real
        {x | ε ≤ ∑ i, (x.1 i - x.2 i)} := by
  set S := {x : (Fin N → ℝ) × (Fin N → ℝ) | ε ≤ ∑ i, (x.1 i - x.2 i)} with hSdef
  -- the weights and the sums of the coordinates of the points
  have hw : ∀ (r : I) (s : Finset (Fin N)),
      (l7_wt r s).toReal = (r : ℝ) ^ #s * (1 - r) ^ (N - #s) := by
    intro r s
    simp [l7_wt, ENNReal.toReal_mul, Finset.card_sdiff, coe_symm_eq]
  have hwt : ∀ (r : I) (s : Finset (Fin N)), l7_wt r s ≠ ⊤ := by
    intro r s
    simp [l7_wt, ENNReal.mul_ne_top]
  have hpt : ∀ s : Finset (Fin N), ∑ i, l7_pt s i = #s := by
    intro s
    simp [l7_pt]
  have hind : ∀ s t : Finset (Fin N),
      (S.indicator (1 : (Fin N → ℝ) × (Fin N → ℝ) → ENNReal) (l7_pt s, l7_pt t)).toReal =
        if ε ≤ (#s : ℝ) - #t then 1 else 0 := by
    intro s t
    have hmem : (l7_pt s, l7_pt t) ∈ S ↔ ε ≤ (#s : ℝ) - #t := by
      rw [hSdef, Set.mem_ofPred_eq, Finset.sum_sub_distrib, hpt, hpt]
    by_cases h : ε ≤ (#s : ℝ) - #t
    · simp [Set.indicator_of_mem (hmem.2 h), h]
    · simp [Set.indicator_of_notMem (fun h' => h (hmem.1 h')), h]
  have hindt : ∀ s t : Finset (Fin N),
      S.indicator (1 : (Fin N → ℝ) × (Fin N → ℝ) → ENNReal) (l7_pt s, l7_pt t) ≠ ⊤ := by
    intro s t
    unfold Set.indicator
    split_ifs <;> simp
  -- the probability as a finite sum
  rw [l7_prod_ber, measureReal_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
  -- the real value of each term
  set G : ℕ → ℕ → ℝ := fun a b => if ε ≤ (a : ℝ) - b then
    ((q : ℝ) ^ a * (1 - q) ^ (N - a)) * ((p : ℝ) ^ b * (1 - p) ^ (N - b)) else 0 with hG
  have hX : ∀ s t : Finset (Fin N),
      l7_wt q s * l7_wt p t * S.indicator 1 (l7_pt s, l7_pt t) ≠ ⊤ :=
    fun s t => ENNReal.mul_ne_top (ENNReal.mul_ne_top (hwt q s) (hwt p t)) (hindt s t)
  have hterm : ∀ s t : Finset (Fin N),
      (l7_wt q s * l7_wt p t * S.indicator 1 (l7_pt s, l7_pt t)).toReal = G #s #t := by
    intro s t
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hw, hw, hind]
    simp only [hG]
    split_ifs <;> ring
  have hsum : (∑ s : Finset (Fin N), ∑ t : Finset (Fin N),
      l7_wt q s * l7_wt p t * S.indicator 1 (l7_pt s, l7_pt t)).toReal =
        ∑ s : Finset (Fin N), ∑ t : Finset (Fin N), G #s #t := by
    rw [ENNReal.toReal_sum (fun s _ => ENNReal.sum_ne_top.2 fun t _ => hX s t)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_sum (fun t _ => hX s t)]
    exact Finset.sum_congr rfl fun t _ => hterm s t
  -- the sum over the subsets, grouped by their sizes
  rw [hsum, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun a => ∑ t ∈ (univ : Finset (Fin N)).powerset, G a #t),
    Finset.card_univ, Fintype.card_fin, tailT, tailTgen, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_powerset_apply_card (fun b => G l b), Finset.card_univ, Fintype.card_fin,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hG, nsmul_eq_mul, binPMF]
  split_ifs <;> ring

/-- The term `V` of Lemma 7 at the integer indices `k` (the paper's `τ (m/n) log n`) and `l`
(the paper's `(τ + ε)(m/n) log n`): `C(m, l) C(m, k) p^k q^l (1 - p)^(m - k) (1 - q)^(m - l)`,
the probability that the `W`-sum is `k` and the `Z`-sum is `l`. -/
noncomputable def termV (m : ℕ) (p q : ℝ) (k l : ℕ) : ℝ :=
  binPMF m p k * binPMF m q l

/-- The dominant term `T*(m, p, q, ε)` of Lemma 7 at the integer offset `d` (the paper's
`ε (m/n) log n`): the largest `V` over the pairs of indices `(k, k + d)` with `0 ≤ k ≤ m` and
`k + d ≥ 0` (`V` vanishes when `k + d > m`, since `C(m, l) = 0` for `l > m`). -/
noncomputable def dominantT (m : ℕ) (p q : ℝ) (d : ℤ) : ℝ :=
  (range (m + 1)).sup' nonempty_range_add_one fun k =>
    if 0 ≤ (k : ℤ) + d then termV m p q k ((k : ℤ) + d).toNat else 0

/-- The function `g` of Eq. (28) (`defg`). -/
noncomputable def gFun (α β ε : ℝ) : ℝ :=
  (α + β) - ε * log β - 2 * √((ε / 2) ^ 2 + α * β) +
    ε / 2 * log (α * β * ((√((ε / 2) ^ 2 + α * β) + ε / 2) / (√((ε / 2) ^ 2 + α * β) - ε / 2)))

/-- The function `h` of Eq. (41). -/
noncomputable def hFun (α β τ ε : ℝ) : ℝ :=
  (τ + ε) * log ((τ + ε) / exp 1) + τ * log (τ / exp 1) - τ * log (α * β) - ε * log β + (α + β)

/-- The minimiser `τ* = -ε/2 + √((ε/2)² + αβ)` of `h` in `τ`, Eq. (42). -/
noncomputable def tauStar (α β ε : ℝ) : ℝ := -(ε / 2) + √((ε / 2) ^ 2 + α * β)

/-- The function `g(α, β, δ')` of the proof of Theorem 4. -/
noncomputable def gFun4 (α β δ' : ℝ) : ℝ :=
  (α + β) / 2 - √(δ' ^ 2 + α * β) - δ' * log β +
    δ' / 2 * log (α * β * ((√(δ' ^ 2 + α * β) + δ') / (√(δ' ^ 2 + α * β) - δ')))

/-- `b log(b/e) + (a - b) log b ≤ a log(a/e)` for `a, b > 0`: the convexity of `x log(x/e)`,
from `log x ≤ x - 1`. -/
theorem mul_log_div_exp_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * log (b / exp 1) + (a - b) * log b ≤ a * log (a / exp 1) := by
  rw [log_div ha.ne' (exp_pos 1).ne', log_div hb.ne' (exp_pos 1).ne', log_exp]
  have h1 : log (b / a) ≤ b / a - 1 := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h1
  have h2 : a * (log b - log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (b / a - 1) = b - a := by field_simp
  rw [h3] at h2
  nlinarith

/-- `τ* > 0` and `τ* + ε > 0` for `α, β > 0`. -/
theorem tauStar_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ε : ℝ) :
    0 < tauStar α β ε ∧ 0 < tauStar α β ε + ε := by
  have hP : 0 < α * β := mul_pos hα hβ
  have hS : |ε / 2| < √((ε / 2) ^ 2 + α * β) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have := abs_lt.1 hS
  unfold tauStar
  constructor <;> linarith [this.1, this.2]

/-- `τ* (τ* + ε) = αβ`: the equation of the minimum of `h`. -/
theorem tauStar_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ε : ℝ) :
    tauStar α β ε * (tauStar α β ε + ε) = α * β := by
  have hP : 0 ≤ (ε / 2) ^ 2 + α * β := by positivity
  have hs := Real.sq_sqrt hP
  unfold tauStar
  nlinarith [hs]

/-- The two functions `g` of the paper: the one of Theorem 4 is the one of Eq. (28) at twice its
argument, halved. -/
theorem gFun_two_mul (α β δ' : ℝ) : gFun α β (2 * δ') = 2 * gFun4 α β δ' := by
  have h : 2 * δ' / 2 = δ' := by ring
  simp only [gFun, gFun4, h]
  ring

/-- `g = h(τ*)`: the value of Eq. (28) is the minimum of `h` (the last step of Lemma 7's proof). -/
theorem gFun_eq_hFun_tauStar {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ε : ℝ) :
    gFun α β ε = hFun α β (tauStar α β ε) ε := by
  obtain ⟨h1, h2⟩ := tauStar_pos hα hβ ε
  have hm := tauStar_mul hα hβ ε
  set S := √((ε / 2) ^ 2 + α * β) with hS
  have ht : tauStar α β ε = S - ε / 2 := by unfold tauStar; ring
  have ht2 : tauStar α β ε + ε = S + ε / 2 := by rw [ht]; ring
  have hSm : 0 < S - ε / 2 := by rw [← ht]; exact h1
  have hSp : 0 < S + ε / 2 := by rw [← ht2]; exact h2
  have hprod : α * β = (S - ε / 2) * (S + ε / 2) := by rw [← ht, ← ht2]; exact hm.symm
  have harg : α * β * ((S + ε / 2) / (S - ε / 2)) = (S + ε / 2) ^ 2 := by
    rw [hprod, mul_comm (S - ε / 2), mul_assoc, mul_div_cancel₀ _ hSm.ne']; ring
  simp only [gFun, hFun, ← hS]
  have ht2' : S - ε / 2 + ε = S + ε / 2 := by ring
  rw [harg, ht, ht2', Real.log_pow, log_div hSp.ne' (exp_pos 1).ne',
    log_div hSm.ne' (exp_pos 1).ne', log_exp, hprod, log_mul hSm.ne' hSp.ne']
  push_cast
  ring

/-- `τ*` minimises `h(α, β, ·, ε)` over the `τ > 0` with `τ + ε > 0` (Eq. (42)). -/
theorem hFun_tauStar_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ε τ : ℝ) (hτ : 0 < τ)
    (hτε : 0 < τ + ε) : hFun α β (tauStar α β ε) ε ≤ hFun α β τ ε := by
  obtain ⟨h1, h2⟩ := tauStar_pos hα hβ ε
  have hm := tauStar_mul hα hβ ε
  have hlog : log (α * β) = log (tauStar α β ε) + log (tauStar α β ε + ε) := by
    rw [← hm, log_mul h1.ne' h2.ne']
  have k1 := mul_log_div_exp_add_le hτε h2
  have k2 := mul_log_div_exp_add_le hτ h1
  unfold hFun
  rw [hlog]
  nlinarith [k1, k2]

/-- `g(α, β, 0) = 2 f(α, β)`. -/
theorem gFun_zero (α β : ℝ) : gFun α β 0 = 2 * thresholdF α β := by
  simp only [gFun, thresholdF]
  norm_num
  ring

end Abbe2016
