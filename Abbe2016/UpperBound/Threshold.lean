module

public import Abbe2016.UpperBound.Theorem2

/-! # Section III: recovery at the threshold

"For `α, β > 0`, recovery is still possible at the threshold": for `α > β > 0` with
`f(α, β) = 1`, maximum likelihood recovers the communities with high probability
(`thr_recovery`). The paper states it without proof. The argument is Section VI's union bound
with the Chernoff bound sharpened by the anticoncentration of the tilted law:

- Eq. (12) bounds the failure probability by `∑_{k=1}^{n/4} C(n/2, k)² P_n^{(k)}`;
- at `f(α, β) = 1`, Eq. (13), `C(n, k) ≤ (ne/k)^k` and the inequality
  `log 2k - (2k/n) log n ≥ (1/3) log 2k` of the proof of Theorem 2 bound the `k`-th term by
  `exp[-(2/3) k (log 2k - 3)]`, which is summable in `k` and does not depend on `n`
  (`thr_choose_sq_mul_exp_le`);
- each term tends to `0` (`thr_term_tendsto`): under the exponential tilt with `e^t = √(p/q)`,
  the parameter of Eq. (13), the law of `Z` is again binomial, with a mean of order `log n`, so
  that its largest atom tends to `0` (`thr_binPMF_le`), and `P_n^{(k)}` is at most the bound of
  Eq. (13) times that atom divided by `1 - e^{-t}` (`thr_tailT_le`);
- the sum tends to `0` by dominated convergence. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

section Anticoncentration

/-- `∑_i P(Bin(N, r) = i) = 1`. -/
private theorem thr_sum_binPMF (N : ℕ) (r : ℝ) : ∑ i ∈ range (N + 1), binPMF N r i = 1 := by
  have h := add_pow r (1 - r) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  unfold binPMF; ring

/-- The ratio of consecutive atoms of `Bin(N, r)`:
`P(X = i + 1) (i + 1)(1 - r) = P(X = i) (N - i) r`. -/
private theorem thr_binPMF_succ {N i : ℕ} (r : ℝ) (hi : i ≤ N) :
    binPMF N r (i + 1) * ((i + 1) * (1 - r)) = binPMF N r i * ((N - i) * r) := by
  rcases hi.lt_or_eq with hlt | rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hC : ((i + d + 1).choose (i + 1) : ℝ) * (i + 1) = (i + d + 1).choose i * (d + 1) := by
      have h := Nat.choose_succ_right_eq (i + d + 1) i
      rw [show i + d + 1 - i = d + 1 by omega] at h
      exact_mod_cast h
    unfold binPMF
    rw [show i + d + 1 - (i + 1) = d by omega, show i + d + 1 - i = d + 1 by omega]
    push_cast
    calc _ = ((i + d + 1).choose (i + 1) * (i + 1) : ℝ) * (r ^ (i + 1) * (1 - r) ^ (d + 1)) := by
          ring
      _ = _ := by rw [hC]; ring
  · rw [l8_binPMF_of_lt (Nat.lt_succ_self i)]; ring

/-- **Anticoncentration of the binomial law**: for `0 < r ≤ 1/2` and `2J(J + 1) ≤ (N + 1) r`,
every atom of `Bin(N, r)` is at most `2/(J + 1)`. At a mode `i₀`, `i₀ + 1 ≥ (N + 1) r`, and going
down from `i₀` the ratio of the atoms at `i₀ - j - 1` and `i₀ - j` is at least
`1 - 2(j + 1)/((N + 1) r)`, so that the atom at `i₀ - j` is at least
`1 - j(j + 1)/((N + 1) r) ≥ 1/2` times the largest one for `j ≤ J`. These `J + 1` atoms add up to at
most `1`. -/
theorem thr_binPMF_le {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (J : ℕ)
    (hJ : 2 * (J * (J + 1) : ℝ) ≤ (N + 1) * r) (i : ℕ) (hi : i ≤ N) :
    binPMF N r i ≤ 2 / (J + 1) := by
  have hr1 : r ≤ 1 := by linarith
  have hnn : ∀ i, 0 ≤ binPMF N r i := l8_binPMF_nonneg hr0.le hr1
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  set μ : ℝ := (N + 1) * r with hμ
  have hμ0 : 0 < μ := by positivity
  -- a mode `i₀`
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image (range (N + 1)) (binPMF N r) nonempty_range_add_one
  have hi₀N : i₀ ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hi₀)
  refine (hmax i (mem_range.2 (Nat.lt_succ_iff.2 hi))).trans ?_
  set D := binPMF N r i₀ with hDdef
  have hD0 : 0 < D := by
    by_contra h
    have h0 : ∑ i ∈ range (N + 1), binPMF N r i ≤ 0 :=
      sum_nonpos fun j hj => (hmax j hj).trans (not_lt.1 h)
    rw [thr_sum_binPMF] at h0
    linarith
  -- `i₀ + 1 ≥ (N + 1) r`
  have hmode : μ ≤ i₀ + 1 := by
    have h1 := thr_binPMF_succ r hi₀N
    have h2 : binPMF N r (i₀ + 1) ≤ D := by
      rcases hi₀N.lt_or_eq with hlt | heq
      · exact hmax _ (mem_range.2 (by omega))
      · rw [l8_binPMF_of_lt (by omega)]; exact hD0.le
    have h3 : D * ((N - i₀) * r) ≤ D * ((i₀ + 1) * (1 - r)) := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (by linarith))
    have h4 := le_of_mul_le_mul_left h3 hD0
    rw [hμ]
    nlinarith
  have hJi : J ≤ i₀ := by
    rcases Nat.eq_zero_or_pos J with h | h
    · omega
    · have h1 : (1 : ℝ) ≤ J := by exact_mod_cast h
      have : (J : ℝ) ≤ i₀ := by nlinarith
      exact_mod_cast this
  -- the atoms at `i₀ - j`, `j ≤ J`
  have hdown : ∀ j ≤ J, (1 - j * (j + 1) / μ) * D ≤ binPMF N r (i₀ - j) := by
    intro j
    induction j with
    | zero => intro _; simp [hDdef]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₀ - j = i₁ + 1 := ⟨i₀ - j - 1, by omega⟩
      have hi₁' : i₀ - (j + 1) = i₁ := by omega
      have hi₀' : (i₀ : ℝ) = i₁ + 1 + j := by exact_mod_cast (show i₀ = i₁ + 1 + j by omega)
      have hstep := thr_binPMF_succ r (show i₁ ≤ N by omega)
      rw [hi₁] at ih'
      rw [hi₁']
      have hjJ : ((j : ℝ) + 1) ≤ J := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      -- `x = 2(j + 1)/μ ≤ 1`
      set x : ℝ := 2 * (j + 1) / μ with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by rw [hx, div_le_one hμ0]; nlinarith
      have hxμ : x * μ = 2 * (j + 1) := by rw [hx]; field_simp
      have hNi : (0 : ℝ) < N - i₁ := by
        have : (i₁ : ℝ) + 1 ≤ N := by exact_mod_cast (show i₁ + 1 ≤ N by omega)
        linarith
      -- the ratio of the atoms at `i₁` and `i₁ + 1` is at least `1 - x`
      have hratio : (1 - x) * ((N - i₁) * r) ≤ (i₁ + 1) * (1 - r) := by
        have h1 : ((N : ℝ) - i₁) * r ≤ (μ + (j + 1)) * (1 - r) - (j + 1) * (1 - 2 * r) := by
          rw [hμ] at hmode ⊢
          nlinarith
        have h2 : μ * (1 - r) - (j + 1) * (1 - r) ≤ (i₁ + 1) * (1 - r) :=
          by nlinarith
        have h3 : ((N : ℝ) - i₁) * r ≤ μ * (1 - r) + (j + 1) * r := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hx1)
        have h5 : (1 - x) * (μ * (1 - r) + (j + 1) * r) =
            μ * (1 - r) + (j + 1) * r - (x * μ) * (1 - r) - x * ((j + 1) * r) := by ring
        rw [h5, hxμ] at h4
        have h6 : 0 ≤ x * ((j + 1) * r) := by positivity
        nlinarith
      have hle : (1 - x) * binPMF N r (i₁ + 1) ≤ binPMF N r i₁ := by
        have h1 := mul_le_mul_of_nonneg_left hratio (hnn (i₁ + 1))
        rw [hstep] at h1
        have h2 : (0 : ℝ) < (N - i₁) * r := mul_pos hNi hr0
        refine le_of_mul_le_mul_right ?_ h2
        linarith
      refine le_trans ?_ hle
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hx1))
      have h7 : (1 - ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) + 1) / μ) =
          1 - x - j * (j + 1) / μ := by
        rw [hx]; push_cast; ring
      rw [h7, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hD0.le
      have h8 : 0 ≤ x * (j * (j + 1) / μ) := by positivity
      nlinarith
  -- they are at least `D/2` and add up to at most `1`
  have hhalf : ∀ j ∈ range (J + 1), D / 2 ≤ binPMF N r (i₀ - j) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (mem_range.1 hj)
    refine le_trans ?_ (hdown j hjJ)
    have h1 : (j : ℝ) * (j + 1) / μ ≤ 1 / 2 := by
      have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [div_le_iff₀ hμ0]
      nlinarith
    nlinarith
  have hsum : ∑ j ∈ range (J + 1), binPMF N r (i₀ - j) ≤ 1 := by
    rw [← thr_sum_binPMF N r, ← sum_image (f := binPMF N r) (g := fun j => i₀ - j)
      (s := range (J + 1))]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hnn j
      intro j hj
      obtain ⟨j', _, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (by omega)
    · intro a ha b hb hab
      have h1 := mem_range.1 (mem_coe.1 ha)
      have h2 := mem_range.1 (mem_coe.1 hb)
      simp only at hab
      omega
  have h9 := (sum_le_sum hhalf).trans hsum
  rw [sum_const, card_range, nsmul_eq_mul] at h9
  push_cast at h9
  rw [le_div_iff₀ (by positivity)]
  linarith

end Anticoncentration

section Tilt

/-- The exponential tilt of a binomial law is a binomial law:
`P(Bin(N, x) = i) y^i = (1 - x + xy)^N P(Bin(N, xy/(1 - x + xy)) = i)`. -/
private theorem thr_binPMF_tilt {N i : ℕ} {x y : ℝ} (hw : 0 < 1 - x + x * y) (hi : i ≤ N) :
    binPMF N x i * y ^ i =
      (1 - x + x * y) ^ N * binPMF N (x * y / (1 - x + x * y)) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  set w := 1 - x + x * y with hwdef
  have h1 : 1 - x * y / w = (1 - x) / w := by
    rw [eq_div_iff hw.ne', sub_mul, div_mul_cancel₀ _ hw.ne', hwdef]; ring
  unfold binPMF
  rw [h1, Nat.add_sub_cancel_left, div_pow, div_pow, pow_add, mul_pow]
  field_simp

/-- `∑_{l = k}^M ρ^{l - k} ≤ 1/(1 - ρ)` for `0 < ρ < 1`. -/
private theorem thr_geom_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (M k : ℕ) :
    ∑ l ∈ range (M + 1), (if k ≤ l then ρ ^ (l - k) else 0) ≤ (1 - ρ)⁻¹ := by
  have hset : (range (M + 1)).filter (fun l => k ≤ l) = Ico k (M + 1) := by
    ext l; simp only [mem_filter, mem_range, mem_Ico]; tauto
  rw [← sum_filter, hset, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun i _ => pow_nonneg h0.le i

/-- **The Chernoff bound of Eq. (13), sharpened by the tilted law**: for `0 < q < p < 1`, if every
atom of `Bin(M, q̃)`, `q̃ = √(pq)/(1 - q + √(pq))`, is at most `D`, then
`T(M, p, q, 0) ≤ exp(-M (√p - √q)²) · D/(1 - √(q/p))`. With `e^t = √(p/q)`, `Φ = E e^{t(Z - W)}`
and `P̃` the tilted law, under which `W` and `Z` are independent binomial variables with the
parameters `√(pq)/(1 - p + √(pq))` and `q̃`,
`P(Z - W ≥ 0) = Φ ∑_{j ≥ 0} e^{-tj} P̃(Z - W = j)`, and `P̃(Z = k + j) ≤ D` for every value `k` of
`W`. -/
theorem thr_tailT_le {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) (M : ℕ) {D : ℝ}
    (hD : ∀ l ≤ M, binPMF M (√p * √q / (1 - q + √p * √q)) l ≤ D) :
    tailT M p q 0 ≤ exp (-(M * (√p - √q) ^ 2)) * (D * (1 - √q / √p)⁻¹) := by
  have hp0 : 0 < p := hq.trans hqp
  set a := √p with ha_def
  set b := √q with hb_def
  have ha : 0 < a := Real.sqrt_pos.2 hp0
  have hb : 0 < b := Real.sqrt_pos.2 hq
  have hba : b < a := Real.sqrt_lt_sqrt hq.le hqp
  have hpa : p = a ^ 2 := (Real.sq_sqrt hp0.le).symm
  have hqb : q = b ^ 2 := (Real.sq_sqrt hq.le).symm
  have hab : 0 < a * b := mul_pos ha hb
  set ρ := b / a with hρ
  have hρ0 : 0 < ρ := div_pos hb ha
  have hρ1 : ρ < 1 := (div_lt_one ha).2 hba
  have e1 : p * ρ = a * b := by rw [hρ, hpa]; field_simp
  have e2 : q * ρ⁻¹ = a * b := by rw [hρ, hqb, inv_div]; field_simp
  set w₁ := 1 - p + a * b with hw₁
  set w₂ := 1 - q + a * b with hw₂
  have hw₁0 : 0 < w₁ := by rw [hw₁]; linarith
  have hw₂0 : 0 < w₂ := by rw [hw₂]; linarith
  have hD0 : 0 ≤ D := by
    refine le_trans (l8_binPMF_nonneg (by positivity) ?_ 0) (hD 0 (Nat.zero_le M))
    rw [div_le_one hw₂0, hw₂]; linarith
  have hpt : ∀ k, 0 ≤ binPMF M (a * b / w₁) k := by
    refine l8_binPMF_nonneg (by positivity) ?_
    rw [div_le_one hw₁0, hw₁]; linarith
  -- the term of `W = k`, `Z = l`, for `k ≤ l`
  have hterm : ∀ k ∈ range (M + 1), ∀ l ∈ range (M + 1),
      (if (0 : ℝ) ≤ (l : ℝ) - k then binPMF M p k * binPMF M q l else 0) ≤
        (w₁ * w₂) ^ M * binPMF M (a * b / w₁) k * D * (if k ≤ l then ρ ^ (l - k) else 0) := by
    intro k hk l hl
    have hkM : k ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hlM : l ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hl)
    by_cases hkl : k ≤ l
    · have hkl' : (0 : ℝ) ≤ (l : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hkl)
      rw [ite_eq_left hkl', ite_eq_left hkl]
      have t1 := thr_binPMF_tilt (N := M) (i := k) (x := p) (y := ρ) (by rw [e1]; exact hw₁0) hkM
      have t2 := thr_binPMF_tilt (N := M) (i := l) (x := q) (y := ρ⁻¹) (by rw [e2]; exact hw₂0)
        hlM
      rw [e1, ← hw₁] at t1
      rw [e2, ← hw₂] at t2
      have hpow : ρ ^ k * ρ⁻¹ ^ l * ρ ^ (l - k) = 1 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
        rw [Nat.add_sub_cancel_left, mul_right_comm, ← pow_add, ← mul_pow,
          mul_inv_cancel₀ hρ0.ne', one_pow]
      calc binPMF M p k * binPMF M q l
          = (binPMF M p k * ρ ^ k) * (binPMF M q l * ρ⁻¹ ^ l) * ρ ^ (l - k) := by
            linear_combination (-(binPMF M p k * binPMF M q l)) * hpow
        _ = (w₁ * w₂) ^ M * binPMF M (a * b / w₁) k * binPMF M (a * b / w₂) l * ρ ^ (l - k) := by
            rw [t1, t2, mul_pow]; ring
        _ ≤ (w₁ * w₂) ^ M * binPMF M (a * b / w₁) k * D * ρ ^ (l - k) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le _)
            exact mul_le_mul_of_nonneg_left (hD l hlM) (mul_nonneg (by positivity) (hpt k))
    · have hkl' : ¬ (0 : ℝ) ≤ (l : ℝ) - k := by
        rw [sub_nonneg]; exact_mod_cast hkl
      rw [ite_eq_right hkl', ite_eq_right hkl, mul_zero]
  have hG0 : 0 < (1 - ρ)⁻¹ := inv_pos.2 (by linarith)
  -- `Φ ≤ exp(-M (√p - √q)²)`, as in Eq. (13)
  have hprod : w₁ * w₂ = 1 - (a - b) ^ 2 - a * b * (a - b) ^ 2 := by
    rw [hw₁, hw₂, hpa, hqb]; ring
  have hΦ : (w₁ * w₂) ^ M ≤ exp (-(M * (a - b) ^ 2)) := by
    calc (w₁ * w₂) ^ M ≤ exp (-(a - b) ^ 2) ^ M := by
          refine pow_le_pow_left₀ (by positivity) ?_ M
          rw [hprod]
          nlinarith [Real.add_one_le_exp (-(a - b) ^ 2), mul_nonneg hab.le (sq_nonneg (a - b))]
      _ = exp (-(M * (a - b) ^ 2)) := by rw [← Real.exp_natCast_mul]; ring_nf
  calc tailT M p q 0
      ≤ ∑ k ∈ range (M + 1), ∑ l ∈ range (M + 1),
          (w₁ * w₂) ^ M * binPMF M (a * b / w₁) k * D * (if k ≤ l then ρ ^ (l - k) else 0) := by
        unfold tailT tailTgen
        exact sum_le_sum fun k hk => sum_le_sum fun l hl => hterm k hk l hl
    _ ≤ ∑ k ∈ range (M + 1), (w₁ * w₂) ^ M * binPMF M (a * b / w₁) k * D * (1 - ρ)⁻¹ := by
        refine sum_le_sum fun k _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (thr_geom_le hρ0 hρ1 M k)
          (mul_nonneg (mul_nonneg (by positivity) (hpt k)) hD0)
    _ = (w₁ * w₂) ^ M * (D * (1 - ρ)⁻¹) := by
        rw [← sum_mul, ← sum_mul, ← mul_sum, thr_sum_binPMF]; ring
    _ ≤ exp (-(M * (a - b) ^ 2)) * (D * (1 - ρ)⁻¹) :=
        mul_le_mul_of_nonneg_right hΦ (mul_nonneg hD0 hG0.le)

end Tilt

section Terms

/-- The bound of Eq. (13) times `C(n/2, k)²` at `f(α, β) = 1`, uniformly in `n` large: for
`1 ≤ k ≤ n/4`, `C(n/2, k)² exp(-(log n / n) 4k(n/2 - k)) ≤ exp[-(2/3) k (log 2k - 3)]`, from
`C(n, k) ≤ (ne/k)^k` and `log 2k - (2k/n) log n ≥ (1/3) log 2k`. -/
theorem thr_choose_sq_mul_exp_le :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 4 * k ≤ 2 * m →
      (m.choose k : ℝ) ^ 2 * exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ))) ≤
        exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
  filter_upwards [ub_tendsto_two_mul.eventually log_two_mul_sub_ge] with m hlog k hk1 hk4
  have hkm : k ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hx : 0 < (m : ℝ) * exp 1 / k := by positivity
  have h13 := hlog k hk1 hk4
  push_cast at h13
  -- `C(n/2, k)² ≤ (ne/(2k))^{2k} = exp(2k(log n - log 2k + 1))`
  have e1 : ((m * exp 1 / k : ℝ) ^ k) ^ 2 = exp (2 * k * (log (2 * m) - log (2 * k) + 1)) := by
    rw [← exp_log hx, ← exp_natCast_mul, ← exp_natCast_mul]
    congr 1
    rw [log_div (by positivity) hkR.ne', log_mul hmR.ne' (exp_pos 1).ne', log_exp,
      log_mul two_ne_zero hmR.ne', log_mul two_ne_zero hkR.ne']
    push_cast
    ring
  calc (m.choose k : ℝ) ^ 2 * exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ)))
      ≤ ((m * exp 1 / k : ℝ) ^ k) ^ 2 *
          exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.choose_le_mul_exp_div_pow m k) 2) (exp_pos _).le
    _ = exp (2 * k * (1 - (log (2 * k) - 2 * k / (2 * m) * log (2 * m)))) := by
        rw [e1, ← exp_add]
        congr 1
        rw [Nat.cast_sub hkm]
        field_simp
        ring
    _ ≤ exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
        apply exp_le_exp.2
        have := mul_le_mul_of_nonneg_left h13 (by positivity : (0 : ℝ) ≤ 2 * k)
        nlinarith

/-- For fixed `k ≥ 1` and `J`, and `n` large, every atom of the tilted law `Bin(M, q̃)` of
`thr_tailT_le`, with `M = 2k(n/2 - k)`, is at most `2/(J + 1)`: `q̃ ≤ 1/2`, and `M q̃` is at least
`(√(αβ)/4) log n`. -/
private theorem thr_tilted_atom_le {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {k : ℕ} (hk : 1 ≤ k)
    (J : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ l ≤ 2 * k * (m - k),
      binPMF (2 * k * (m - k)) (√(edgeProb α (2 * m)) * √(edgeProb β (2 * m)) /
        (1 - edgeProb β (2 * m) + √(edgeProb α (2 * m)) * √(edgeProb β (2 * m)))) l ≤
          2 / (J + 1) := by
  have hα : 0 < α := hβ.trans hβα
  have hs : 0 < √α * √β := mul_pos (Real.sqrt_pos.2 hα) (Real.sqrt_pos.2 hβ)
  have h0 : Tendsto (fun n : ℕ => α * (log n / n)) atTop (𝓝 0) := by
    simpa using ub_tendsto_log_div.const_mul α
  have hL : Tendsto (fun m : ℕ => log ((2 * m : ℕ) : ℝ)) atTop atTop :=
    l8_tendsto_log_nat.comp ub_tendsto_two_mul
  filter_upwards [ub_tendsto_two_mul.eventually (h0.eventually (gt_mem_nhds one_half_pos)),
    ub_tendsto_two_mul.eventually (edgeProb_eventually_eq α),
    ub_tendsto_two_mul.eventually (edgeProb_eventually_eq β),
    hL.eventually_ge_atTop (8 * (J * (J + 1)) / (√α * √β)), hL.eventually_gt_atTop 0,
    eventually_ge_atTop (2 * k)] with m hhalf hpα hpβ hbig hLpos hmk
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [hpα, hpβ]
  set L := log ((2 * m : ℕ) : ℝ) with hLdef
  set c := L / ((2 * m : ℕ) : ℝ) with hc
  have h2m : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  have hc0 : 0 < c := div_pos hLpos (by rw [h2m]; positivity)
  rw [mul_div_assoc α, mul_div_assoc β, ← hc]
  have hsq : √(α * c) * √(β * c) = √α * √β * c := by
    rw [Real.sqrt_mul hα.le, Real.sqrt_mul hβ.le]
    have := Real.mul_self_sqrt hc0.le
    linear_combination (√α * √β) * this
  rw [hsq]
  set s := √α * √β * c with hsdef
  have hs0 : 0 < s := mul_pos hs hc0
  -- `s ≤ α c ≤ 1/2` and `β c ≤ α c`
  have hββ : β * c ≤ α * c := mul_le_mul_of_nonneg_right hβα.le hc0.le
  have hsα : s ≤ α * c := by
    refine mul_le_mul_of_nonneg_right ?_ hc0.le
    calc √α * √β ≤ √α * √α :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβα.le) (Real.sqrt_nonneg α)
      _ = α := Real.mul_self_sqrt hα.le
  have hβc : 0 < β * c := mul_pos hβ hc0
  have hw : 0 < 1 - β * c + s := by linarith
  refine thr_binPMF_le (div_pos hs0 hw) ?_ J ?_
  · rw [div_le_iff₀ hw]; linarith
  · -- `M q̃ ≥ m s / 2 = (√(αβ)/4) log n`
    have hq2 : s / 2 ≤ s / (1 - β * c + s) :=
      div_le_div_of_nonneg_left hs0.le hw (by linarith)
    have hM : (m : ℝ) ≤ (2 * k * (m - k) : ℕ) := by
      have h1 : m ≤ 2 * (m - k) := by omega
      have h2 : 2 * (m - k) ≤ 2 * k * (m - k) := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast h1.trans h2
    have hms : (m : ℝ) * (s / 2) = √α * √β * L / 4 := by
      rw [hsdef, hc, h2m]; field_simp; ring
    rw [div_le_iff₀ hs] at hbig
    calc 2 * (J * (J + 1) : ℝ) ≤ √α * √β * L / 4 := by linarith
      _ = m * (s / 2) := hms.symm
      _ ≤ ((2 * k * (m - k) : ℕ) + 1) * (s / (1 - β * c + s)) :=
          mul_le_mul (by linarith) hq2 (by positivity) (by positivity)

/-- At `f(α, β) = 1`, for each fixed `k ≥ 1`, the `k`-th term `C(n/2, k)² P_n^{(k)}` of the union
bound (12) tends to `0`. -/
theorem thr_term_tendsto {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (h : thresholdF α β = 1) {k : ℕ}
    (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ => (m.choose k : ℝ) ^ 2 *
      tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0) atTop (𝓝 0) := by
  have hα : 0 < α := hβ.trans hβα
  set E := exp (-(2 / 3) * k * (log (2 * k) - 3)) with hE
  set G := (1 - √β / √α)⁻¹ with hG
  have hG0 : 0 < G := by
    refine inv_pos.2 (sub_pos.2 ?_)
    rw [div_lt_one (Real.sqrt_pos.2 hα)]
    exact Real.sqrt_lt_sqrt hβ.le hβα
  have hlim : Tendsto (fun J : ℕ => E * (2 / ((J : ℝ) + 1) * G)) atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (E * 2 * G))
    rw [mul_zero] at h1
    refine h1.congr fun J => ?_
    ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine Eventually.of_forall fun m => ha.trans_le ?_
    exact mul_nonneg (by positivity) (ub_tailT_nonneg (edgeProb_mem_Icc hα.le _)
      (edgeProb_mem_Icc hβ.le _) _ _)
  · obtain ⟨J, hJ⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
    filter_upwards [thr_tilted_atom_le hβ hβα hk J, thr_choose_sq_mul_exp_le,
      ub_tendsto_two_mul.eventually (ub_edgeProb_eventually hβ hβα),
      ub_tendsto_two_mul.eventually (edgeProb_eventually_eq α),
      ub_tendsto_two_mul.eventually (edgeProb_eventually_eq β), eventually_ge_atTop (2 * k)]
      with m hatom hC hpq hpα hpβ hmk
    refine lt_of_le_of_lt ?_ hJ
    obtain ⟨hq, hqp, hp⟩ := hpq
    have hkm : k ≤ m := by omega
    have hT := thr_tailT_le hq hqp hp (2 * k * (m - k)) hatom
    have hc0 := l8_logdiv_nonneg m
    have hcpos : 0 < log (2 * (m : ℝ)) / (2 * m) := by
      refine hc0.lt_of_ne fun h0 => ?_
      rw [hpβ, mul_div_assoc] at hq
      push_cast at hq
      rw [← h0, mul_zero] at hq
      exact lt_irrefl _ hq
    have hpα' : edgeProb α (2 * m) = α * (log (2 * (m : ℝ)) / (2 * m)) := by
      rw [hpα, mul_div_assoc]; push_cast; rfl
    have hpβ' : edgeProb β (2 * m) = β * (log (2 * (m : ℝ)) / (2 * m)) := by
      rw [hpβ, mul_div_assoc]; push_cast; rfl
    -- `√(q/p) = √(β/α)`
    have hratio : √(edgeProb β (2 * m)) / √(edgeProb α (2 * m)) = √β / √α := by
      rw [hpα', hpβ', Real.sqrt_mul hα.le, Real.sqrt_mul hβ.le,
        mul_div_mul_right _ _ (Real.sqrt_pos.2 hcpos).ne']
    -- the exponent is that of Eq. (13)
    have hexp : -(((2 * k * (m - k) : ℕ) : ℝ) *
        (√(edgeProb α (2 * m)) - √(edgeProb β (2 * m))) ^ 2) =
          -(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ)) := by
      rw [hpα', hpβ', l8_sqrt_sub_sq hβ.le hβα.le hc0, h]
      push_cast
      ring
    rw [hexp, hratio, ← hG] at hT
    have hR : 0 ≤ 2 / ((J : ℝ) + 1) * G := by positivity
    calc (m.choose k : ℝ) ^ 2 *
          tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0
        ≤ (m.choose k : ℝ) ^ 2 *
            (exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ))) *
              (2 / ((J : ℝ) + 1) * G)) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = (m.choose k : ℝ) ^ 2 *
            exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ))) *
              (2 / ((J : ℝ) + 1) * G) := by ring
      _ ≤ E * (2 / ((J : ℝ) + 1) * G) :=
          mul_le_mul_of_nonneg_right (hC k hk (by omega)) hR

end Terms

/-- **Recovery at the threshold** (Section III) given the standard labelling: for `α > β > 0` with
`f(α, β) = 1`, `P(F) → 0`. The paper states it without proof; the argument is Section VI's union
bound with the Chernoff bound sharpened by the anticoncentration of the tilted law. The terms of
the union bound (12) are at most `exp[-(2/3) k (log 2k - 3)]`, summable in `k`, and each tends to
`0`, so that their sum tends to `0` by dominated convergence. -/
theorem thr_recovery_std {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (h : thresholdF α β = 1) :
    Tendsto (fun m => stdProb α β m (EventF α β m)) atTop (𝓝 0) := by
  have hα : 0 < α := hβ.trans hβα
  set a : ℕ → ℕ → ℝ := fun m k => (m.choose k : ℝ) ^ 2 *
    tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 with ha
  have ha0 : ∀ m k, 0 ≤ a m k := fun m k =>
    mul_nonneg (by positivity) (ub_tailT_nonneg (edgeProb_mem_Icc hα.le _)
      (edgeProb_mem_Icc hβ.le _) _ _)
  set t : ℕ → ℕ → ℝ := fun m k => if k ∈ Icc 1 (2 * m / 4) then a m k else 0 with ht
  have hsum : Summable fun k : ℕ => exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
    refine Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat ?_
    filter_upwards [eventually_ge_atTop 365] with k hk
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact ub_exp_term_le hk
  have hterm : ∀ k, Tendsto (fun m => t m k) atTop (𝓝 0) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ht]
    · refine squeeze_zero (fun m => ?_) (fun m => ?_) (thr_term_tendsto hβ hβα h hk)
      · simp only [ht]; split_ifs
        · exact ha0 m k
        · exact le_rfl
      · simp only [ht]; split_ifs
        · exact le_rfl
        · exact ha0 m k
  have hbound : ∀ᶠ m in atTop, ∀ k, ‖t m k‖ ≤ exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
    filter_upwards [thr_choose_sq_mul_exp_le,
      ub_tendsto_two_mul.eventually (ub_edgeProb_eventually hβ hβα),
      ub_tendsto_two_mul.eventually (edgeProb_eventually_eq α)] with m hC hpq hpα k
    simp only [ht]
    split_ifs with hk
    · obtain ⟨hk1, hk4⟩ := mem_Icc.1 hk
      rw [Real.norm_eq_abs, abs_of_nonneg (ha0 m k)]
      have hp' : α * log (2 * m) / (2 * m) ≤ 1 := by
        have h1 := hpq.2.2.le
        rw [hpα] at h1
        push_cast at h1
        exact h1
      have h13 := eq13 hβ.le hβα.le m k (by omega) hp'
      rw [h, mul_one] at h13
      exact (mul_le_mul_of_nonneg_left h13 (by positivity)).trans (hC k hk1 (by omega))
    · rw [norm_zero]; exact (exp_pos _).le
  have hlim := tendsto_tsum_of_dominated_convergence hsum hterm hbound
  rw [tsum_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun m => condProb_nonneg
    (edgeProb_mem_Icc hα.le (2 * m)) (edgeProb_mem_Icc hβ.le (2 * m)) _ _) ?_ hlim
  filter_upwards [ub_tendsto_two_mul.eventually (ub_edgeProb_eventually hβ hβα)] with m hpq
  obtain ⟨hq, hqp, hp⟩ := hpq
  refine (eq12 m hq hqp hp).trans (le_of_eq ?_)
  rw [tsum_eq_sum (s := Icc 1 (2 * m / 4)) fun k hk => by simp only [ht]; rw [ite_eq_right hk]]
  exact sum_congr rfl fun k hk => by simp only [ht]; rw [ite_eq_left hk]

section Relabel

variable {n : ℕ}

/-- Relabelling preserves balance. -/
private theorem thr_comp_symm_mem_balanced (ς : Equiv.Perm (Fin n)) {τ : Fin n → Bool} :
    τ ∘ ς.symm ∈ balancedLabellings n ↔ τ ∈ balancedLabellings n := by
  classical
  simp only [balancedLabellings, mem_filter, mem_univ, true_and, Function.comp_apply]
  have : #{v | τ (ς.symm v) = true} = #{v | τ v = true} := by
    refine Finset.card_bij' (fun v _ => ς.symm v) (fun v _ => ς v) ?_ ?_ ?_ ?_ <;> simp
  rw [this]

/-- Maximum likelihood fails on a relabelled graph exactly when it fails on the graph. -/
private theorem thr_mlFails_perm (p q : ℝ) (ς : Equiv.Perm (Fin n)) (σ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    MLFails p q (σ ∘ ς.symm) (G.map ς.toEmbedding) ↔ MLFails p q σ G := by
  constructor
  · rintro ⟨τ, hτ, hne, hle⟩
    refine ⟨τ ∘ ς, ?_, ?_, ?_⟩
    · rw [← thr_comp_symm_mem_balanced ς]
      simpa [Function.comp_assoc] using hτ
    · rintro (h | h)
      · apply hne; left; rw [← h]; funext v; simp
      · apply hne; right; funext v; have := congrFun h (ς.symm v); simpa using this
    · have h1 := graphProb_perm p q σ ς G
      have h2 := graphProb_perm p q (τ ∘ ς) ς G
      have e : (τ ∘ ς) ∘ ς.symm = τ := by funext v; simp
      rw [e] at h2
      rw [← h1, ← h2]; exact hle
  · rintro ⟨τ, hτ, hne, hle⟩
    refine ⟨τ ∘ ς.symm, (thr_comp_symm_mem_balanced ς).2 hτ, ?_, ?_⟩
    · rintro (h | h)
      · apply hne; left; funext v; have := congrFun h (ς v); simpa using this
      · apply hne; right; funext v; have := congrFun h (ς v); simpa using this
    · rw [graphProb_perm, graphProb_perm]; exact hle

end Relabel

/-- "For `α, β > 0`, recovery is still possible at the threshold" (Section III): for `α > β > 0`
with `f(α, β) = 1`, maximum likelihood recovers the communities with high probability. The paper
states it without proof; the argument is Section VI's union bound with the Chernoff bound
sharpened by the anticoncentration of the tilted law (`thr_recovery_std`). -/
theorem thr_recovery {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (h : thresholdF α β = 1) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 0) := by
  refine (thr_recovery_std hβ hβα h).congr fun m => ?_
  exact (sbmProb_eq_condProb_std m _ _ _ fun ς σ G => thr_mlFails_perm _ _ ς σ G).symm

end Abbe2016
