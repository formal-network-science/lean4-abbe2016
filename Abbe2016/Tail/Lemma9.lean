module

public import Abbe2016.Tail.Lemma8
public import Abbe2016.External.MitzenmacherUpfal2005.Chernoff

/-! # Lemma 9: the probability that a vertex is mislabelled after the local improvement

The probability of Eq. (23) for four independent binomial sums, `P(Z + W ≥ W' + Z')`
(`tail4`), with the lengths of the paper: `(1 - δ) n/2` and `δ n/2` on the left,
`(1 - δ) n/2 - 2Cn/log n` and `δ n/2 - 2Cn/log n` on the right, where `δ = δ(C)`. The lengths on
the left are rounded so that they add up to `n/2`, `⌈(1 - δ) n/2⌉` and `⌊δ n/2⌋`, and those on the
right down.

As printed, Lemma 9 bounds this probability by `n^{-(g(α, β, δ) + o(1))} + n^{-(1 + Ω(1))}` with
the `g` of Eq. (28), an exponent near `2 f(α, β)`. Its proof and its use in Eq. (24) give the
exponent `g(α, β, -γδ)` with the `g` of the proof of Theorem 4 (`gFun4`), near `f(α, β)`, which is
the order of the probability for `δ` small: the printed exponent is a misprint.
`γ = 1/(δ √(log(1/δ)))`, so `γδ = 1/√(log(1/δ))`. The bound holds for `δ` small enough (the last
step of the proof).

The proof follows Eqs. (56)-(60). Eq. (56) (`l9_eq56`) splits the event at `γδ log n`. The number of
terms of the second sum is at most `2δn`, and the multiplicative Chernoff bound
(`binExp_tail_le_of_le`) with the choice of `γ` (`l9_small`) gives `n^{-(1 + Ω(1))}`. The first sum
is `T(n/2, p, q, ·)` at the negative offset `-γδ log n`; the argument of Lemma 8 bounds it by the
dominant term `T*` at that offset (`l9_eq60`), which Eq. (29) bounds by `n^{-g}` (`l9_tailT_le`). In
the normalisation of Lemma 7 the last argument of `T*` in Eq. (60) is `ε = -2γδ`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `P(∑_{i ≤ a} Z_i + ∑_{i ≤ b} W_i ≥ ∑_{i ≤ c} W'_i + ∑_{i ≤ d} Z'_i)` with independent
`W_i, W'_i ∼ Bernoulli(p)` and `Z_i, Z'_i ∼ Bernoulli(q)`, as a sum over the values of the four
binomial sums. -/
noncomputable def tail4 (a b c d : ℕ) (p q : ℝ) : ℝ :=
  ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), ∑ l ∈ range (d + 1),
    if k + l ≤ i + j then binPMF a q i * binPMF b p j * binPMF c p k * binPMF d q l else 0

/-- `γ = 1/(δ √(log(1/δ)))`, the constant of the proof of Theorem 4. -/
noncomputable def gammaC (δ : ℝ) : ℝ := 1 / (δ * √(log (1 / δ)))

/-! ### The split (56) -/

/-- `tail4` as an iterated expectation. -/
theorem tail4_eq_binExp (a b c d : ℕ) (p q : ℝ) :
    tail4 a b c d p q = binExp a q (fun i => binExp b p (fun j => binExp c p (fun k => binExp d q
      (fun l => if k + l ≤ i + j then 1 else 0)))) := by
  unfold tail4 binExp
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- **Eq. (56)** (`sumoftwoterms`): for `a, c ≤ m` and every `x`,
`P(∑_{i ≤ a} Z_i + ∑_{i ≤ b} W_i ≥ ∑_{i ≤ c} W'_i + ∑_{i ≤ d} Z'_i) ≤
P(∑_{i ≤ m} Z_i - ∑_{i ≤ m} W'_i ≥ -x) + P(∑_{i ≤ b} W_i + ∑_{c < i ≤ m} W'_i ≥ x)`.
The paper's three steps: the `Z'_i` are dropped and the first sum is extended to `m` terms; the
sum of the `W'_i` over `i ≤ c` is the one over `i ≤ m` minus the one over `c < i ≤ m`; and
`A + B ≥ 0` implies `A ≥ -x` or `B ≥ x`. -/
theorem l9_eq56 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {a c m : ℕ} (b d : ℕ) (ha : a ≤ m) (hc : c ≤ m) (x : ℝ) :
    tail4 a b c d p q ≤ tailT m p q (-x) +
      binExp (b + (m - c)) p (fun k => if x ≤ (k : ℝ) then 1 else 0) := by
  -- the `Z'_i` are dropped
  have h1 : tail4 a b c d p q ≤
      binExp a q (fun i => binExp b p (fun j =>
        binExp c p (fun k => if k ≤ i + j then 1 else 0))) := by
    rw [tail4_eq_binExp]
    refine binExp_mono hq fun i => binExp_mono hp fun j => binExp_mono hp fun k => ?_
    calc binExp d q (fun l => if k + l ≤ i + j then 1 else 0)
        ≤ binExp d q (fun _ => if k ≤ i + j then 1 else 0) := by
          refine binExp_mono hq fun l => ?_
          split_ifs with h h'
          · exact le_rfl
          · omega
          · exact zero_le_one
          · exact le_rfl
      _ = _ := binExp_const _ _ _
  -- the first sum is extended to `m` terms
  have h2 : binExp a q (fun i => binExp b p (fun j => binExp c p (fun k =>
        if k ≤ i + j then 1 else 0))) ≤
      binExp m q (fun i => binExp b p (fun j =>
        binExp c p (fun k => if k ≤ i + j then 1 else 0))) := by
    refine binExp_le_of_le hq
      (fun i i' hii => binExp_mono hp fun j => binExp_mono hp fun k => ?_) ha
    split_ifs with h h'
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  -- the `W'_i` with `c < i ≤ m` are added on both sides, and `A + B ≥ 0` is split
  have h3 : binExp m q (fun i => binExp b p (fun j => binExp c p (fun k =>
        if k ≤ i + j then 1 else 0))) ≤
      binExp m q (fun i => binExp b p (fun j => binExp c p (fun k => binExp (m - c) p (fun k' =>
        (if -x ≤ (i : ℝ) - ((k + k' : ℕ) : ℝ) then 1 else 0) +
          (if x ≤ ((j + k' : ℕ) : ℝ) then 1 else 0))))) := by
    refine binExp_mono hq fun i => binExp_mono hp fun j => binExp_mono hp fun k => ?_
    calc (if k ≤ i + j then (1 : ℝ) else 0)
        = binExp (m - c) p (fun _ => if k ≤ i + j then 1 else 0) := (binExp_const _ _ _).symm
      _ ≤ _ := by
          refine binExp_mono hp fun k' => ?_
          by_cases h : k ≤ i + j
          · rw [ite_eq_left h]
            have h' : (k : ℝ) ≤ i + j := by exact_mod_cast h
            by_cases hx : x ≤ ((j + k' : ℕ) : ℝ)
            · rw [ite_eq_left hx]
              split_ifs <;> norm_num
            · rw [ite_eq_left (show -x ≤ (i : ℝ) - ((k + k' : ℕ) : ℝ) by
                push_cast at hx ⊢; linarith), ite_eq_right hx, add_zero]
          · rw [ite_eq_right h]
            split_ifs <;> norm_num
  refine h1.trans (h2.trans (h3.trans (le_of_eq ?_)))
  have hcm : c + (m - c) = m := by omega
  simp only [binExp_add, binExp_const]
  congr 1
  · rw [tailT, tailTgen_eq_binExp]
    congr 1
    funext i
    have h := binExp_add_index c p (m - c) (fun k => if -x ≤ (i : ℝ) - (k : ℝ) then 1 else 0)
    rw [hcm] at h
    exact h.symm
  · exact (binExp_add_index b p (m - c) (fun k => if x ≤ (k : ℝ) then 1 else 0)).symm

/-! ### The second term of (56): the multiplicative Chernoff bound -/

/-- The choice of `δ₀` in Lemma 9: for `δ` small enough, with `s = √(log(1/δ))`, so that
`γδ = 1/s` and `log γ = s² - log s`: `0 < γδ < (α - β)/2`, `γ > 2α`, and the exponent
`γδ (log(γ/(2α)) - 1) = s - (log s + log(2α) + 1)/s` of the Chernoff bound is at least `2`. -/
private theorem l9_small {α β : ℝ} (hα : 0 < α) (hβα : β < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, δ < 1 ∧ 0 < gammaC δ * δ ∧
      gammaC δ * δ < (α - β) / 2 ∧ 1 < gammaC δ / (2 * α) ∧
      2 ≤ gammaC δ * δ * (log (gammaC δ / (2 * α)) - 1) := by
  set c₀ := |log (2 * α)| + 1 with hc₀
  set S := 3 + c₀ + 2 / (α - β) with hS
  have hαβ : 0 < α - β := by linarith
  have hc₀1 : 1 ≤ c₀ := by rw [hc₀]; linarith [abs_nonneg (log (2 * α))]
  have hdiv : 0 < 2 / (α - β) := by positivity
  have hS0 : 0 < S := by positivity
  refine ⟨exp (-S ^ 2), exp_pos _, fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδS⟩ := hδ
  have hlog : S ^ 2 < log (1 / δ) := by
    rw [one_div, log_inv]
    have := log_lt_log hδ0 hδS
    rw [log_exp] at this
    linarith
  set s := √(log (1 / δ)) with hs
  have hSs : S < s := Real.lt_sqrt_of_sq_lt hlog
  have hs0 : 0 < s := hS0.trans hSs
  have hs2 : s ^ 2 = log (1 / δ) := Real.sq_sqrt ((sq_nonneg S).trans hlog.le)
  have hθ : gammaC δ * δ = 1 / s := by
    unfold gammaC; rw [← hs]; field_simp
  have hγ0 : 0 < gammaC δ := by unfold gammaC; rw [← hs]; positivity
  have hlogγ : log (gammaC δ) = s ^ 2 - log s := by
    unfold gammaC
    rw [← hs, show 1 / (δ * s) = 1 / δ / s by field_simp, log_div (by positivity) hs0.ne', hs2]
  have hlogs : log s ≤ s := by linarith [log_le_sub_one_of_pos hs0]
  have hlog2 : log (gammaC δ / (2 * α)) = s ^ 2 - log s - log (2 * α) := by
    rw [log_div hγ0.ne' (by positivity), hlogγ]
  -- `log(γ/(2α)) - 1 ≥ s² - s - c₀ ≥ 2 s`
  have hexp : 2 * s ≤ log (gammaC δ / (2 * α)) - 1 := by
    rw [hlog2]
    have h1 : log (2 * α) + 1 ≤ c₀ := by rw [hc₀]; linarith [le_abs_self (log (2 * α))]
    have h2 : 3 + c₀ ≤ s := by linarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hδS.trans_le ?_
    rw [exp_le_one_iff]
    nlinarith [sq_nonneg S]
  · rw [hθ]; positivity
  · rw [hθ, div_lt_div_iff₀ hs0 two_pos]
    have h1 : 2 / (α - β) < s := by linarith
    rw [div_lt_iff₀ hαβ] at h1
    linarith
  · by_contra h
    push Not at h
    have := log_nonpos (by positivity) h
    linarith
  · rw [hθ, one_div, ← div_eq_inv_mul, le_div_iff₀ hs0]
    exact hexp

/-! ### The first term of (56): the adaptation of Lemma 8 -/

/-- `P(X = k) ≤ P(X = k + 1)` for `k + 1 ≤ (N + 1) r`, `X ∼ Bin(N, r)`. -/
private theorem l9_binPMF_le_succ {N k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hk : (k : ℝ) + 1 ≤ (N + 1) * r) : binPMF N r k ≤ binPMF N r (k + 1) := by
  have h1r : 0 < 1 - r := by linarith
  have hpos : 0 < ((k : ℝ) + 1) * (1 - r) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [binPMF_succ_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (binPMF_nonneg ⟨hr0, hr1.le⟩ k)

/-- `P(X = k + 1) ≤ P(X = k)` for `(N + 1) r ≤ k + 1`, `X ∼ Bin(N, r)`. -/
private theorem l9_binPMF_succ_le {N k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hk : (N + 1) * r ≤ (k : ℝ) + 1) : binPMF N r (k + 1) ≤ binPMF N r k := by
  have h1r : 0 < 1 - r := by linarith
  have hpos : 0 < ((k : ℝ) + 1) * (1 - r) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [binPMF_succ_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (binPMF_nonneg ⟨hr0, hr1.le⟩ k)

/-- The dominant-term bound at a negative offset: for `0 ≤ D ≤ (m + 1)(p - q)` and
`k ≤ l + D`, `P(W = k) P(Z = l) ≤ T*(m, p, q, -D)`. If `k < l + D`, one of two moves towards the
line `k = l + D` does not decrease the term: `k` to `k + 1` when `k + 1 ≤ (m + 1) p`, and `l` to
`l - 1` otherwise, since then `l ≥ k + 1 - D > (m + 1) q`. -/
private theorem l9_term_le_dominantT {m : ℕ} {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p < 1)
    {D : ℕ} (hD : (D : ℝ) ≤ (m + 1) * (p - q)) : ∀ e k l : ℕ, k + e = l + D →
      binPMF m p k * binPMF m q l ≤ dominantT m p q (-(D : ℤ)) := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have hq1 : q < 1 := hqp.trans_lt hp
  intro e
  induction e with
  | zero =>
    intro k l h
    by_cases hk : k ≤ m
    · unfold dominantT
      refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_range.2 (Nat.lt_succ_of_le hk)))
      rw [ite_eq_left (by omega : 0 ≤ (k : ℤ) + -(D : ℤ)),
        show ((k : ℤ) + -(D : ℤ)).toNat = l by omega]
      rfl
    · rw [binPMF_of_lt (by omega : m < k), zero_mul]
      exact dominantT_nonneg ⟨hp0, hp.le⟩ ⟨hq, hq1.le⟩ _
  | succ e ih =>
    intro k l h
    by_cases hk : (k : ℝ) + 1 ≤ (m + 1) * p
    · exact (mul_le_mul_of_nonneg_right (l9_binPMF_le_succ hp0 hp hk)
        (binPMF_nonneg ⟨hq, hq1.le⟩ l)).trans (ih (k + 1) l (by omega))
    · push Not at hk
      have hl : ((m : ℝ) + 1) * q < l := by
        have h1 : (k : ℝ) + 1 ≤ l + D := by exact_mod_cast (by omega : k + 1 ≤ l + D)
        nlinarith
      have hl0 : 0 < l := by
        have : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
        exact_mod_cast this
      obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0.ne'
      push_cast at hl
      exact (mul_le_mul_of_nonneg_left (l9_binPMF_succ_le hq hq1 hl.le)
        (binPMF_nonneg ⟨hp0, hp.le⟩ k)).trans (ih k l' (by omega))

/-- **Eq. (60)**, with the factors that the steps of Eq. (52) give at the offset `-D`: for
`0 ≤ D ≤ (m + 1)(p - q)` and an integer `M`,
`P(-D ≤ Z - W ≤ M) ≤ (M + D + 1)² T*(m, p, q, -D) + (M + D + 1) P(W ≥ M)`. The terms with `W < M`
are at most `T*` (`l9_term_le_dominantT`), and those with `W ≥ M` are at most `P(W = k)`; each
value `k` of `W` has at most `M + D + 1` terms. -/
private theorem l9_eq60 {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p < 1) {m D : ℕ}
    (hD : (D : ℝ) ≤ (m + 1) * (p - q)) (M : ℕ) :
    tailT m p q (-(D : ℝ)) - tailT m p q (M + 1) ≤
      ((M : ℝ) + D + 1) ^ 2 * dominantT m p q (-(D : ℤ)) +
        ((M : ℝ) + D + 1) * ∑ k ∈ Icc M m, binPMF m p k := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have hq1 : q ≤ 1 := hqp.trans hp.le
  set T := dominantT m p q (-(D : ℤ)) with hT
  have hT0 : 0 ≤ T := dominantT_nonneg ⟨hp0, hp.le⟩ ⟨hq, hq1⟩ _
  have ha : ∀ k, 0 ≤ binPMF m p k := binPMF_nonneg ⟨hp0, hp.le⟩
  have hb : ∀ l, 0 ≤ binPMF m q l := binPMF_nonneg ⟨hq, hq1⟩
  have hb1 : ∀ l ∈ range (m + 1), binPMF m q l ≤ 1 := fun l hl => by
    rw [← sum_binPMF m q]
    exact single_le_sum (f := fun l => binPMF m q l) (fun l _ => hb l) hl
  -- the difference is the sum over the pairs with `k ≤ l + D` and `l ≤ k + M`
  have hdiff : tailT m p q (-(D : ℝ)) - tailT m p q (M + 1) =
      ∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1),
        if k ≤ l + D ∧ l ≤ k + M then binPMF m p k * binPMF m q l else 0 := by
    unfold tailT tailTgen
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    have c1 : -(D : ℝ) ≤ (l : ℝ) - k ↔ k ≤ l + D := by
      rw [neg_le_sub_iff_le_add]; norm_cast
    have c2 : ((M : ℝ) + 1) ≤ (l : ℝ) - k ↔ k + M + 1 ≤ l := by
      rw [le_sub_iff_add_le]; norm_cast; omega
    by_cases h1 : k ≤ l + D
    · by_cases h2 : l ≤ k + M
      · rw [ite_eq_left (c1.2 h1), ite_eq_right (fun h => by have := c2.1 h; omega),
          ite_eq_left ⟨h1, h2⟩, sub_zero]
      · rw [ite_eq_left (c1.2 h1), ite_eq_left (c2.2 (by omega)),
          ite_eq_right (fun h => h2 h.2), sub_self]
    · rw [ite_eq_right (fun h => h1 (c1.1 h)), ite_eq_right (fun h => by have := c2.1 h; omega),
        ite_eq_right (fun h => h1 h.1), sub_self]
  have hrow : ∀ k ∈ range (m + 1),
      (∑ l ∈ range (m + 1), if k ≤ l + D ∧ l ≤ k + M then binPMF m p k * binPMF m q l else 0) ≤
        ((M : ℝ) + D + 1) * ((if k < M then T else 0) + (if M ≤ k then binPMF m p k else 0)) := by
    intro k _
    have hcard : (((range (m + 1)).filter (fun l => k ≤ l + D ∧ l ≤ k + M)).card : ℝ) ≤
        M + D + 1 := by
      have hsub : (range (m + 1)).filter (fun l => k ≤ l + D ∧ l ≤ k + M) ⊆
          Icc (k - D) (k + M) := by
        intro l hl
        simp only [mem_filter, mem_range] at hl
        exact mem_Icc.2 (by omega)
      have h := card_le_card hsub
      rw [Nat.card_Icc] at h
      exact_mod_cast (by omega : _ ≤ M + D + 1)
    have hnn : 0 ≤ (if k < M then T else 0) + (if M ≤ k then binPMF m p k else 0) := by
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact hT0
        · exact le_rfl
      · split_ifs
        · exact ha k
        · exact le_rfl
    calc (∑ l ∈ range (m + 1), if k ≤ l + D ∧ l ≤ k + M then binPMF m p k * binPMF m q l else 0)
        ≤ ∑ l ∈ range (m + 1), if k ≤ l + D ∧ l ≤ k + M then
            ((if k < M then T else 0) + (if M ≤ k then binPMF m p k else 0)) else 0 := by
          refine sum_le_sum fun l hl => ?_
          by_cases h : k ≤ l + D ∧ l ≤ k + M
          · rw [ite_eq_left h, ite_eq_left h]
            by_cases hkM : k < M
            · rw [ite_eq_left hkM, ite_eq_right (by omega), add_zero]
              exact l9_term_le_dominantT hq hqp hp hD (l + D - k) k l (by omega)
            · rw [ite_eq_right hkM, ite_eq_left (by omega), zero_add]
              exact mul_le_of_le_one_right (ha k) (hb1 l hl)
          · rw [ite_eq_right h, ite_eq_right h]
      _ = (((range (m + 1)).filter (fun l => k ≤ l + D ∧ l ≤ k + M)).card : ℝ) *
            ((if k < M then T else 0) + (if M ≤ k then binPMF m p k else 0)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hnn
  have hcardM : (((range (m + 1)).filter (fun k => k < M)).card : ℝ) ≤ M + D + 1 := by
    have hsub : (range (m + 1)).filter (fun k => k < M) ⊆ range M := by
      intro k hk
      simp only [mem_filter] at hk
      exact mem_range.2 hk.2
    have h := card_le_card hsub
    rw [card_range] at h
    exact_mod_cast (by omega : _ ≤ M + D + 1)
  have hIcc : ∑ k ∈ range (m + 1), (if M ≤ k then binPMF m p k else 0) =
      ∑ k ∈ Icc M m, binPMF m p k := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hdiff]
  calc _ ≤ ∑ k ∈ range (m + 1), ((M : ℝ) + D + 1) *
          ((if k < M then T else 0) + (if M ≤ k then binPMF m p k else 0)) := sum_le_sum hrow
    _ = ((M : ℝ) + D + 1) * ((((range (m + 1)).filter (fun k => k < M)).card : ℝ) * T +
          ∑ k ∈ Icc M m, binPMF m p k) := by
        rw [← mul_sum, sum_add_distrib, hIcc, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ((M : ℝ) + D + 1) * (((M : ℝ) + D + 1) * T + ∑ k ∈ Icc M m, binPMF m p k) := by
        gcongr
    _ = _ := by ring

/-- `Z - W` is an integer: `T(m, p, q, -y) = T(m, p, q, -⌊y⌋)` for `y ≥ 0`. -/
private theorem l9_tailT_floor (m : ℕ) (p q : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    tailT m p q (-y) = tailT m p q (-(⌊y⌋₊ : ℝ)) := by
  unfold tailT tailTgen
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have h : -y ≤ (l : ℝ) - k ↔ -(⌊y⌋₊ : ℝ) ≤ (l : ℝ) - k := by
    rcases le_total k l with hkl | hkl
    · have h0 : (0 : ℝ) ≤ (l : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hkl)
      have h1 : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
      constructor <;> intro _ <;> linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
      have e : (l : ℝ) - ((l + j : ℕ) : ℝ) = -(j : ℝ) := by push_cast; ring
      rw [e, neg_le_neg_iff, neg_le_neg_iff, Nat.cast_le, Nat.le_floor_iff hy]
  simp only [h]

/-- The function `g(α, β, ·)` of the proof of Theorem 4 is continuous. -/
private theorem l9_continuous_gFun4 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Continuous (gFun4 α β) := by
  have hP : 0 < α * β := mul_pos hα hβ
  have hS : ∀ x : ℝ, 0 < √(x ^ 2 + α * β) + x ∧ 0 < √(x ^ 2 + α * β) - x := by
    intro x
    have h : |x| < √(x ^ 2 + α * β) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have := abs_lt.1 h
    constructor <;> linarith [this.1, this.2]
  have h1 : Continuous fun x : ℝ =>
      α * β * ((√(x ^ 2 + α * β) + x) / (√(x ^ 2 + α * β) - x)) :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => (hS x).2.ne')
  have h2 := h1.log fun x => (mul_pos hP (div_pos (hS x).1 (hS x).2)).ne'
  unfold gFun4
  exact ((by fun_prop : Continuous fun x : ℝ =>
    (α + β) / 2 - √(x ^ 2 + α * β) - x * log β)).add
      ((by fun_prop : Continuous fun x : ℝ => x / 2).mul h2)

/-- Eq. (29) of Lemma 7 at `m = n/2` and the offset `-⌊θ log n⌋`, that is
`ε = -2⌊θ log n⌋/log n → -2θ`: `T*(n/2, p, q, -⌊θ log n⌋) ≤ n^{-(g(α, β, -θ) - o(1))}`, with the
`g` of the proof of Theorem 4, which at `ε/2` is half the `g` of Eq. (28) at `ε`. -/
private theorem l9_dominantT_le {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ0 : 0 ≤ θ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, dominantT m (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (-(⌊θ * log (2 * m)⌋₊ : ℤ)) ≤ exp (-(log (2 * m) * (gFun4 α β (-θ) - η))) := by
  set g := gFun4 α β (-θ) with hg
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  -- `g(α, β, -⌊θ x⌋/x) → g(α, β, -θ)`
  have hcont : ∀ᶠ x : ℝ in atTop, g - η / 2 < gFun4 α β (-((⌊θ * x⌋₊ : ℝ) / x)) := by
    have h := (tendsto_nat_floor_mul_div_atTop hθ0).neg
    have h' := ((l9_continuous_gFun4 hα hβ).tendsto (-θ)).comp h
    exact h'.eventually (lt_mem_nhds (by rw [← hg]; linarith))
  filter_upwards [h2m.eventually (lemma7_lower hα hβ (2 * θ) hη),
    h2m.eventually (tendsto_log_natCast_atTop.eventually hcont),
    h2m.eventually (tendsto_log_natCast_atTop.eventually (eventually_gt_atTop 0)),
    eventually_ge_atTop 1] with m h7 hcont hx0 hm1
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  rw [hcast] at h7 hcont hx0
  set x : ℝ := log (2 * m) with hxdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hDx : (⌊θ * x⌋₊ : ℝ) ≤ θ * x := Nat.floor_le (by positivity)
  have hmn : (m : ℝ) / (2 * m) * x = x / 2 := by field_simp
  have h := h7 m (-(⌊θ * x⌋₊ : ℤ)) (by
    rw [hmn]; push_cast; rw [abs_neg, Nat.abs_cast]; linarith)
  refine h.trans (exp_le_exp.2 ?_)
  rw [hmn, show (((-(⌊θ * x⌋₊ : ℤ) : ℤ)) : ℝ) / (x / 2) = 2 * (-((⌊θ * x⌋₊ : ℝ) / x)) by
    push_cast; field_simp, gFun_two_mul]
  nlinarith [mul_le_mul_of_nonneg_left hcont.le hx0.le]

/-- The last step of the bound on the first term of (56), for `x = log n` large, `y = log log n`
and `E = exp(-Ω(1) log² n / log log n)`: when `T* ≤ n^{-(g - η/2)}`, the bound
`A² T* + A P(W ≥ log² n) + P(Z - W ≥ log² n)` with `A ≤ 2 (log² n + 1)`, the last two
probabilities being at most `E`, is at most `n^{-(g - η)}`. -/
private theorem l9_combine {x y η g E A S W V : ℝ} (hx1 : 1 ≤ x) (hxη : 12 ≤ x * η)
    (hy1 : 1 ≤ y) (hE0 : 0 ≤ E) (hA0 : 0 ≤ A) (hA : A ≤ 2 * (x ^ 2 + 1)) (hS0 : 0 ≤ S)
    (hS : S ≤ exp (-(x * (g - η / 2)))) (hW0 : 0 ≤ W) (hW : W ≤ E) (hV : V ≤ E)
    (hA1 : 3 * (x ^ 2 + 1) ^ 2 ≤ exp (x * (η / 2) / 2))
    (hA2 : 3 * (x ^ 2 + 1) * E ≤ exp (-(2 * ((|g| + 1) / 2) * x * y))) :
    A ^ 2 * S + A * W + V ≤ exp (-((g - η) * x)) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  set R := exp (-((g - η) * x)) with hR_def
  have hR0 : 0 ≤ R := (exp_pos _).le
  have t1 : A ^ 2 * S ≤ R / 3 := by
    have h4 : 4 ≤ exp (x * η / 4) := by linarith [add_one_le_exp (x * η / 4)]
    have hsq : A ^ 2 ≤ 4 * (x ^ 2 + 1) ^ 2 := by
      calc A ^ 2 ≤ (2 * (x ^ 2 + 1)) ^ 2 := pow_le_pow_left₀ hA0 hA 2
        _ = _ := by ring
    have h5 : 4 * (x ^ 2 + 1) ^ 2 ≤ exp (x * η / 2) / 3 := by
      have e : exp (x * η / 2) = exp (x * η / 4) * exp (x * (η / 2) / 2) := by
        rw [← exp_add]; ring_nf
      rw [e]
      have := mul_le_mul h4 hA1 (by positivity) (exp_pos _).le
      linarith
    calc A ^ 2 * S ≤ exp (x * η / 2) / 3 * exp (-(x * (g - η / 2))) :=
          mul_le_mul (hsq.trans h5) hS hS0 (by positivity)
      _ = exp (x * η / 2 + -(x * (g - η / 2))) / 3 := by rw [exp_add]; ring
      _ = R / 3 := by rw [hR_def]; ring_nf
  have t2 : A * W ≤ 2 * (x ^ 2 + 1) * E := mul_le_mul hA hW hW0 (by positivity)
  have t3 : V ≤ (x ^ 2 + 1) * E := hV.trans (le_mul_of_one_le_left hE0 (by linarith))
  have t4 : 3 * (x ^ 2 + 1) * E ≤ R / 2 := by
    have h1 : exp (-(2 * ((|g| + 1) / 2) * x * y)) ≤ exp (-((g - η) * x) + -1) := by
      apply exp_le_exp.2
      have a1 : g * x ≤ |g| * x := mul_le_mul_of_nonneg_right (le_abs_self g) hx0.le
      have a2 : (|g| + 1) * x ≤ (|g| + 1) * x * y :=
        le_mul_of_one_le_right (by positivity) hy1
      linarith
    have h2 : exp (-((g - η) * x) + -1) ≤ R / 2 := by
      have e1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have e2 : exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos e1
      rw [exp_add]
      have := mul_le_mul_of_nonneg_left e2 hR0
      linarith
    exact hA2.trans (h1.trans h2)
  linarith

/-- The bound on the first term of (56), Eqs. (57)-(60): for `0 ≤ θ < (α - β)/2`,
`T(n/2, p, q, -θ log n) ≤ n^{-(g(α, β, -θ) - o(1))}`, with the `g` of the proof of Theorem 4.
`T` is at most `P(-θ log n ≤ Z - W ≤ log² n) + P(Z - W ≥ log² n)` (Eq. (58)). The second term is
bounded by Eq. (51), which gives Eq. (59); the first by Eq. (60), with `P(W ≥ log² n)` bounded as
in Eq. (54) (`l8_bst`) and `T*` by Eq. (29) (`l9_dominantT_le`). -/
private theorem l9_tailT_le {α β θ : ℝ} (hβ : 0 < β) (hβα : β < α) (hθ0 : 0 ≤ θ)
    (hθ : θ < (α - β) / 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (-(θ * log (2 * m))) ≤
      exp (-((gFun4 α β (-θ) - η) * log (2 * m))) := by
  have hα : 0 < α := hβ.trans hβα
  set g := gFun4 α β (-θ) with hg
  obtain ⟨κ, hκ, h51⟩ := eq51 hβ hβα
  obtain ⟨κW, hκW, hW⟩ := l8_bst hα.le
  have hκ₀ : 0 < min κ κW := lt_min hκ hκW
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  have hf : 0 ≤ (|g| + 1) / 2 := by positivity
  filter_upwards [h2m.eventually h51, h2m.eventually hW,
    l9_dominantT_le hα hβ hθ0 (half_pos hη),
    h2m.eventually (tendsto_log_natCast_atTop.eventually (l8_asymp hf (half_pos hη) hκ₀)),
    h2m.eventually (tendsto_log_natCast_atTop.eventually
      (eventually_ge_atTop (max (max 1 θ) (12 / η)))),
    h2m.eventually (edgeProb_eventually_eq α), h2m.eventually (edgeProb_eventually_eq β),
    h2m.eventually (tendsto_natCast_atTop_atTop.eventually
      (l8_log_le (δ := 1 / (2 * α)) (by positivity))),
    eventually_ge_atTop 1] with m h51 hW hT hA hx hpe hqe hlogle hm1
  obtain ⟨hy1, -, hA1, hA2⟩ := hA
  have hcast : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hT ⊢
  set n : ℕ := 2 * m with hn
  set x : ℝ := log (n : ℝ) with hxdef
  set y : ℝ := log x with hy
  set p := edgeProb α n with hp_def
  set q := edgeProb β n with hq_def
  have hx1 : 1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxθ : θ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxη : 12 / η ≤ x := (le_max_right _ _).trans hx
  rw [div_le_iff₀ hη] at hxη
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hα.le n
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hβ.le n
  have hqp : q ≤ p := edgeProb_mono_of_le hβα.le n
  have hp1 : p < 1 := by
    have h1 : α * x ≤ n / 2 := by
      calc α * x ≤ α * (1 / (2 * α) * n) := mul_le_mul_of_nonneg_left hlogle.2 hα.le
        _ = n / 2 := by field_simp
    rw [hpe, div_lt_one hn0]
    linarith
  set D := ⌊θ * x⌋₊ with hDdef
  set M := ⌊x ^ 2⌋₊ with hMdef
  have hDx : (D : ℝ) ≤ θ * x := Nat.floor_le (by positivity)
  have hM1 : x ^ 2 < M + 1 := Nat.lt_floor_add_one _
  have hMx : (M : ℝ) ≤ x ^ 2 := Nat.floor_le (sq_nonneg x)
  have hDpq : (D : ℝ) ≤ (m + 1) * (p - q) := by
    have h1 : (m : ℝ) * (p - q) = (α - β) / 2 * x := by
      rw [hpe, hqe, ← hcast]; field_simp
    have h2 : θ * x ≤ (α - β) / 2 * x := mul_le_mul_of_nonneg_right hθ.le hx0.le
    linarith
  have hmy : (m : ℝ) < n * y := by
    rw [← hcast]
    have := mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  -- Eq. (58), with Eqs. (59) and (60)
  have h51' : tailT m p q (M + 1) ≤ exp (-κ * x ^ 2 / y) :=
    (tailTgen_anti hp hq hM1.le).trans (h51 m hmy)
  have h60 := l9_eq60 hq.1 hqp hp1 hDpq M
  rw [l9_tailT_floor m p q (by positivity)]
  have hEκ : ∀ c, min κ κW ≤ c → exp (-c * x ^ 2 / y) ≤ exp (-(min κ κW) * x ^ 2 / y) := by
    intro c hc
    apply exp_le_exp.2
    rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg x)) (by linarith)
  have hMD : (M : ℝ) + D + 1 ≤ 2 * (x ^ 2 + 1) := by
    have := mul_le_mul_of_nonneg_right hxθ hx0.le
    linarith
  have := l9_combine hx1 (by linarith) hy1 (exp_pos _).le (by positivity) hMD
    (dominantT_nonneg hp hq _) hT
    (sum_nonneg fun k _ => binPMF_nonneg hp k)
    ((hW m hmy).trans (hEκ _ (min_le_right _ _))) (h51'.trans (hEκ _ (min_le_left _ _))) hA1 hA2
  linarith

/-- **Lemma 9** (`failupperbound`), with the exponent of its proof and of Eq. (24): for `δ` small
enough and every `C > 0`, the probability of Eq. (23) is at most
`n^{-(g(α, β, -γδ) + o(1))} + n^{-(1 + Ω(1))}`, where `g` is the function of the proof of
Theorem 4.

Departure from the paper: after Eq. (56), the paper bounds
`P(∑_{i ≤ δn + 2Cn/log n} W'_i ≥ γδ log n)` by the same probability with `δn` terms, which is the
smaller of the two. The proof takes `2δn` terms instead, an upper bound since `2Cn/log n ≤ δn` for
`n` large, so the Chernoff bound applies with `1 + ε = γ/(2α)` instead of `γ/α`. The condition that
`δ` is small also ensures `γδ < (α - β)/2`, which the dominant-term bound of Eq. (60) needs: the
offset `-γδ log n` must be above the mean `-(α - β)/2 · log n` of `Z - W`. -/
theorem lemma9 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∀ C : ℝ, 0 < C → ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ m : ℕ in atTop,
      tail4 ⌈(1 - δ) * m⌉₊ ⌊δ * m⌋₊ ⌊(1 - δ) * m - 2 * C * (2 * m) / log (2 * m)⌋₊
          ⌊δ * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) ≤
        (2 * m : ℝ) ^ (-(gFun4 α β (-(gammaC δ * δ)) - η)) + (2 * m : ℝ) ^ (-(1 + κ)) := by
  have hα : 0 < α := hβ.trans hβα
  obtain ⟨δ₀, hδ₀, hsmall⟩ := l9_small hα hβα
  refine ⟨δ₀, hδ₀, fun δ hδ C hC => ⟨1, one_pos, fun η hη => ?_⟩⟩
  obtain ⟨hδ1, hθ0, hθ, hγ1, hexp⟩ := hsmall δ hδ
  have hδ0 : 0 < δ := hδ.1
  set θ := gammaC δ * δ with hθdef
  have hX : Tendsto (fun m : ℕ => (2 * m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hL : Tendsto (fun m : ℕ => log (2 * m : ℝ)) atTop atTop := tendsto_log_atTop.comp hX
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  filter_upwards [l9_tailT_le hβ hβα hθ0.le hθ hη,
    hL.eventually (eventually_ge_atTop (max 1 (4 * C / δ))),
    hX.eventually (eventually_ge_atTop (2 / δ)),
    h2m.eventually (edgeProb_eventually_eq α), eventually_ge_atTop 1] with m hT hx hn hpe hm1
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  rw [hcast] at hpe
  set x := log (2 * m : ℝ) with hxdef
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxC : 4 * C / δ ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set p := edgeProb α (2 * m) with hp_def
  set q := edgeProb β (2 * m) with hq_def
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hα.le _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hβ.le _
  set F := 2 * C * (2 * m) / x with hF
  have hF0 : 0 ≤ F := by positivity
  set a := ⌈(1 - δ) * m⌉₊ with ha_def
  set b := ⌊δ * m⌋₊ with hb_def
  set c := ⌊(1 - δ) * m - F⌋₊ with hc_def
  have ha : a ≤ m := Nat.ceil_le.2 (by nlinarith)
  have hc : c ≤ m := Nat.floor_le_of_le (by nlinarith)
  -- Eq. (56)
  refine (l9_eq56 hp hq b _ ha hc (θ * x)).trans (add_le_add ?_ ?_)
  · rw [rpow_def_of_pos (by positivity)]
    refine hT.trans (le_of_eq ?_)
    rw [← neg_mul]
    congr 1
    rw [neg_mul_eq_neg_mul]
    ring
  · -- at most `2 δ n` terms
    set N := ⌊2 * δ * (2 * m)⌋₊ with hN_def
    have hNle : (N : ℝ) ≤ 2 * δ * (2 * m) := Nat.floor_le (by positivity)
    have hF1 : F ≤ δ * m := by
      rw [div_le_iff₀ hδ0] at hxC
      rw [hF, div_le_iff₀ hx0]
      nlinarith
    have hn' : 2 ≤ 2 * m * δ := by rwa [div_le_iff₀ hδ0] at hn
    have hbN : b + (m - c) ≤ N := by
      refine Nat.le_floor ?_
      have h1 : (b : ℝ) ≤ δ * m := Nat.floor_le (by positivity)
      have h2 : (1 - δ) * m - F < c + 1 := Nat.lt_floor_add_one _
      rw [Nat.cast_add, Nat.cast_sub hc]
      linarith
    have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hp0 : 0 < p := by rw [hpe]; positivity
    -- the multiplicative Chernoff bound with `1 + ε = γ/(2α)`
    have hν : (N : ℝ) * p ≤ 2 * δ * α * x := by
      calc (N : ℝ) * p ≤ 2 * δ * (2 * m) * p := mul_le_mul_of_nonneg_right hNle hp0.le
        _ = 2 * δ * α * x := by rw [hpe]; field_simp
    have hγ : θ * x / (2 * δ * α * x) = gammaC δ / (2 * α) := by rw [hθdef]; field_simp
    refine (binExp_tail_le_of_le hp hbN (by positivity) hν
      ((one_lt_div (by positivity)).1 (hγ ▸ hγ1))).trans ?_
    rw [hγ]
    rw [rpow_def_of_pos (by positivity)]
    refine exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hexp hx0.le]

end Abbe2016
