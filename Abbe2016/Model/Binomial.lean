module

public import Abbe2016.Model.Basic
public import Abbe2016.External.MitzenmacherUpfal2005.Chernoff

/-! # Binomial variables

The binomial probabilities `binPMF N r k = P(Bin(N, r) = k)`, and the expectation `E g(X)` of
`X ∼ Bin(N, r)` as a finite sum (`binExp`). `Bin(N + 1, r)` is `Bin(N, r)` plus an independent
`Bernoulli(r)` (`binExp_succ`), and the sum of independent `Bin(M, r)` and `Bin(N, r)` variables is
`Bin(M + N, r)` (`binExp_add_index`), so that `E g(X)` is monotone in `N` when `g` is. The upper
tail has the multiplicative Chernoff bound (`binExp_tail_le`, `binExp_tail_le_of_le`). The number
of neighbours of a vertex in a set of vertices of its community is binomial
(`condProb_card_nbrs`). -/

@[expose] public section

namespace Abbe2016

open Finset Real

/-! ### The binomial probabilities -/

/-- `P(Bin(N, r) = k) ≥ 0` for `r ∈ [0, 1]`. -/
theorem binPMF_nonneg {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : 0 ≤ binPMF N r k := by
  have h0 := hr.1
  have h1 : 0 ≤ 1 - r := by linarith [hr.2]
  unfold binPMF
  positivity

/-- `P(Bin(N, r) = k) = 0` for `k > N`. -/
theorem binPMF_of_lt {N k : ℕ} {r : ℝ} (hk : N < k) : binPMF N r k = 0 := by
  simp [binPMF, Nat.choose_eq_zero_of_lt hk]

/-- Pascal's rule for the binomial probabilities. -/
theorem binPMF_succ_succ (N k : ℕ) (r : ℝ) :
    binPMF (N + 1) r (k + 1) = r * binPMF N r k + (1 - r) * binPMF N r (k + 1) := by
  unfold binPMF
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
  rcases lt_or_ge k N with h | h
  · rw [show N - k = (N - (k + 1)) + 1 by omega]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < k + 1)]; ring

/-- The ratio of consecutive binomial probabilities:
`P(X = k + 1) (k + 1)(1 - r) = P(X = k) (N - k) r` for `X ∼ Bin(N, r)`. -/
theorem binPMF_succ_mul (N k : ℕ) (r : ℝ) :
    binPMF N r (k + 1) * (((k : ℝ) + 1) * (1 - r)) = binPMF N r k * (((N : ℝ) - k) * r) := by
  rcases lt_trichotomy k N with h | rfl | h
  · have hC : (N.choose (k + 1) : ℝ) * (k + 1) = N.choose k * ((N : ℝ) - k) := by
      rw [← Nat.cast_sub h.le]
      exact_mod_cast Nat.choose_succ_right_eq N k
    unfold binPMF
    rw [show N - k = (N - (k + 1)) + 1 by omega]
    linear_combination r ^ (k + 1) * (1 - r) ^ (N - (k + 1)) * (1 - r) * hC
  · rw [binPMF_of_lt (Nat.lt_succ_self k)]; ring
  · rw [binPMF_of_lt (by omega : N < k + 1), binPMF_of_lt h]; ring

/-- The binomial probabilities add up to `1`. -/
theorem sum_binPMF (N : ℕ) (r : ℝ) : ∑ k ∈ range (N + 1), binPMF N r k = 1 := by
  have h := add_pow r (1 - r) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun k _ => by unfold binPMF; ring

/-! ### Expectations -/

/-- The expectation `E g(X)` of `X ∼ Bin(N, r)`. -/
noncomputable def binExp (N : ℕ) (r : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), binPMF N r i * g i

theorem binExp_mono {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g g' : ℕ → ℝ}
    (h : ∀ i, g i ≤ g' i) : binExp N r g ≤ binExp N r g' :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (binPMF_nonneg hr i)

theorem binExp_lin (N : ℕ) (r a b : ℝ) (g h : ℕ → ℝ) :
    binExp N r (fun i => a * g i + b * h i) = a * binExp N r g + b * binExp N r h := by
  unfold binExp
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem binExp_add (N : ℕ) (r : ℝ) (g h : ℕ → ℝ) :
    binExp N r (fun i => g i + h i) = binExp N r g + binExp N r h := by
  simpa only [one_mul] using binExp_lin N r 1 1 g h

theorem binExp_const (N : ℕ) (r c : ℝ) : binExp N r (fun _ => c) = c := by
  unfold binExp
  rw [← sum_mul, sum_binPMF, one_mul]

/-- `Bin(N, 0)` is `0`. -/
theorem binExp_zero_right (N : ℕ) (g : ℕ → ℝ) : binExp N 0 g = g 0 := by
  unfold binExp
  rw [sum_range_succ', sum_eq_zero fun k _ => by simp [binPMF]]
  simp [binPMF]

/-- `Bin(N + 1, r)` is `Bin(N, r)` plus an independent `Bernoulli(r)`. -/
theorem binExp_succ (N : ℕ) (r : ℝ) (g : ℕ → ℝ) :
    binExp (N + 1) r g = (1 - r) * binExp N r g + r * binExp N r (fun i => g (i + 1)) := by
  have h : binExp N r g = ∑ j ∈ range (N + 1), binPMF N r (j + 1) * g (j + 1) +
      binPMF N r 0 * g 0 := by
    rw [← sum_range_succ' fun i => binPMF N r i * g i, sum_range_succ,
      binPMF_of_lt (Nat.lt_succ_self N), zero_mul, add_zero]
    rfl
  have h0 : binPMF (N + 1) r 0 = (1 - r) * binPMF N r 0 := by
    simp only [binPMF, Nat.choose_zero_right, pow_zero, Nat.sub_zero, pow_succ]; ring
  rw [h]
  unfold binExp
  rw [sum_range_succ', h0, mul_add, mul_sum, mul_sum, add_right_comm, ← sum_add_distrib, mul_assoc]
  exact congrArg (· + _) (sum_congr rfl fun j _ => by rw [binPMF_succ_succ]; ring)

/-- The sum of independent `Bin(M, r)` and `Bin(N, r)` variables is `Bin(M + N, r)`. -/
theorem binExp_add_index (M : ℕ) (r : ℝ) (N : ℕ) (g : ℕ → ℝ) :
    binExp (M + N) r g = binExp M r (fun i => binExp N r (fun j => g (i + j))) := by
  induction N generalizing g with
  | zero => simp [binExp, binPMF]
  | succ N ih =>
    rw [← add_assoc, binExp_succ, ih, ih, ← binExp_lin]
    simp only [binExp_succ, add_assoc]

/-- `E g(Bin(N, r))` grows with `N` for `g` nondecreasing. -/
theorem binExp_le_of_le {N N' : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : ℕ → ℝ}
    (hg : Monotone g) (hN : N ≤ N') : binExp N r g ≤ binExp N' r g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [binExp_add_index]
  exact binExp_mono hr fun i => (binExp_const j r (g i)).symm.trans_le
    (binExp_mono hr fun k => hg (Nat.le_add_right i k))

/-- `E g(Bin(N, r))` decreases in `N` for `g` nonincreasing. -/
theorem binExp_le_of_ge {N N' : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : ℕ → ℝ}
    (hg : Antitone g) (hN : N ≤ N') : binExp N' r g ≤ binExp N r g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [binExp_add_index]
  exact binExp_mono hr fun i =>
    (binExp_mono hr fun k => hg (Nat.le_add_right i k)).trans_eq (binExp_const j r (g i))

/-- The indicator of `{k | x ≤ k}` is nondecreasing. -/
theorem monotone_ite_le (x : ℝ) : Monotone fun k : ℕ => if x ≤ (k : ℝ) then (1 : ℝ) else 0 := by
  intro k k' hk
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  dsimp only
  split_ifs with h h' <;> first | exact absurd (h.trans hk') h' | norm_num

/-! ### The multiplicative Chernoff bound -/

open MeasureTheory ProbabilityTheory unitInterval in
/-- The multiplicative Chernoff bound with `t = x/μ`, `μ = N r < x`: `(e^{t - 1}/t^t)^μ` is
`exp(x - μ - x log(x/μ))`. -/
theorem binExp_tail_le {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hμ : 0 < N * r)
    (hx : N * r < x) :
    binExp N r (fun k => if x ≤ k then 1 else 0) ≤ exp (x - N * r - x * log (x / (N * r))) := by
  set μ := (N : ℝ) * r with hμdef
  set t := x / μ with ht
  have ht1 : 1 < t := (one_lt_div hμ).2 hx
  have ht0 : 0 < t := by linarith
  have htμ : t * μ = x := div_mul_cancel₀ x hμ.ne'
  set P : I := ⟨r, hr⟩
  have hsum : binExp N r (fun k => if x ≤ k then 1 else 0) ≤
      (binomial N P).real {k : ℕ | t * (N * (P : ℝ)) ≤ k} := by
    have e1 : binExp N r (fun k => if x ≤ (k : ℝ) then 1 else 0) =
        ∑ i ∈ range (N + 1) with x ≤ ((i : ℕ) : ℝ), (binomial N P).real {i} := by
      unfold binExp
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [binomial_real_singleton]
      by_cases h : x ≤ (i : ℝ) <;> simp [h, binPMF, P]
    rw [e1, sum_measureReal_singleton]
    refine measureReal_mono fun k hk => ?_
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk ⊢
    exact (htμ.le.trans hk.2 : t * μ ≤ k)
  refine hsum.trans ((External.MitzenmacherUpfal2005.chernoff_binomial N P ht1).trans ?_)
  change (exp (t - 1) / t ^ t) ^ μ ≤ _
  have hbase : 0 < exp (t - 1) / t ^ t := by positivity
  rw [rpow_def_of_pos hbase, log_div (exp_pos _).ne' (rpow_pos_of_pos ht0 t).ne', log_exp,
    log_rpow ht0]
  exact exp_le_exp.2 (le_of_eq (by rw [← htμ]; ring))

/-- The multiplicative Chernoff bound for a sum of at most `N'` terms, in the paper's form
`P(X ≥ (1 + ε) ν) ≤ ((1 + ε)/e)^{-(1 + ε) ν}`: if `N ≤ N'` and `N' r ≤ ν < x`, then
`P(Bin(N, r) ≥ x) ≤ (x/(e ν))^{-x}`. -/
theorem binExp_tail_le_of_le {N N' : ℕ} {r x ν : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hN : N ≤ N')
    (hμ : 0 < N' * r) (hν : N' * r ≤ ν) (hx : ν < x) :
    binExp N r (fun k => if x ≤ (k : ℝ) then 1 else 0) ≤ exp (x - x * log (x / ν)) := by
  have hx0 : 0 < x := (hμ.trans_le hν).trans hx
  refine (binExp_le_of_le hr (monotone_ite_le x) hN).trans
    ((binExp_tail_le hr hμ (hν.trans_lt hx)).trans (exp_le_exp.2 ?_))
  have h1 : log (x / ν) ≤ log (x / (N' * r)) :=
    log_le_log (div_pos hx0 (hμ.trans_le hν)) (div_le_div_of_nonneg_left hx0.le hμ hν)
  linarith [mul_le_mul_of_nonneg_left h1 hx0.le]

/-! ### The numbers of neighbours -/

open Classical in
/-- The number of neighbours of a vertex `j` in a set `S` of vertices of its community is a
`Bin(|S|, p)` variable. -/
theorem condProb_card_nbrs {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) {j : Fin n} {S : Finset (Fin n)}
    (hjS : j ∉ S) (hS : ∀ u ∈ S, σ u = σ j) (P : ℕ → Prop) :
    condProb p q σ (fun G => P #{u ∈ S | G.Adj j u}) = binExp #S p fun k => if P k then 1 else 0 := by
  have h := condProb_nbrs (p := p) (q := q) σ j S ∅ hjS hS (by simp) fun k _ => P k
  simpa [binExp, binPMF] using h

end Abbe2016
