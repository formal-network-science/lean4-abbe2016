module

public import Abbe2016.Tail.Lemma9
public import Abbe2016.LowerBound.Events
public import Abbe2016.External.MitzenmacherUpfal2005.Chernoff

/-! # Section VII-B: exact recovery from partial recovery

The algorithm splits the observed graph `G` with an independent Erdős–Rényi graph `H₁` of edge
probability `C / log n`: a partial recovery procedure runs on `G₁ = H₁ ∩ G`, and the local
improvement on `G₂ = H₂ ∩ G`, where `H₂` is the complement of `H₁` (`twoStageAlgorithm`).

Lemma 14 on the degrees of `H₁`, the law of `G₁` (an SBM with parameters `(C α, C β)`), and the
bound (23) on the probability that a vertex is mislabelled after the local improvement, given a
labelling. Theorem 4 itself is in `Abbe2016.MainResults`, for the model with a uniform labelling:
the partial recovery procedure need not treat the vertices alike, and its guarantee is an average
over the labellings.

The partial recovery guarantee is `PartialRecoveryGuarantee`. The paper attributes it to
Massoulié's algorithm (its reference [29]), whose theorem gives a partition positively correlated
with the communities, not one correct on all but a fraction `δ(C) → 0` of the vertices. The local
improvement keeps the partition unchanged when the numbers of flips in the two communities
differ, so that it never changes the sizes of the clusters (`card_localImprovement`) and returns the
communities only from a balanced partition: the guarantee asks for one. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- The label of `v` after the flips of the local improvement, before the balance rule. -/
noncomputable def flipLabel {n : ℕ} (G₂ : SimpleGraph (Fin n)) (σ' : Fin n → Bool) (v : Fin n) :
    Bool :=
  open Classical in if v ∈ flippedVertices G₂ σ' then !σ' v else σ' v

/-- The balance rule: when every vertex ends in its community after the flips and the partial
recovery is balanced, the numbers of flips in the two communities agree, and the local
improvement returns the communities.

Departure from the paper: the proof of Theorem 4 bounds the probability that some vertex is
mislabelled after the flips and does not mention the rule that keeps the clusters unchanged when
the numbers of flips differ; this lemma is the step that the rule asks for. -/
theorem localImprovement_eq_of_flipLabel_eq {n : ℕ} (σ σ' : Fin n → Bool)
    (hσ : σ ∈ balancedLabellings n) (hσ' : σ' ∈ balancedLabellings n)
    (G₂ : SimpleGraph (Fin n)) (h : ∀ v, flipLabel G₂ σ' v = σ v) :
    localImprovement G₂ σ' = σ := by
  classical
  have hF : ∀ v, v ∈ flippedVertices G₂ σ' ↔ σ' v ≠ σ v := by
    intro v
    have := h v
    unfold flipLabel at this
    split_ifs at this with hv
    · simp only [hv, true_iff]; rw [← this]; cases σ' v <;> simp
    · simp only [hv, false_iff, not_not]; exact this
  have hcount : #{v ∈ flippedVertices G₂ σ' | σ' v = true} =
      #{v ∈ flippedVertices G₂ σ' | σ' v = false} := by
    simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ hσ'
    have e1 : #{v ∈ flippedVertices G₂ σ' | σ' v = true} = #{v | σ' v = true ∧ σ v = false} := by
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, hF]
      cases σ' v <;> cases σ v <;> simp
    have e2 : #{v ∈ flippedVertices G₂ σ' | σ' v = false} = #{v | σ v = true ∧ σ' v = false} := by
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and, hF]
      cases σ' v <;> cases σ v <;> simp
    have s1 := card_filter_add_card_filter_not (s := ({v | σ' v = true} : Finset (Fin n)))
      (fun v => σ v = true)
    have s2 := card_filter_add_card_filter_not (s := ({v | σ v = true} : Finset (Fin n)))
      (fun v => σ' v = true)
    simp only [filter_filter, Bool.not_eq_true] at s1 s2
    have e3 : #{v | σ' v = true ∧ σ v = true} = #{v | σ v = true ∧ σ' v = true} := by
      congr 1; ext v; simp [and_comm]
    rw [e1, e2]
    omega
  unfold localImprovement
  simp only [hcount, ↓reduceIte]
  funext v
  exact h v

open Classical in
/-- The local improvement keeps the sizes of the clusters: it flips as many vertices of one cluster
as of the other, or none. -/
theorem card_localImprovement {n : ℕ} (G₂ : SimpleGraph (Fin n)) (σ' : Fin n → Bool) :
    #{v | localImprovement G₂ σ' v = true} = #{v | σ' v = true} := by
  unfold localImprovement
  split_ifs with h
  · set F := flippedVertices G₂ σ'
    have h1 : #{v | (if v ∈ F then !σ' v else σ' v) = true} =
        #{v ∈ F | σ' v = false} + #{v | v ∉ F ∧ σ' v = true} := by
      rw [← card_filter_add_card_filter_not (s := ({v | (if v ∈ F then !σ' v else σ' v) = true} :
        Finset (Fin n))) (fun v => v ∈ F)]
      congr 2 <;> ext v <;> by_cases hv : v ∈ F <;> simp [hv]
    have h2 : #{v | σ' v = true} = #{v ∈ F | σ' v = true} + #{v | v ∉ F ∧ σ' v = true} := by
      rw [← card_filter_add_card_filter_not (s := ({v | σ' v = true} : Finset (Fin n)))
        (fun v => v ∈ F)]
      congr 2 <;> ext v <;> by_cases hv : v ∈ F <;> simp [hv]
    rw [h1, h2, h]
  · rfl

open Classical in
/-- The degree of `v` in a graph on `Fin n`. -/
noncomputable def degreeIn {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  #{u | H.Adj v u}

/-! ### Binomial variables

The expectation `E g(X)` of a binomial variable `X ∼ Bin(N, r)`, as a finite sum, and the facts
that the proofs of Lemma 14 and of Eq. (23) use: `Bin(N + 1, r)` is `Bin(N, r)` plus an independent
`Bernoulli(r)`, so that `E g(X)` grows with `N` for `g` nondecreasing. -/

/-- The expectation `E g(X)` of `X ∼ Bin(N, r)`. -/
private noncomputable def fr_E (N : ℕ) (r : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (N + 1), binPMF N r i * g i

private theorem fr_binPMF_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (N k : ℕ) :
    0 ≤ binPMF N r k := by
  unfold binPMF
  have h1 : 0 ≤ 1 - r := by linarith [hr.2]
  have h0 := hr.1
  positivity

/-- Pascal's rule for the binomial probabilities. -/
private theorem fr_binPMF_succ_succ (N j : ℕ) (r : ℝ) :
    binPMF (N + 1) r (j + 1) = r * binPMF N r j + (1 - r) * binPMF N r (j + 1) := by
  unfold binPMF
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
  rcases lt_or_ge j N with h | h
  · have e : N - j = (N - (j + 1)) + 1 := by omega
    rw [e]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < j + 1)]; ring

private theorem fr_E_eq_range {N : ℕ} (r : ℝ) (g : ℕ → ℝ) {M : ℕ} (hM : N + 1 ≤ M) :
    fr_E N r g = ∑ i ∈ range M, binPMF N r i * g i := by
  unfold fr_E
  refine sum_subset (range_subset_range.2 hM) fun i hi hi' => ?_
  simp only [mem_range, not_lt] at hi'
  simp [binPMF, Nat.choose_eq_zero_of_lt (by omega : N < i)]

/-- A binomial variable with one more trial: `Bin(N + 1, r) = Bin(N, r) + Bernoulli(r)`. -/
private theorem fr_E_succ (N : ℕ) (r : ℝ) (g : ℕ → ℝ) :
    fr_E (N + 1) r g = (1 - r) * fr_E N r g + r * fr_E N r (fun i => g (i + 1)) := by
  have h1 : fr_E (N + 1) r g = ∑ j ∈ range (N + 1), binPMF (N + 1) r (j + 1) * g (j + 1) +
      binPMF (N + 1) r 0 * g 0 := by
    unfold fr_E; rw [sum_range_succ']
  have h2 : fr_E N r g = ∑ j ∈ range (N + 1), binPMF N r (j + 1) * g (j + 1) +
      binPMF N r 0 * g 0 := by
    rw [fr_E_eq_range r g (Nat.le_succ (N + 1)), sum_range_succ']
  have h3 : ∑ j ∈ range (N + 1), binPMF (N + 1) r (j + 1) * g (j + 1) =
      r * fr_E N r (fun i => g (i + 1)) +
        (1 - r) * ∑ j ∈ range (N + 1), binPMF N r (j + 1) * g (j + 1) := by
    unfold fr_E
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [fr_binPMF_succ_succ]; ring
  have h4 : binPMF (N + 1) r 0 = (1 - r) * binPMF N r 0 := by
    simp only [binPMF, Nat.choose_zero_right, pow_zero, Nat.sub_zero, pow_succ]; ring
  rw [h1, h2, h3, h4]
  ring

private theorem fr_E_mono {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g g' : ℕ → ℝ}
    (h : ∀ i, g i ≤ g' i) : fr_E N r g ≤ fr_E N r g' := by
  unfold fr_E
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (fr_binPMF_nonneg hr N i)

private theorem fr_E_lin (N : ℕ) (r a b : ℝ) (g h : ℕ → ℝ) :
    fr_E N r (fun i => a * g i + b * h i) = a * fr_E N r g + b * fr_E N r h := by
  unfold fr_E
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- `E g(Bin(N, r)) ≤ E g(Bin(N + 1, r))` for `g` nondecreasing. -/
private theorem fr_E_le_succ {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : ℕ → ℝ}
    (hg : ∀ i, g i ≤ g (i + 1)) : fr_E N r g ≤ fr_E (N + 1) r g := by
  rw [fr_E_succ]
  have := fr_E_mono (N := N) hr hg
  nlinarith [hr.1]

/-- `E g(Bin(N + 1, r)) ≤ E g(Bin(N, r))` for `g` nonincreasing. -/
private theorem fr_E_succ_le {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : ℕ → ℝ}
    (hg : ∀ i, g (i + 1) ≤ g i) : fr_E (N + 1) r g ≤ fr_E N r g := by
  rw [fr_E_succ]
  have := fr_E_mono (N := N) hr hg
  nlinarith [hr.1]

private theorem fr_E_le_of_le {N N' : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : ℕ → ℝ}
    (hg : ∀ i, g i ≤ g (i + 1)) (hN : N ≤ N') : fr_E N r g ≤ fr_E N' r g := by
  induction N', hN using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (fr_E_le_succ hr hg)

private theorem fr_E_ge_of_le {N N' : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {g : ℕ → ℝ}
    (hg : ∀ i, g (i + 1) ≤ g i) (hN : N ≤ N') : fr_E N' r g ≤ fr_E N r g := by
  induction N', hN using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (fr_E_succ_le hr hg).trans ih

/-! ### Lemma 14 and the degrees of `H₂` -/

open MeasureTheory ProbabilityTheory unitInterval in
/-- The multiplicative Chernoff bound with `t = x/μ`, `μ = N r < x`: `(e^{t - 1}/t^t)^μ` is
`exp(x - μ - x log(x/μ))`. -/
private theorem fr_chernoff_exp {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hμ : 0 < N * r) (hx : N * r < x) :
    fr_E N r (fun k => if x ≤ k then 1 else 0) ≤ exp (x - N * r - x * log (x / (N * r))) := by
  set μ := (N : ℝ) * r with hμdef
  set t := x / μ with ht
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hμ]; linarith
  have htμ : t * μ = x := by rw [ht]; field_simp
  set P : I := ⟨r, hr⟩
  have hsum : fr_E N r (fun k => if x ≤ k then 1 else 0) ≤
      (binomial N P).real {k : ℕ | t * (N * (P : ℝ)) ≤ k} := by
    unfold fr_E
    have e1 : ∑ i ∈ range (N + 1), binPMF N r i * (if x ≤ (i : ℝ) then 1 else 0) =
        ∑ i ∈ (range (N + 1)).filter (fun i : ℕ => x ≤ (i : ℝ)), (binomial N P).real {i} := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [binomial_real_singleton]
      split_ifs <;> simp [binPMF, P]
    rw [e1, sum_measureReal_singleton]
    refine measureReal_mono ?_
    intro k hk
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hk ⊢
    change t * μ ≤ k
    rw [htμ]; exact hk.2
  refine hsum.trans ((External.MitzenmacherUpfal2005.chernoff_binomial N P ht1).trans ?_)
  change (exp (t - 1) / t ^ t) ^ μ ≤ _
  have htpos : 0 < t := by linarith
  have hbase : 0 < exp (t - 1) / t ^ t := by positivity
  rw [rpow_def_of_pos hbase, log_div (exp_pos _).ne' (rpow_pos_of_pos htpos t).ne', log_exp,
    log_rpow htpos]
  refine exp_le_exp.2 (le_of_eq ?_)
  rw [← htμ]; ring

/-- The multiplicative Chernoff bound with `t = x/μ`, in the form
`P(Bin(N, r) ≥ x) ≤ exp(μ - x log 2)`, `μ = N r < x`: `t - 1 - t log t ≤ 1 - t log 2`, from
`log(t/2) ≥ 1 - 2/t`. -/
private theorem fr_chernoff {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hμ : 0 < N * r)
    (hx : N * r < x) :
    fr_E N r (fun k => if x ≤ k then 1 else 0) ≤ exp (N * r - x * log 2) := by
  refine (fr_chernoff_exp hr hμ hx).trans (exp_le_exp.2 ?_)
  set μ := (N : ℝ) * r
  have hx0 : 0 < x := hμ.trans hx
  have hlog := one_sub_inv_le_log_of_pos (show 0 < x / μ / 2 by positivity)
  rw [log_div (by positivity) two_ne_zero, inv_div] at hlog
  have h2 : x * (1 - 2 / (x / μ)) = x - 2 * μ := by field_simp
  have := mul_le_mul_of_nonneg_left hlog hx0.le
  rw [h2] at this
  linarith

open Classical in
/-- The degree of a vertex in an Erdős–Rényi graph on `n` vertices with edge probability `r` is
`Bin(n - 1, r)`. -/
private theorem fr_condProb_degree {n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (v : Fin n) (x : ℝ) :
    condProb r r σ (fun H => x ≤ (degreeIn H v : ℝ)) =
      fr_E (n - 1) r (fun k => if x ≤ k then 1 else 0) := by
  have hσ : ∀ H, graphProb r r σ H = graphProb r r (fun _ => true) H := by
    intro H; unfold graphProb
    refine prod_congr rfl fun u _ => prod_congr rfl fun w _ => ?_
    split_ifs <;> rfl
  have hdeg : ∀ H : SimpleGraph (Fin n), degreeIn H v = #{u ∈ univ.erase v | H.Adj v u} := by
    intro H; unfold degreeIn; congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun h => ⟨(H.ne_of_adj h).symm, h⟩, fun h => h.2⟩
  have key := condProb_nbrs hr hr (fun _ => true) v (univ.erase v) ∅ (notMem_erase v univ)
    (fun _ _ => rfl) (fun _ h => absurd h (notMem_empty _)) (fun k _ => x ≤ (k : ℝ))
  have h1 : condProb r r σ (fun H => x ≤ (degreeIn H v : ℝ)) =
      condProb r r (fun _ => true)
        (fun H => x ≤ (#{u ∈ univ.erase v | H.Adj v u} : ℝ)) := by
    unfold condProb
    refine sum_congr rfl fun H _ => ?_
    simp only [hσ, hdeg]
  rw [h1]
  have h2 : (fun H : SimpleGraph (Fin n) => x ≤ (#{u ∈ univ.erase v | H.Adj v u} : ℝ)) =
      fun H => (fun k (_ : ℕ) => x ≤ (k : ℝ)) #{u ∈ univ.erase v | H.Adj v u}
        #{u ∈ (∅ : Finset (Fin n)) | H.Adj v u} := rfl
  rw [h2, key]
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_empty]
  unfold fr_E
  refine sum_congr rfl fun k _ => ?_
  simp only [zero_add, range_one, sum_singleton, binPMF, Nat.choose_zero_right, pow_zero,
    Nat.sub_zero, Nat.cast_one, mul_one]
  split_ifs <;> simp

open Classical in
/-- The union bound over the vertices with the comparison of the degree, `Bin(n - 1, r)`, with
`Y ∼ Bin(n, r)` and the Chernoff bound (proof of Lemma 14). -/
private theorem fr_degree_bad {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin (2 * m) → Bool) {x : ℝ} (hμ : 0 < 2 * m * r) (hx : 2 * m * r < x) :
    condProb r r σ (fun H => ∃ v, x ≤ (degreeIn H v : ℝ)) ≤
      2 * m * exp (2 * m * r - x * log 2) := by
  have hev : (fun H : SimpleGraph (Fin (2 * m)) => ∃ v, x ≤ (degreeIn H v : ℝ)) =
      fun H => ∃ v ∈ (univ : Finset (Fin (2 * m))), x ≤ (degreeIn H v : ℝ) := by
    funext H; simp
  rw [hev]
  refine (condProb_exists_le hr hr σ univ _).trans ?_
  have hmono : ∀ i : ℕ,
      (if x ≤ (i : ℝ) then (1 : ℝ) else 0) ≤ if x ≤ ((i + 1 : ℕ) : ℝ) then 1 else 0 := by
    intro i
    split_ifs with h1 h2 <;> first | exact le_rfl | norm_num
    push_cast at h2; linarith
  have hv : ∀ v : Fin (2 * m), condProb r r σ (fun H => x ≤ (degreeIn H v : ℝ)) ≤
      exp (2 * m * r - x * log 2) := by
    intro v
    rw [fr_condProb_degree hr σ v x]
    have h2m : 2 * m - 1 + 1 = 2 * m := by omega
    calc fr_E (2 * m - 1) r (fun k => if x ≤ k then 1 else 0)
        ≤ fr_E (2 * m - 1 + 1) r (fun k => if x ≤ k then 1 else 0) := fr_E_le_succ hr hmono
      _ = fr_E (2 * m) r (fun k => if x ≤ k then 1 else 0) := by rw [h2m]
      _ ≤ exp (((2 * m : ℕ) : ℝ) * r - x * log 2) := fr_chernoff hr (by push_cast; exact hμ)
          (by push_cast; exact hx)
      _ = exp (2 * m * r - x * log 2) := by push_cast; ring_nf
  refine (sum_le_sum fun v _ => hv v).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; exact le_rfl

/-- `2 log x < c x / log x` for `x = 2m` large. -/
private theorem fr_eventually_log_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ log (2 * m) ∧ 2 * log (2 * m) < c * (2 * m) / log (2 * m) := by
  have hx : Tendsto (fun m : ℕ => (2 * m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have h0 : Tendsto (fun x : ℝ => log x ^ 2 / (1 * x + 0)) atTop (𝓝 0) :=
    tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ log x ∧ 2 * log x < c * x / log x := by
    filter_upwards [h0.eventually (gt_mem_nhds (half_pos hc)), eventually_ge_atTop (exp 1)]
      with x h1 h2
    have hx0 : 0 < x := lt_of_lt_of_le (exp_pos 1) h2
    have hl : 1 ≤ log x := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) h2
    refine ⟨hl, ?_⟩
    simp only [one_mul, add_zero] at h1
    rw [div_lt_iff₀ hx0] at h1
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  exact hx.eventually hev

/-- `n exp(-c n / log n) → 0` for `n = 2m`. -/
private theorem fr_tendsto_mul_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (2 * m : ℝ) * exp (-(c * (2 * m) / log (2 * m)))) atTop (𝓝 0) := by
  have hx : Tendsto (fun m : ℕ => (2 * m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp hx) ?_ ?_
  · exact Eventually.of_forall fun m => by positivity
  · filter_upwards [fr_eventually_log_lt hc] with m ⟨h1, h2⟩
    have hx0 : (0 : ℝ) < 2 * m := by
      by_contra h; push Not at h
      have : (2 * m : ℝ) = 0 := le_antisymm h (by positivity)
      rw [this, log_zero] at h1; linarith
    have hexp : exp (-(c * (2 * m) / log (2 * m))) ≤ ((2 * m : ℝ) ^ 2)⁻¹ := by
      have : ((2 * m : ℝ) ^ 2)⁻¹ = exp (-(2 * log (2 * m))) := by
        rw [exp_neg,
          show 2 * log (2 * (m : ℝ)) = log ((2 * m) ^ 2) by rw [log_pow]; push_cast; ring,
          exp_log (by positivity)]
      rw [this]; exact exp_le_exp.2 (by linarith)
    simp only [Function.comp]
    calc (2 * m : ℝ) * exp (-(c * (2 * m) / log (2 * m))) ≤ (2 * m) * ((2 * m : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp hx0.le
      _ = (2 * m : ℝ)⁻¹ := by field_simp

/-- `min 1 (C / log n) = C / log n` and `0 < n C / log n` for `n = 2m` large. -/
private theorem fr_eventually_r {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ 0 < log (2 * m) ∧ min 1 (C / log (2 * m)) = C / log (2 * m) ∧
      1 < 2 * m * (C / log (2 * m)) := by
  have hlog : Tendsto (fun m : ℕ => log (2 * m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop C),
    fr_eventually_log_lt hC] with m hm hL ⟨h1, h2⟩
  have hL0 : 0 < log (2 * m : ℝ) := by linarith
  refine ⟨hm, hL0, min_eq_right ((div_le_one hL0).2 hL), ?_⟩
  have : 2 * (m : ℝ) * (C / log (2 * m)) = C * (2 * m) / log (2 * m) := by ring
  rw [this]; linarith

private theorem fr_log_nonneg (m : ℕ) : 0 ≤ log (2 * m : ℝ) := by
  have := Real.log_natCast_nonneg (2 * m)
  push_cast at this
  exact this

private theorem fr_r_mem {C : ℝ} (hC : 0 < C) (m : ℕ) :
    min 1 (C / log (2 * m)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg hC.le (fr_log_nonneg m)), min_le_left _ _⟩

/-- The step `μ - 2μ log 2 ≤ -μ/4` of the proof of Lemma 14: the bound `(e/4)^μ` of the
multiplicative Chernoff bound at `t = 2` is at most `exp(-μ/4)`. -/
private theorem fr_exp_le {μ : ℝ} (hμ : 0 ≤ μ) : exp (μ - 2 * μ * log 2) ≤ exp (-(μ / 4)) := by
  refine exp_le_exp.2 ?_
  have := Real.log_two_gt_d9
  nlinarith

/-- **Lemma 14** (`prop:degH1`): with high probability, every vertex has degree at most
`2 C n / log n` in `H₁`, an Erdős–Rényi graph on `n` vertices with edge probability `C / log n`. -/
theorem lemma14 {C : ℝ} (hC : 0 < C) :
    Tendsto (fun m : ℕ => condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m)))
        (stdLabelling m) fun H => ∀ v, (degreeIn H v : ℝ) ≤ 2 * C * (2 * m) / log (2 * m))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun m : ℕ => 1 - (2 * m : ℝ) * exp (-(C / 4 * (2 * m) / log (2 * m))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (fr_tendsto_mul_exp (c := C / 4) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [fr_eventually_r hC] with m ⟨hm, hL, hmin, hμ1⟩
    have hr := fr_r_mem hC m
    set P := condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m))) (stdLabelling m)
      fun H => ∀ v, (degreeIn H v : ℝ) ≤ 2 * C * (2 * m) / log (2 * m)
    have hsum := condProb_add_condProb_not hr hr (stdLabelling m)
      fun H => ∀ v, (degreeIn H v : ℝ) ≤ 2 * C * (2 * m) / log (2 * m)
    have hbad : condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m))) (stdLabelling m)
        (fun H => ¬ ∀ v, (degreeIn H v : ℝ) ≤ 2 * C * (2 * m) / log (2 * m)) ≤
        (2 * m : ℝ) * exp (-(C / 4 * (2 * m) / log (2 * m))) := by
      rw [hmin] at hr ⊢
      set μ := 2 * m * (C / log (2 * m)) with hμ
      have hx : 2 * C * (2 * m) / log (2 * m) = 2 * μ := by rw [hμ]; ring
      refine (condProb_mono hr hr _ fun H h => ?_).trans
        ((fr_degree_bad hm hr (stdLabelling m) (x := 2 * C * (2 * m) / log (2 * m))
          (by linarith) (by rw [hx]; linarith)).trans ?_)
      · push Not at h
        obtain ⟨v, hv⟩ := h
        exact ⟨v, hv.le⟩
      · rw [hx]
        have : C / 4 * (2 * m) / log (2 * m) = μ / 4 := by rw [hμ]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (fr_exp_le (by linarith)) (by positivity)
    linarith
  · exact Eventually.of_forall fun m => condProb_le_one (fr_r_mem hC m) (fr_r_mem hC m) _ _

open Classical in
/-- The degrees of a vertex in a graph and in its complement add up to `n - 1`. -/
private theorem fr_degreeIn_compl {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) :
    degreeIn Hᶜ v + degreeIn H v + 1 = n := by
  have h := card_filter_add_card_filter_not (s := univ.erase v) (fun u => H.Adj v u)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  have h1 : degreeIn H v = #{u ∈ univ.erase v | H.Adj v u} := by
    unfold degreeIn; congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun h => ⟨(H.ne_of_adj h).symm, h⟩, fun h => h.2⟩
  have h2 : degreeIn Hᶜ v = #{u ∈ univ.erase v | ¬ H.Adj v u} := by
    unfold degreeIn; congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, SimpleGraph.compl_adj]
    exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩
  have hv := v.2
  omega

/-- `rt:degH2` (proof of Theorem 4): "the degree of any node in `H₂` is at least
`n(1 - 2C/log n)`" with high probability;
`H₂` is the complement of `H₁`.

Departure from the paper: the paper derives it from Lemma 14, which gives the degree
`n - 1 - deg_{H₁}(v) ≥ n - 1 - 2Cn/log n` only; the bound `n(1 - 2C/log n)` asks for
`deg_{H₁}(v) ≤ 2Cn/log n - 1`, which the argument of Lemma 14 (the comparison with
`Bin(n, C/log n)`, the multiplicative Chernoff bound and the union bound) gives at the threshold
`2Cn/log n - 1`. -/
theorem degree_compl_ge {C : ℝ} (hC : 0 < C) :
    Tendsto (fun m : ℕ => condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m)))
        (stdLabelling m)
        fun H => ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun m : ℕ => 1 - 2 * ((2 * m : ℝ) * exp (-(C / 4 * (2 * m) / log (2 * m)))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((fr_tendsto_mul_exp (c := C / 4) (by positivity)).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [fr_eventually_r hC] with m ⟨hm, hL, hmin, hμ1⟩
    have hr := fr_r_mem hC m
    have hsum := condProb_add_condProb_not hr hr (stdLabelling m)
      fun H => ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ)
    have hbad : condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m))) (stdLabelling m)
        (fun H => ¬ ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ)) ≤
        2 * ((2 * m : ℝ) * exp (-(C / 4 * (2 * m) / log (2 * m)))) := by
      rw [hmin] at hr ⊢
      set μ := 2 * m * (C / log (2 * m)) with hμ
      have hx : 2 * m * (1 - 2 * C / log (2 * m)) = 2 * m - 2 * μ := by rw [hμ]; ring
      refine (condProb_mono hr hr _ fun H h => ?_).trans
        ((fr_degree_bad hm hr (stdLabelling m) (x := 2 * μ - 1) (by linarith)
          (by linarith)).trans ?_)
      · push Not at h
        obtain ⟨v, hv⟩ := h
        refine ⟨v, ?_⟩
        have h1 := fr_degreeIn_compl H v
        have h2 : ((degreeIn Hᶜ v + degreeIn H v + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
          rw [h1]
        push_cast at h2
        rw [hx] at hv
        linarith
      · have e2 : exp (μ - (2 * μ - 1) * log 2) = 2 * exp (μ - 2 * μ * log 2) := by
          rw [show μ - (2 * μ - 1) * log 2 = log 2 + (μ - 2 * μ * log 2) by ring, exp_add,
            exp_log two_pos]
        rw [e2]
        have : C / 4 * (2 * m) / log (2 * m) = μ / 4 := by rw [hμ]; ring
        rw [this]
        have := fr_exp_le (μ := μ) (by linarith)
        have h2m : (0 : ℝ) ≤ 2 * m := by positivity
        nlinarith [exp_pos (μ - 2 * μ * log 2)]
    linarith
  · exact Eventually.of_forall fun m => condProb_le_one (fr_r_mem hC m) (fr_r_mem hC m) _ _

private theorem fr_subsetWeight_insert {α : Type*} [DecidableEq α] (u : α → ℝ) {a : α}
    {P s : Finset α}
    (ha : a ∉ P) (hs : s ⊆ P) :
    subsetWeight u (insert a P) s = (1 - u a) * subsetWeight u P s := by
  have has : a ∉ s := fun h => ha (hs h)
  have hasd : a ∉ P \ s := fun h => ha (mem_sdiff.1 h).1
  simp only [subsetWeight]
  rw [insert_sdiff_of_notMem _ has, prod_insert hasd]
  ring

private theorem fr_subsetWeight_insert_insert {α : Type*} [DecidableEq α] (u : α → ℝ) {a : α}
    {P s : Finset α} (ha : a ∉ P) (hs : s ⊆ P) :
    subsetWeight u (insert a P) (insert a s) = u a * subsetWeight u P s := by
  have has : a ∉ s := fun h => ha (hs h)
  simp only [subsetWeight]
  rw [prod_insert has, insert_sdiff_insert, sdiff_insert_of_notMem ha]
  ring

private theorem fr_sum_subsetWeight_inter {α : Type*} [DecidableEq α] (w v : α → ℝ)
    (P : Finset α) : ∀ F : Finset α → ℝ,
    ∑ s ∈ P.powerset, ∑ t ∈ P.powerset, F (s ∩ t) * (subsetWeight w P s * subsetWeight v P t) =
      ∑ k ∈ P.powerset, F k * subsetWeight (fun x => w x * v x) P k := by
  induction P using Finset.induction_on with
  | empty => intro F; simp [subsetWeight]
  | insert a P ha ih =>
    intro F
    set c₀ := (1 - w a) * (1 - v a) + (1 - w a) * v a + w a * (1 - v a) with hc₀
    calc ∑ s ∈ (insert a P).powerset, ∑ t ∈ (insert a P).powerset,
          F (s ∩ t) * (subsetWeight w (insert a P) s * subsetWeight v (insert a P) t)
        = ∑ s ∈ P.powerset, ∑ t ∈ P.powerset,
            ((F (s ∩ t) * c₀) * (subsetWeight w P s * subsetWeight v P t) +
              (F (insert a (s ∩ t)) * (w a * v a)) *
                (subsetWeight w P s * subsetWeight v P t)) := by
          rw [sum_powerset_insert ha, ← sum_add_distrib]
          refine sum_congr rfl fun s hs => ?_
          rw [sum_powerset_insert ha, sum_powerset_insert ha, ← sum_add_distrib,
            ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun t ht => ?_
          rw [mem_powerset] at hs ht
          have has : a ∉ s := fun h => ha (hs h)
          have hat : a ∉ t := fun h => ha (ht h)
          rw [fr_subsetWeight_insert w ha hs, fr_subsetWeight_insert v ha ht,
            fr_subsetWeight_insert_insert w ha hs, fr_subsetWeight_insert_insert v ha ht,
            inter_insert_of_notMem has, insert_inter_of_notMem hat, ← insert_inter_distrib]
          rw [hc₀]
          ring
      _ = ∑ k ∈ P.powerset, (F k * c₀) * subsetWeight (fun x => w x * v x) P k +
            ∑ k ∈ P.powerset, (F (insert a k) * (w a * v a)) *
              subsetWeight (fun x => w x * v x) P k := by
          rw [← ih (fun k => F k * c₀), ← ih (fun k => F (insert a k) * (w a * v a)),
            ← sum_add_distrib]
          refine sum_congr rfl fun s _ => ?_
          rw [← sum_add_distrib]
      _ = ∑ k ∈ (insert a P).powerset, F k * subsetWeight (fun x => w x * v x) (insert a P) k := by
          rw [sum_powerset_insert ha]
          congr 1
          · refine sum_congr rfl fun k hk => ?_
            rw [fr_subsetWeight_insert _ ha (mem_powerset.1 hk), hc₀]
            ring
          · refine sum_congr rfl fun k hk => ?_
            rw [fr_subsetWeight_insert_insert _ ha (mem_powerset.1 hk)]
            ring

open Classical in
/-- `rt:g1-sbm` (Section VII-B): "`G₁` is an SBM graph with parameters `(Cα, Cβ)`": `G ∩ H` with `G`
from the model with probabilities `p`, `q` and `H` independent with probability `r` is distributed
as the model with probabilities `p r` and `q r`. -/
theorem condProb_inf {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (E : SimpleGraph (Fin n) → Prop) :
    ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
        (if E (G ⊓ H) then graphProb p q σ G * graphProb r r σ H else 0) =
      condProb (p * r) (q * r) σ E := by
  have hinf : ∀ s ⊆ pairs n, ∀ t ⊆ pairs n,
      graphOfPairs s ⊓ graphOfPairs t = graphOfPairs (s ∩ t) := by
    intro s hs t ht
    rw [← graphOfPairs_edgePairs (graphOfPairs s ⊓ graphOfPairs t)]
    congr 1
    ext x
    rw [mem_edgePairs, SimpleGraph.inf_adj, mem_inter]
    constructor
    · rintro ⟨hx, h1, h2⟩
      have hxp : x ∈ pairs n := mem_pairs.2 hx
      have e1 := edgePairs_graphOfPairs hs
      have e2 := edgePairs_graphOfPairs ht
      refine ⟨?_, ?_⟩
      · rw [← e1, mem_edgePairs]; exact ⟨hx, h1⟩
      · rw [← e2, mem_edgePairs]; exact ⟨hx, h2⟩
    · rintro ⟨h1, h2⟩
      rw [← edgePairs_graphOfPairs hs, mem_edgePairs] at h1
      rw [← edgePairs_graphOfPairs ht, mem_edgePairs] at h2
      exact ⟨h1.1, h1.2, h2.2⟩
  have hw : ∀ x, pairWeight (p * r) (q * r) σ x = pairWeight p q σ x * pairWeight r r σ x := by
    intro x; unfold pairWeight; split_ifs <;> rfl
  unfold condProb
  rw [sum_graphs, sum_graphs]
  calc ∑ s ∈ (pairs n).powerset, ∑ H : SimpleGraph (Fin n),
        (if E (graphOfPairs s ⊓ H) then graphProb p q σ (graphOfPairs s) * graphProb r r σ H
          else 0)
      = ∑ s ∈ (pairs n).powerset, ∑ t ∈ (pairs n).powerset,
          (if E (graphOfPairs (s ∩ t)) then (1 : ℝ) else 0) *
            (subsetWeight (pairWeight p q σ) (pairs n) s *
              subsetWeight (pairWeight r r σ) (pairs n) t) := by
        refine sum_congr rfl fun s hs => ?_
        rw [sum_graphs]
        refine sum_congr rfl fun t ht => ?_
        rw [mem_powerset] at hs ht
        rw [hinf s hs t ht, graphProb_graphOfPairs p q σ hs, graphProb_graphOfPairs r r σ ht]
        simp only [subsetWeight]
        split_ifs <;> ring
    _ = ∑ k ∈ (pairs n).powerset, (if E (graphOfPairs k) then (1 : ℝ) else 0) *
          subsetWeight (fun x => pairWeight p q σ x * pairWeight r r σ x) (pairs n) k :=
        fr_sum_subsetWeight_inter _ _ _ (fun k => if E (graphOfPairs k) then (1 : ℝ) else 0)
    _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        rw [graphProb_graphOfPairs _ _ σ (mem_powerset.1 hk)]
        simp only [← hw, subsetWeight]
        split_ifs <;> ring

/-! ### Eq. (23) -/

/-- The inner part of `tail4`: `P(∑_{i ≤ c} W'_i + ∑_{i ≤ d} Z'_i ≤ t)`. -/
private noncomputable def fr_h (c d : ℕ) (p q : ℝ) (t : ℕ) : ℝ :=
  fr_E c p (fun k => fr_E d q (fun l => if k + l ≤ t then 1 else 0))

private theorem fr_tail4_eq (a b c d : ℕ) (p q : ℝ) :
    tail4 a b c d p q = fr_E a q (fun i => fr_E b p (fun j => fr_h c d p q (i + j))) := by
  unfold tail4 fr_h fr_E
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : k + l ≤ i + j <;> simp [h, mul_assoc]

private theorem fr_h_mono {c d : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (t : ℕ) : fr_h c d p q t ≤ fr_h c d p q (t + 1) := by
  unfold fr_h
  refine fr_E_mono hp fun k => fr_E_mono hq fun l => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | norm_num

/-- Replacing a `Bernoulli(p)` on the right by a `Bernoulli(q)`, `q ≤ p`, makes the right side
smaller. -/
private theorem fr_h_swap {c d : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hqp : q ≤ p) (t : ℕ) : fr_h (c + 1) d p q t ≤ fr_h c (d + 1) p q t := by
  set ψ : ℕ → ℝ := fun k => fr_E d q (fun l => if k + l ≤ t then 1 else 0) with hψ
  have hψa : ∀ k, ψ (k + 1) ≤ ψ k := fun k => fr_E_mono hq fun l => by
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | norm_num
  have hL : fr_h (c + 1) d p q t = (1 - p) * fr_E c p ψ + p * fr_E c p (fun k => ψ (k + 1)) := by
    unfold fr_h; rw [fr_E_succ]
  have hR : fr_h c (d + 1) p q t = (1 - q) * fr_E c p ψ + q * fr_E c p (fun k => ψ (k + 1)) := by
    unfold fr_h
    rw [← fr_E_lin]
    congr 1; funext k
    rw [fr_E_succ]
    have e : (fun l => if k + (l + 1) ≤ t then (1 : ℝ) else 0) =
        fun l => if k + 1 + l ≤ t then 1 else 0 := by
      funext l; rw [show k + (l + 1) = k + 1 + l by omega]
    rw [e]
  rw [hL, hR]
  have := fr_E_mono (N := c) hp hψa
  nlinarith

private theorem fr_h_anti_d {c d : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {d' : ℕ} (hd : d ≤ d') (t : ℕ) : fr_h c d' p q t ≤ fr_h c d p q t := by
  unfold fr_h
  refine fr_E_mono hp fun k => fr_E_ge_of_le hq (fun l => ?_) hd
  split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | norm_num

private theorem fr_h_le {c d c' d' : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqp : q ≤ p) (h3 : c ≤ c') (h4 : c + d ≤ c' + d') (t : ℕ) :
    fr_h c' d' p q t ≤ fr_h c d p q t := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h3
  have key : ∀ e d', fr_h (c + e) d' p q t ≤ fr_h c (d' + e) p q t := by
    intro e
    induction e with
    | zero => intro d'; simp
    | succ e ih =>
      intro d'
      calc fr_h (c + (e + 1)) d' p q t = fr_h ((c + e) + 1) d' p q t := by rw [Nat.add_succ]
        _ ≤ fr_h (c + e) (d' + 1) p q t := fr_h_swap hp hq hqp t
        _ ≤ fr_h c (d' + 1 + e) p q t := ih (d' + 1)
        _ = fr_h c (d' + (e + 1)) p q t := by rw [Nat.add_right_comm, Nat.add_assoc]
  exact (key e d').trans (fr_h_anti_d hp hq (by omega) t)

/-- `E_a^q E_b^p φ(i + j)`, for the left side of `tail4`. -/
private theorem fr_left_le {a b a' b' : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqp : q ≤ p) {φ : ℕ → ℝ} (hφ : ∀ t, φ t ≤ φ (t + 1))
    (h1 : a ≤ a') (h2 : a' + b' ≤ a + b) :
    fr_E a' q (fun i => fr_E b' p (fun j => φ (i + j))) ≤
      fr_E a q (fun i => fr_E b p (fun j => φ (i + j))) := by
  have hΦ : ∀ (b : ℕ) i, fr_E b p (fun j => φ (i + j)) ≤ fr_E b p (fun j => φ (i + 1 + j)) :=
    fun b i => fr_E_mono hp fun j => by rw [Nat.add_right_comm]; exact hφ _
  have swap : ∀ a b, fr_E (a + 1) q (fun i => fr_E b p (fun j => φ (i + j))) ≤
      fr_E a q (fun i => fr_E (b + 1) p (fun j => φ (i + j))) := by
    intro a b
    rw [fr_E_succ]
    have hR : fr_E a q (fun i => fr_E (b + 1) p (fun j => φ (i + j))) =
        fr_E a q (fun i => (1 - p) * fr_E b p (fun j => φ (i + j)) +
          p * fr_E b p (fun j => φ (i + 1 + j))) := by
      congr 1; funext i; rw [fr_E_succ]
      have e : (fun j => φ (i + (j + 1))) = fun j => φ (i + 1 + j) := by
        funext j; rw [show i + (j + 1) = i + 1 + j by omega]
      rw [e]
    rw [hR, fr_E_lin]
    have := fr_E_mono (N := a) hq fun i => hΦ b i
    nlinarith
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  have key : ∀ e b', fr_E (a + e) q (fun i => fr_E b' p (fun j => φ (i + j))) ≤
      fr_E a q (fun i => fr_E (b' + e) p (fun j => φ (i + j))) := by
    intro e
    induction e with
    | zero => intro b'; simp
    | succ e ih =>
      intro b'
      calc fr_E (a + (e + 1)) q (fun i => fr_E b' p (fun j => φ (i + j)))
          = fr_E ((a + e) + 1) q (fun i => fr_E b' p (fun j => φ (i + j))) := by
            rw [Nat.add_succ]
        _ ≤ fr_E (a + e) q (fun i => fr_E (b' + 1) p (fun j => φ (i + j))) := swap _ _
        _ ≤ fr_E a q (fun i => fr_E (b' + 1 + e) p (fun j => φ (i + j))) := ih (b' + 1)
        _ = fr_E a q (fun i => fr_E (b' + (e + 1)) p (fun j => φ (i + j))) := by
            rw [Nat.add_right_comm, Nat.add_assoc]
  refine (key e b').trans (fr_E_mono hq fun i => fr_E_le_of_le hp (fun j => ?_) (by omega))
  rw [← Nat.add_assoc]; exact hφ _

/-- The monotonicity of `tail4` that Eq. (23) uses: more trials on the left, fewer on the right,
`Bernoulli(q)` trials on the left replaced by `Bernoulli(p)` ones and `Bernoulli(p)` trials on the
right by `Bernoulli(q)` ones (`q ≤ p`) make the probability larger. -/
private theorem fr_tail4_le {a b c d a' b' c' d' : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqp : q ≤ p) (h1 : a ≤ a') (h2 : a' + b' ≤ a + b)
    (h3 : c ≤ c') (h4 : c + d ≤ c' + d') : tail4 a' b' c' d' p q ≤ tail4 a b c d p q := by
  rw [fr_tail4_eq, fr_tail4_eq]
  calc fr_E a' q (fun i => fr_E b' p (fun j => fr_h c' d' p q (i + j)))
      ≤ fr_E a' q (fun i => fr_E b' p (fun j => fr_h c d p q (i + j))) :=
        fr_E_mono hq fun i => fr_E_mono hp fun j => fr_h_le hp hq hqp h3 h4 _
    _ ≤ _ := fr_left_le hp hq hqp (fr_h_mono hp hq) h1 h2

/-- Marginalisation and independence of the random subset: for disjoint `A, B ⊆ P`, the parts
`s ∩ A` and `s ∩ B` of a random subset `s` of `P` are independent random subsets of `A` and `B`. -/
private theorem fr_sum_split {α : Type*} [DecidableEq α] (w : α → ℝ) {P A B : Finset α}
    (hAB : Disjoint A B) (hA : A ⊆ P) (hB : B ⊆ P) (F : Finset α → Finset α → ℝ) :
    ∑ s ∈ P.powerset, subsetWeight w P s * F (s ∩ A) (s ∩ B) =
      ∑ a ∈ A.powerset, subsetWeight w A a * ∑ b ∈ B.powerset, subsetWeight w B b * F a b := by
  set R := P \ (A ∪ B) with hR
  have hP : P = (A ∪ B) ∪ R := (union_sdiff_of_subset (union_subset hA hB)).symm
  have hdisj : Disjoint (A ∪ B) R := disjoint_sdiff
  calc ∑ s ∈ P.powerset, subsetWeight w P s * F (s ∩ A) (s ∩ B)
      = ∑ x ∈ (A ∪ B).powerset, ∑ y ∈ R.powerset,
          subsetWeight w ((A ∪ B) ∪ R) (x ∪ y) * F ((x ∪ y) ∩ A) ((x ∪ y) ∩ B) := by
        rw [hP]
        exact sum_powerset_union hdisj (fun s => subsetWeight w ((A ∪ B) ∪ R) s * F (s ∩ A) (s ∩ B))
    _ = ∑ x ∈ (A ∪ B).powerset, ∑ y ∈ R.powerset,
          subsetWeight w R y * (subsetWeight w (A ∪ B) x * F (x ∩ A) (x ∩ B)) := by
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        rw [mem_powerset] at hx hy
        have hyA : y ∩ A = ∅ := disjoint_iff_inter_eq_empty.1
          (disjoint_of_subset_left hy (disjoint_of_subset_right subset_union_left hdisj.symm))
        have hyB : y ∩ B = ∅ := disjoint_iff_inter_eq_empty.1
          (disjoint_of_subset_left hy (disjoint_of_subset_right subset_union_right hdisj.symm))
        rw [union_inter_distrib_right, union_inter_distrib_right, hyA, hyB, union_empty,
          union_empty, subsetWeight_union w hdisj hx hy]
        ring
    _ = ∑ x ∈ (A ∪ B).powerset, subsetWeight w (A ∪ B) x * F (x ∩ A) (x ∩ B) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, sum_subsetWeight, one_mul]
    _ = ∑ a ∈ A.powerset, ∑ b ∈ B.powerset,
          subsetWeight w (A ∪ B) (a ∪ b) * F ((a ∪ b) ∩ A) ((a ∪ b) ∩ B) :=
        sum_powerset_union hAB (fun s => subsetWeight w (A ∪ B) s * F (s ∩ A) (s ∩ B))
    _ = _ := by
        refine sum_congr rfl fun a ha => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b hb => ?_
        rw [mem_powerset] at ha hb
        have haB : a ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left ha hAB)
        have hbA : b ∩ A = ∅ :=
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hb hAB.symm)
        rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 ha,
          inter_eq_left.2 hb, haB, hbA, union_empty, empty_union, subsetWeight_union w hAB ha hb]
        ring

/-- With a constant weight `r` on `A`, the size of the random subset of `A` is `Bin(|A|, r)`. -/
private theorem fr_sum_card {α : Type*} [DecidableEq α] {w : α → ℝ} {r : ℝ} {A : Finset α}
    (hw : ∀ x ∈ A, w x = r) (g : ℕ → ℝ) :
    ∑ a ∈ A.powerset, subsetWeight w A a * g #a = fr_E #A r g := by
  rw [sum_congr rfl fun a ha => by rw [subsetWeight_const hw (mem_powerset.1 ha)]]
  rw [sum_powerset_apply_card (fun k => r ^ k * (1 - r) ^ (#A - k) * g k)]
  unfold fr_E binPMF
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- Four independent binomial counts in disjoint sets with constant weights. -/
private theorem fr_sum_four {α : Type*} [DecidableEq α] {w : α → ℝ} {P P₁ P₂ P₃ P₄ : Finset α}
    {r₁ r₂ r₃ r₄ : ℝ} (h₁ : ∀ x ∈ P₁, w x = r₁) (h₂ : ∀ x ∈ P₂, w x = r₂)
    (h₃ : ∀ x ∈ P₃, w x = r₃) (h₄ : ∀ x ∈ P₄, w x = r₄)
    (h₃₄ : Disjoint P₄ P₃) (h₁₂ : Disjoint P₁ P₂) (hAB : Disjoint (P₄ ∪ P₃) (P₁ ∪ P₂))
    (hP : (P₄ ∪ P₃) ∪ (P₁ ∪ P₂) ⊆ P) (Φ : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ s ∈ P.powerset, subsetWeight w P s * Φ #(s ∩ P₄) #(s ∩ P₃) #(s ∩ P₁) #(s ∩ P₂) =
      fr_E #P₄ r₄ (fun i => fr_E #P₃ r₃ (fun j => fr_E #P₁ r₁ (fun k => fr_E #P₂ r₂
        (fun l => Φ i j k l)))) := by
  set A := P₄ ∪ P₃
  set B := P₁ ∪ P₂
  have hA : A ⊆ P := subset_union_left.trans hP
  have hB : B ⊆ P := subset_union_right.trans hP
  have key := fr_sum_split w hAB hA hB
    (fun x y => Φ #(x ∩ P₄) #(x ∩ P₃) #(y ∩ P₁) #(y ∩ P₂))
  have e4 : ∀ s : Finset α, s ∩ A ∩ P₄ = s ∩ P₄ := fun s => by
    rw [inter_assoc, inter_eq_right.2 subset_union_left]
  have e3 : ∀ s : Finset α, s ∩ A ∩ P₃ = s ∩ P₃ := fun s => by
    rw [inter_assoc, inter_eq_right.2 subset_union_right]
  have e1 : ∀ s : Finset α, s ∩ B ∩ P₁ = s ∩ P₁ := fun s => by
    rw [inter_assoc, inter_eq_right.2 subset_union_left]
  have e2 : ∀ s : Finset α, s ∩ B ∩ P₂ = s ∩ P₂ := fun s => by
    rw [inter_assoc, inter_eq_right.2 subset_union_right]
  simp only [e4, e3, e1, e2] at key
  rw [key]
  -- the inner sum over the subsets of `B`
  have hBsum : ∀ i j, ∑ b ∈ B.powerset, subsetWeight w B b * Φ i j #(b ∩ P₁) #(b ∩ P₂) =
      fr_E #P₁ r₁ (fun k => fr_E #P₂ r₂ (fun l => Φ i j k l)) := by
    intro i j
    have := fr_sum_split w h₁₂ (subset_refl B |>.trans' subset_union_left)
      subset_union_right (fun x y => Φ i j #x #y)
    rw [this, ← fr_sum_card h₁]
    refine sum_congr rfl fun a _ => ?_
    rw [fr_sum_card h₂]
  have hAsum : ∀ (G : ℕ → ℕ → ℝ), ∑ a ∈ A.powerset, subsetWeight w A a * G #(a ∩ P₄) #(a ∩ P₃) =
      fr_E #P₄ r₄ (fun i => fr_E #P₃ r₃ (fun j => G i j)) := by
    intro G
    have := fr_sum_split w h₃₄ (subset_refl A |>.trans' subset_union_left)
      subset_union_right (fun x y => G #x #y)
    rw [this, ← fr_sum_card h₄]
    refine sum_congr rfl fun a _ => ?_
    rw [fr_sum_card h₃]
  rw [← hAsum (fun i j => fr_E #P₁ r₁ (fun k => fr_E #P₂ r₂ (fun l => Φ i j k l)))]
  refine sum_congr rfl fun a _ => ?_
  rw [hBsum]

private theorem fr_image_disjoint {n : ℕ} {e : Fin n} {S T : Finset (Fin n)} (hS : e ∉ S)
    (hT : e ∉ T)
    (h : Disjoint S T) : Disjoint (S.image (sortPair e)) (T.image (sortPair e)) := by
  rw [disjoint_left]
  intro x hxS hxT
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hxS
  obtain ⟨v, hv, hvu⟩ := mem_image.1 hxT
  have := sortPair_injective_of_ne (j := e) (by rintro rfl; exact hT hv)
    (by rintro rfl; exact hS hu) hvu
  exact disjoint_left.1 h hu (this ▸ hv)

private theorem fr_card_image_sortPair {n : ℕ} {e : Fin n} {S : Finset (Fin n)} (hS : e ∉ S) :
    #(S.image (sortPair e)) = #S :=
  card_image_of_injOn fun u hu v hv h =>
    sortPair_injective_of_ne (j := e) (by rintro rfl; exact hS hu) (by rintro rfl; exact hS hv) h

open Classical in
private theorem fr_card_adj_image {n : ℕ} {e : Fin n} {S : Finset (Fin n)} (hS : e ∉ S)
    (G : SimpleGraph (Fin n)) :
    #{u ∈ S | G.Adj e u} = #{x ∈ S.image (sortPair e) | G.Adj x.1 x.2} := by
  rw [filter_image, card_image_of_injOn (fun u hu v hv h => sortPair_injective_of_ne (j := e)
    (by rintro rfl; exact hS (mem_filter.1 hu).1) (by rintro rfl; exact hS (mem_filter.1 hv).1) h)]
  congr 1
  ext u
  simp only [mem_filter, adj_sortPair]

open Classical in
private theorem fr_card_adj_graphOfPairs {n : ℕ} {s U : Finset (Fin n × Fin n)} (hs : s ⊆ pairs n)
    (hU : U ⊆ pairs n) : #{x ∈ U | (graphOfPairs s).Adj x.1 x.2} = #(s ∩ U) := by
  congr 1
  ext x
  have h := congrArg (x ∈ ·) (edgePairs_graphOfPairs hs)
  simp only [mem_edgePairs, eq_iff_iff] at h
  simp only [mem_filter, mem_inter]
  constructor
  · rintro ⟨hxU, hx⟩; exact ⟨h.1 ⟨mem_pairs.1 (hU hxU), hx⟩, hxU⟩
  · rintro ⟨hxs, hxU⟩; exact ⟨hxU, (h.2 hxs).2⟩

private theorem fr_pairWeight_sortPair {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) (e u : Fin n) :
    pairWeight p q σ (sortPair e u) = if σ e = σ u then p else q := by
  unfold pairWeight
  have := sortPair_symm (g := fun a b => if σ a = σ b then p else q)
    (fun a b => by simp only [eq_comm]) e u
  exact this

open Classical in
/-- The numbers of neighbours of a vertex `e` in four disjoint sets of vertices, `S₁` and `S₃` in
the community of `e` and `S₂` and `S₄` in the other one, are independent binomial variables. -/
private theorem fr_condProb_four {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) (e : Fin n)
    {S₁ S₂ S₃ S₄ : Finset (Fin n)}
    (h₁ : ∀ u ∈ S₁, u ≠ e ∧ σ u = σ e) (h₂ : ∀ u ∈ S₂, σ u ≠ σ e)
    (h₃ : ∀ u ∈ S₃, u ≠ e ∧ σ u = σ e) (h₄ : ∀ u ∈ S₄, σ u ≠ σ e)
    (h₁₃ : Disjoint S₁ S₃) (h₂₄ : Disjoint S₂ S₄) (f : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j k l, Decidable (f i j k l)] :
    condProb p q σ (fun G => f #{u ∈ S₄ | G.Adj e u} #{u ∈ S₃ | G.Adj e u}
        #{u ∈ S₁ | G.Adj e u} #{u ∈ S₂ | G.Adj e u}) =
      fr_E #S₄ q (fun i => fr_E #S₃ p (fun j => fr_E #S₁ p (fun k => fr_E #S₂ q
        (fun l => if f i j k l then 1 else 0)))) := by
  have he₁ : e ∉ S₁ := fun h => (h₁ e h).1 rfl
  have he₂ : e ∉ S₂ := fun h => h₂ e h rfl
  have he₃ : e ∉ S₃ := fun h => (h₃ e h).1 rfl
  have he₄ : e ∉ S₄ := fun h => h₄ e h rfl
  have hd : ∀ {S T : Finset (Fin n)}, (∀ u ∈ S, σ u = σ e) → (∀ u ∈ T, σ u ≠ σ e) →
      Disjoint S T := fun hS hT => disjoint_left.2 fun u huS huT => hT u huT (hS u huS)
  have hsub : ∀ {S : Finset (Fin n)}, e ∉ S → S.image (sortPair e) ⊆ pairs n := by
    intro S hS x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    exact sortPair_mem_pairs (fun h => hS (h ▸ hu))
  have hw : ∀ {S : Finset (Fin n)} {r : ℝ}, (∀ u ∈ S, (if σ e = σ u then p else q) = r) →
      ∀ x ∈ S.image (sortPair e), pairWeight p q σ x = r := by
    intro S r hS x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rw [fr_pairWeight_sortPair]; exact hS u hu
  rw [← fr_card_image_sortPair he₁, ← fr_card_image_sortPair he₂, ← fr_card_image_sortPair he₃,
    ← fr_card_image_sortPair he₄]
  rw [← fr_sum_four (w := pairWeight p q σ) (P := pairs n)
    (hw fun u hu => by simp [(h₁ u hu).2])
    (hw fun u hu => by simp [Ne.symm (h₂ u hu)])
    (hw fun u hu => by simp [(h₃ u hu).2])
    (hw fun u hu => by simp [Ne.symm (h₄ u hu)])
    (fr_image_disjoint he₄ he₃ (hd (fun u hu => (h₃ u hu).2) h₄).symm)
    (fr_image_disjoint he₁ he₂ (hd (fun u hu => (h₁ u hu).2) h₂))
    ?_ ?_]
  · unfold condProb
    rw [sum_graphs]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_powerset] at hs
    beta_reduce
    rw [fr_card_adj_image he₄, fr_card_adj_image he₃, fr_card_adj_image he₁,
      fr_card_adj_image he₂, fr_card_adj_graphOfPairs hs (hsub he₄),
      fr_card_adj_graphOfPairs hs (hsub he₃), fr_card_adj_graphOfPairs hs (hsub he₁),
      fr_card_adj_graphOfPairs hs (hsub he₂), graphProb_graphOfPairs p q σ hs]
    simp only [subsetWeight]
    split_ifs <;> ring
  · rw [← image_union, ← image_union]
    refine fr_image_disjoint (by simp [he₄, he₃]) (by simp [he₁, he₂]) ?_
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨(hd (fun u hu => (h₁ u hu).2) h₄).symm, h₂₄.symm⟩,
      ⟨h₁₃.symm, hd (fun u hu => (h₃ u hu).2) h₂⟩⟩
  · rw [← image_union, ← image_union, ← image_union]
    exact hsub (by simp [he₁, he₂, he₃, he₄])

private theorem fr_card_split {ι : Type*} [Fintype ι] (A B : ι → Prop) [DecidablePred A]
    [DecidablePred B] : #{u | A u} = #{u | A u ∧ B u} + #{u | A u ∧ ¬ B u} := by
  rw [← card_filter_add_card_filter_not (s := ({u | A u} : Finset ι)) B, filter_filter,
    filter_filter]

private theorem fr_card_compl {ι : Type*} [Fintype ι] (A : ι → Prop) [DecidablePred A] :
    #{u | A u} + #{u | ¬ A u} = Fintype.card ι := by
  rw [card_filter_add_card_filter_not, card_univ]

open Classical in
private theorem fr_card_balanced {n : ℕ} {σ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n)
    (b : Bool) :
    2 * #{v | σ v = b} = n := by
  simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ
  cases b
  · have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun v => σ v = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
    omega
  · exact hσ

open Classical in
/-- The deterministic step of Eq. (22): a vertex mislabelled after the flips has at least as many
`G₂`-neighbours that `σ'` puts in the other community than in its own (its own under `σ`). -/
private theorem fr_mislabelled_imp {n : ℕ} (σ σ' : Fin n → Bool) (G₂ : SimpleGraph (Fin n))
    (e : Fin n)
    (h : flipLabel G₂ σ' e ≠ σ e) :
    #{u | G₂.Adj e u ∧ σ' u = σ e} ≤ #{u | G₂.Adj e u ∧ σ' u ≠ σ e} := by
  unfold flipLabel at h
  by_cases he : σ' e = σ e
  · split_ifs at h with hf
    · simp only [flippedVertices, mem_filter, mem_univ, true_and] at hf
      rw [he] at hf; exact hf.le
    · exact absurd he h
  · have hne : ∀ b : Bool, b ≠ σ' e ↔ b = σ e := by
      intro b; cases b <;> cases hσ : σ e <;> cases hσ' : σ' e <;> simp_all
    split_ifs at h with hf
    · exfalso; apply h; cases hσ : σ e <;> cases hσ' : σ' e <;> simp_all
    · simp only [flippedVertices, mem_filter, mem_univ, true_and, not_lt] at hf
      have e1 : #{u | G₂.Adj e u ∧ σ' u ≠ σ' e} = #{u | G₂.Adj e u ∧ σ' u = σ e} := by
        congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hne]
      have e2 : #{u | G₂.Adj e u ∧ σ' u = σ' e} = #{u | G₂.Adj e u ∧ σ' u ≠ σ e} := by
        congr 1; ext u; simp only [mem_filter, mem_univ, true_and]
        have := hne (σ' u)
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by tauto⟩
      rw [e1, e2] at hf; exact hf

open Classical in
/-- **Eq. (23)** (`looseprobfail`): given a balanced labelling `σ`, a balanced partial recovery `σ'`
that agrees with `σ` except on at most `δ n/2` vertices of each community, where `δ ≤ 1` is the
fraction `δ(C)` of misclassified vertices, and an `H₁` whose complement `H₂` has minimum degree at
least `n(1 - 2C/log n)` (`degree_compl_ge`), the probability that a vertex `e` is mislabelled after
the flips is at most the probability of Lemma 9.

As in the paper, `e` is mislabelled only if it has at least as many neighbours in `G₂` in the
wrong cluster as in the right one (`fr_mislabelled_imp`), and the edges of `H₁` are removed from
the right side only.

Departure from the paper: Eq. (22) is an equality for idealised counts: `H₂` complete, exactly
`δ n/2` misclassified vertices in each community, and `e` a neighbour of itself. Here the four
counts of neighbours have their actual sizes: at most `δ n/2` misclassified vertices in each
community, `e` left out, and on the right side only the neighbours of `e` in `H₂`, all but at most
`2Cn/log n - 1` vertices. The comparison with the lengths of Eq. (23) is the monotonicity of the
probability in the numbers of trials and the replacement of `Bernoulli(q)` trials by
`Bernoulli(p)` ones, `q ≤ p` (`fr_tail4_le`), which the paper does not mention. -/
theorem eq23 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {m : ℕ} {δ C : ℝ} (hδ : δ ≤ 1)
    (σ : Fin (2 * m) → Bool) (hσ : σ ∈ balancedLabellings (2 * m)) (σ' : Fin (2 * m) → Bool)
    (hσ' : σ' ∈ balancedLabellings (2 * m))
    (hagree : (#{v | σ' v ≠ σ v} : ℝ) ≤ δ * (2 * m))
    (H₁ : SimpleGraph (Fin (2 * m)))
    (hH : ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn H₁ᶜ v : ℝ)) (e : Fin (2 * m)) :
    condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) σ
        (fun G => flipLabel (G \ H₁) σ' e ≠ σ e) ≤
      tail4 ⌈(1 - δ) * m⌉₊ ⌊δ * m⌋₊ ⌊(1 - δ) * m - 2 * C * (2 * m) / log (2 * m)⌋₊
        ⌊δ * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) := by
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hqp := edgeProb_mono_of_le hβ hβα.le (2 * m)
  set p := edgeProb α (2 * m)
  set q := edgeProb β (2 * m)
  set D := 2 * C * (2 * m) / log (2 * m) with hD
  set s₀ := σ e with hs₀
  set S₁ : Finset (Fin (2 * m)) := {u | σ u = s₀ ∧ σ' u = s₀ ∧ H₁ᶜ.Adj e u} with hS₁
  set S₂ : Finset (Fin (2 * m)) := {u | σ u ≠ s₀ ∧ σ' u = s₀ ∧ H₁ᶜ.Adj e u} with hS₂
  set S₃ : Finset (Fin (2 * m)) := {u | u ≠ e ∧ σ u = s₀ ∧ σ' u ≠ s₀} with hS₃
  set S₄ : Finset (Fin (2 * m)) := {u | σ u ≠ s₀ ∧ σ' u ≠ s₀} with hS₄
  -- the event is contained in a comparison of four counts of neighbours
  have hincl : ∀ G : SimpleGraph (Fin (2 * m)), flipLabel (G \ H₁) σ' e ≠ σ e →
      #{u ∈ S₁ | G.Adj e u} + #{u ∈ S₂ | G.Adj e u} ≤
        #{u ∈ S₄ | G.Adj e u} + #{u ∈ S₃ | G.Adj e u} := by
    intro G hG
    have h0 := fr_mislabelled_imp σ σ' (G \ H₁) e hG
    have e1 : #{u | (G \ H₁).Adj e u ∧ σ' u = s₀} =
        #{u ∈ S₁ | G.Adj e u} + #{u ∈ S₂ | G.Adj e u} := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u
        simp only [hS₁, hS₂, mem_union, mem_filter, mem_univ, true_and, SimpleGraph.sdiff_adj,
          SimpleGraph.compl_adj]
        constructor
        · rintro ⟨⟨hG, hH⟩, h'⟩
          by_cases hu : σ u = s₀
          · exact Or.inl ⟨⟨hu, h', G.ne_of_adj hG, hH⟩, hG⟩
          · exact Or.inr ⟨⟨hu, h', G.ne_of_adj hG, hH⟩, hG⟩
        · rintro (⟨⟨_, h', _, hH⟩, hG⟩ | ⟨⟨_, h', _, hH⟩, hG⟩)
          · exact ⟨⟨hG, hH⟩, h'⟩
          · exact ⟨⟨hG, hH⟩, h'⟩
      · rw [disjoint_left]
        intro u h1 h2
        simp only [hS₁, hS₂, mem_filter, mem_univ, true_and] at h1 h2
        exact h2.1.1 h1.1.1
    have e2 : #{u | (G \ H₁).Adj e u ∧ σ' u ≠ s₀} ≤
        #{u ∈ S₄ | G.Adj e u} + #{u ∈ S₃ | G.Adj e u} := by
      rw [← card_union_of_disjoint]
      · refine card_le_card fun u hu => ?_
        simp only [hS₃, hS₄, mem_union, mem_filter, mem_univ, true_and, SimpleGraph.sdiff_adj]
          at hu ⊢
        by_cases hσu : σ u = s₀
        · exact Or.inr ⟨⟨(G.ne_of_adj hu.1.1).symm, hσu, hu.2⟩, hu.1.1⟩
        · exact Or.inl ⟨⟨hσu, hu.2⟩, hu.1.1⟩
      · rw [disjoint_left]
        intro u h1 h2
        simp only [hS₃, hS₄, mem_filter, mem_univ, true_and] at h1 h2
        exact h1.1.1 h2.1.2.1
    rw [← e1]
    refine le_trans ?_ e2
    convert h0 using 2 <;> (ext u; simp [hs₀])
  -- the probability of the comparison is `tail4` with the sizes of the four sets
  have hprob : condProb p q σ (fun G => #{u ∈ S₁ | G.Adj e u} + #{u ∈ S₂ | G.Adj e u} ≤
      #{u ∈ S₄ | G.Adj e u} + #{u ∈ S₃ | G.Adj e u}) = tail4 #S₄ #S₃ #S₁ #S₂ p q := by
    rw [fr_tail4_eq]
    have := fr_condProb_four p q σ e (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄)
      (fun u hu => by
        simp only [hS₁, mem_filter, mem_univ, true_and, SimpleGraph.compl_adj] at hu
        exact ⟨Ne.symm hu.2.2.1, hu.1⟩)
      (fun u hu => by simp only [hS₂, mem_filter, mem_univ, true_and] at hu; exact hu.1)
      (fun u hu => by simp only [hS₃, mem_filter, mem_univ, true_and] at hu; exact ⟨hu.1, hu.2.1⟩)
      (fun u hu => by simp only [hS₄, mem_filter, mem_univ, true_and] at hu; exact hu.1)
      (by
        rw [disjoint_left]; intro u h1 h3
        simp only [hS₁, hS₃, mem_filter, mem_univ, true_and] at h1 h3
        exact h3.2.2 h1.2.1)
      (by
        rw [disjoint_left]; intro u h2 h4
        simp only [hS₂, hS₄, mem_filter, mem_univ, true_and] at h2 h4
        exact h4.2 h2.2.1)
      (fun i j k l => k + l ≤ i + j)
    rw [this]
    simp only [fr_h]
  -- the sizes of the four sets
  have hm : 0 < m := by have := e.2; omega
  set k₁₁ := #{u | σ u = s₀ ∧ σ' u = s₀} with hk₁₁
  set k₁₀ := #{u | σ u = s₀ ∧ σ' u ≠ s₀} with hk₁₀
  set k₀₁ := #{u | σ u ≠ s₀ ∧ σ' u = s₀} with hk₀₁
  have hA : 2 * #{u | σ u = s₀} = 2 * m := fr_card_balanced hσ s₀
  have hA' : 2 * #{u | σ' u = s₀} = 2 * m := fr_card_balanced hσ' s₀
  have R1 : #{u | σ u = s₀} = k₁₁ + k₁₀ :=
    fr_card_split (fun u => σ u = s₀) (fun u => σ' u = s₀)
  have R2 : #{u | σ' u = s₀} = k₁₁ + k₀₁ := by
    rw [fr_card_split (fun u => σ' u = s₀) (fun u => σ u = s₀)]
    congr 1 <;> congr 1 <;> ext u <;> simp [and_comm]
  have R3 : #{u | σ u = s₀} + (k₀₁ + #S₄) = 2 * m := by
    have h := fr_card_compl (fun u => σ u = s₀)
    have h' := fr_card_split (fun u => ¬ σ u = s₀) (fun u => σ' u = s₀)
    simp only [Fintype.card_fin] at h
    have e1 : #{u | ¬ σ u = s₀ ∧ σ' u = s₀} = k₀₁ := by congr 1
    have e2 : #{u | ¬ σ u = s₀ ∧ ¬ σ' u = s₀} = #S₄ := by congr 1
    omega
  have R4 : #{v | σ' v ≠ σ v} = k₁₀ + k₀₁ := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, mem_union]
      cases h1 : σ u <;> cases h2 : σ' u <;> cases h3 : s₀ <;> simp
    · rw [disjoint_left]; intro u h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact h2.1 h1.1
  have hS₃le : #S₃ ≤ k₁₀ := card_le_card fun u hu => by
    simp only [hS₃, mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
  set N₂ : Finset (Fin (2 * m)) := {u | H₁ᶜ.Adj e u} with hN₂
  have hdeg : degreeIn H₁ᶜ e = #N₂ := by unfold degreeIn; congr 1; ext u; simp [hN₂]
  have R5 : #N₂ + k₁₁ ≤ #S₁ + 2 * m := by
    have h : #N₂ = #{u | H₁ᶜ.Adj e u ∧ (σ u = s₀ ∧ σ' u = s₀)} +
        #{u | H₁ᶜ.Adj e u ∧ ¬(σ u = s₀ ∧ σ' u = s₀)} :=
      fr_card_split (fun u => H₁ᶜ.Adj e u) (fun u => σ u = s₀ ∧ σ' u = s₀)
    have h1 : #{u | H₁ᶜ.Adj e u ∧ (σ u = s₀ ∧ σ' u = s₀)} = #S₁ := by
      congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hS₁]; tauto
    have h3 : k₁₁ + #{u | ¬(σ u = s₀ ∧ σ' u = s₀)} = 2 * m := by
      have := fr_card_compl (fun u => σ u = s₀ ∧ σ' u = s₀)
      simpa only [Fintype.card_fin] using this
    have h4 : #{u | H₁ᶜ.Adj e u ∧ ¬(σ u = s₀ ∧ σ' u = s₀)} ≤ #{u | ¬(σ u = s₀ ∧ σ' u = s₀)} :=
      card_le_card fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
    omega
  have R6 : #N₂ ≤ #S₁ + #S₂ + m := by
    have h : #N₂ = #{u | H₁ᶜ.Adj e u ∧ σ' u = s₀} + #{u | H₁ᶜ.Adj e u ∧ ¬ σ' u = s₀} :=
      fr_card_split (fun u => H₁ᶜ.Adj e u) (fun u => σ' u = s₀)
    have h1 : #{u | H₁ᶜ.Adj e u ∧ σ' u = s₀} = #S₁ + #S₂ := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hS₁, hS₂, mem_union]
        by_cases hu : σ u = s₀ <;> simp [hu] <;> tauto
      · rw [disjoint_left]; intro u h1 h2
        simp only [hS₁, hS₂, mem_filter, mem_univ, true_and] at h1 h2
        exact h2.1 h1.1
    have h3 : #{u | σ' u = s₀} + #{u | ¬ σ' u = s₀} = 2 * m := by
      have := fr_card_compl (fun u => σ' u = s₀)
      simpa only [Fintype.card_fin] using this
    have h4 : #{u | H₁ᶜ.Adj e u ∧ ¬ σ' u = s₀} ≤ #{u | ¬ σ' u = s₀} :=
      card_le_card fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
    omega
  have R7 : #N₂ + 1 ≤ 2 * m := by
    have : N₂ ⊆ univ.erase e := fun u hu => by
      simp only [hN₂, mem_filter, mem_univ, true_and, SimpleGraph.compl_adj] at hu
      exact mem_erase.2 ⟨Ne.symm hu.1, mem_univ _⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  have hN₂D : (2 * m : ℝ) - D ≤ #N₂ := by
    have := hH e
    rw [hdeg] at this
    have e' : (2 * m : ℝ) * (1 - 2 * C / log (2 * m)) = 2 * m - D := by rw [hD]; ring
    linarith
  have hD1 : 1 ≤ D := by
    have : ((#N₂ + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast R7
    push_cast at this; linarith
  have hκ : (k₁₀ : ℝ) ≤ δ * m := by
    have h1 : k₁₀ = k₀₁ := by omega
    have : ((#{v | σ' v ≠ σ v} : ℕ) : ℝ) = 2 * k₁₀ := by rw [R4, h1]; push_cast; ring
    rw [this] at hagree; linarith
  have hk : k₁₁ + k₁₀ = m := by omega
  have hS₄ : #S₄ + k₁₀ = m := by omega
  have hδ0 : 0 ≤ δ := by
    have : (0 : ℝ) ≤ δ * m := le_trans (Nat.cast_nonneg _) hκ
    exact nonneg_of_mul_nonneg_left this (by exact_mod_cast hm)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hS12 : (m : ℝ) - D ≤ #S₁ + #S₂ := by
    have : ((#N₂ : ℕ) : ℝ) ≤ ((#S₁ + #S₂ + m : ℕ) : ℝ) := by exact_mod_cast R6
    push_cast at this; linarith
  have hS1 : (1 - δ) * m - D ≤ #S₁ := by
    have : ((#N₂ + k₁₁ : ℕ) : ℝ) ≤ ((#S₁ + 2 * m : ℕ) : ℝ) := by exact_mod_cast R5
    have hk' : ((k₁₁ + k₁₀ : ℕ) : ℝ) = m := by exact_mod_cast hk
    push_cast at this hk'; nlinarith
  have hS4R : (1 - δ) * m ≤ #S₄ := by
    have hk' : ((#S₄ + k₁₀ : ℕ) : ℝ) = m := by exact_mod_cast hS₄
    push_cast at hk'; nlinarith
  have h1 : ⌈(1 - δ) * m⌉₊ ≤ #S₄ := Nat.ceil_le.2 hS4R
  have h2 : #S₄ + #S₃ ≤ ⌈(1 - δ) * m⌉₊ + ⌊δ * m⌋₊ := by
    have ha := Nat.le_ceil ((1 - δ) * m)
    have hb := Nat.lt_floor_add_one (δ * m)
    have : (m : ℝ) < ((⌈(1 - δ) * m⌉₊ + ⌊δ * m⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : m < ⌈(1 - δ) * m⌉₊ + ⌊δ * m⌋₊ + 1 := by exact_mod_cast this
    omega
  have h3 : ⌊(1 - δ) * m - D⌋₊ ≤ #S₁ := Nat.floor_le_of_le hS1
  have h4 : ⌊(1 - δ) * m - D⌋₊ + ⌊δ * m - D⌋₊ ≤ #S₁ + #S₂ := by
    have hmD : (1 - δ) * m ≤ m := by nlinarith
    have hmD' : δ * m ≤ m := by nlinarith
    have : ((⌊(1 - δ) * m - D⌋₊ + ⌊δ * m - D⌋₊ : ℕ) : ℝ) ≤ ((#S₁ + #S₂ : ℕ) : ℝ) := by
      push_cast
      rcases le_or_gt 0 ((1 - δ) * m - D) with hX | hX <;>
        rcases le_or_gt 0 (δ * m - D) with hY | hY
      · have := Nat.floor_le hX; have := Nat.floor_le hY; linarith
      · rw [Nat.floor_of_nonpos hY.le]; have := Nat.floor_le hX; push_cast; linarith
      · rw [Nat.floor_of_nonpos hX.le]; have := Nat.floor_le hY; push_cast; linarith
      · rw [Nat.floor_of_nonpos hX.le, Nat.floor_of_nonpos hY.le]; push_cast
        have := Nat.cast_nonneg (α := ℝ) (#S₁); have := Nat.cast_nonneg (α := ℝ) (#S₂); linarith
    exact_mod_cast this
  calc condProb p q σ (fun G => flipLabel (G \ H₁) σ' e ≠ σ e)
      ≤ condProb p q σ (fun G => #{u ∈ S₁ | G.Adj e u} + #{u ∈ S₂ | G.Adj e u} ≤
          #{u ∈ S₄ | G.Adj e u} + #{u ∈ S₃ | G.Adj e u}) := condProb_mono hp hq σ hincl
    _ = tail4 #S₄ #S₃ #S₁ #S₂ p q := hprob
    _ ≤ _ := fr_tail4_le hp hq hqp h1 h2 h3 h4

/-- `rt:g-continuity` (proof of Theorem 4): "`g(α, β, δ')` converges continuously to `f(α, β)`
when `δ' → 0`", and
`γ δ(C) → 0` when `δ(C) → 0`. -/
theorem tendsto_gFun4 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun δ' => gFun4 α β δ') (𝓝 0) (𝓝 (thresholdF α β)) ∧
      Tendsto (fun δ => gammaC δ * δ) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have hP : 0 < α * β := mul_pos hα hβ
    have hS : 0 < √(α * β) := Real.sqrt_pos.2 hP
    have hc : ContinuousAt (fun δ' => gFun4 α β δ') 0 := by
      unfold gFun4
      have h1 : ContinuousAt (fun δ' : ℝ => √(δ' ^ 2 + α * β)) 0 := by fun_prop
      have h2 : ContinuousAt (fun δ' : ℝ =>
          α * β * ((√(δ' ^ 2 + α * β) + δ') / (√(δ' ^ 2 + α * β) - δ'))) 0 := by
        refine continuousAt_const.mul (ContinuousAt.div (h1.add continuousAt_id)
          (h1.sub continuousAt_id) ?_)
        simp [hS.ne']
      have h3 : ContinuousAt (fun δ' : ℝ =>
          Real.log (α * β * ((√(δ' ^ 2 + α * β) + δ') / (√(δ' ^ 2 + α * β) - δ')))) 0 := by
        refine h2.log ?_
        simp [hS.ne', hP.ne']
      exact ((continuousAt_const.sub h1).sub (continuousAt_id.mul continuousAt_const)).add
        ((continuousAt_id.div_const 2).mul h3)
    have := hc.tendsto
    convert this using 2
    simp [gFun4, thresholdF]
  · have hev : (fun δ => gammaC δ * δ) =ᶠ[𝓝[>] 0] fun δ => (√(Real.log δ⁻¹))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : (δ : ℝ) ≠ 0 := (Set.mem_Ioi.1 hδ).ne'
      simp only [gammaC, one_div]
      field_simp
    rw [tendsto_congr' hev]
    refine tendsto_inv_atTop_zero.comp ?_
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

private theorem fr_sum_binPMF (N : ℕ) (r : ℝ) : ∑ j ∈ range (N + 1), binPMF N r j = 1 := by
  have h := add_pow r (1 - r) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  unfold binPMF; ring

/-- `P(X ≥ Y) ≥ 1/2` for independent identically distributed `X, Y ∼ Bin(b, p)`. -/
private theorem fr_tail4_half (b : ℕ) (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ 2 * tail4 0 b b 0 p q := by
  have hπ := fr_binPMF_nonneg hp b
  have hS : tail4 0 b b 0 p q =
      ∑ j ∈ range (b + 1), ∑ k ∈ range (b + 1),
        if k ≤ j then binPMF b p j * binPMF b p k else 0 := by
    unfold tail4
    simp only [zero_add, range_one, sum_singleton, binPMF, Nat.choose_zero_right, pow_zero,
      Nat.sub_zero, Nat.cast_one, one_mul, mul_one, add_zero]
  have hS' : ∑ j ∈ range (b + 1), ∑ k ∈ range (b + 1),
      (if k ≤ j then binPMF b p j * binPMF b p k else 0) =
      ∑ j ∈ range (b + 1), ∑ k ∈ range (b + 1),
        if j ≤ k then binPMF b p j * binPMF b p k else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hsum : (∑ j ∈ range (b + 1), ∑ k ∈ range (b + 1), binPMF b p j * binPMF b p k) = 1 := by
    rw [← sum_mul_sum, fr_sum_binPMF, one_mul]
  have hle : ∑ j ∈ range (b + 1), ∑ k ∈ range (b + 1), binPMF b p j * binPMF b p k ≤
      ∑ j ∈ range (b + 1), ∑ k ∈ range (b + 1),
        ((if k ≤ j then binPMF b p j * binPMF b p k else 0) +
          (if j ≤ k then binPMF b p j * binPMF b p k else 0)) := by
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    have := mul_nonneg (hπ j) (hπ k)
    split_ifs with h1 h2 h2 <;> linarith
  simp only [sum_add_distrib] at hle
  rw [← hS', ← hS, hsum] at hle
  linarith

/-- `D = 2Cn/log n ≥ 1` when the complement of `H₁` has the degrees of `rt:degH2`. -/
private theorem fr_D_ge_one {m : ℕ} (hm : 0 < m) {C : ℝ} (H₁ : SimpleGraph (Fin (2 * m)))
    (hH : ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn H₁ᶜ v : ℝ)) :
    1 ≤ 2 * C * (2 * m) / log (2 * m) := by
  classical
  have v : Fin (2 * m) := ⟨0, by omega⟩
  have h := hH v
  have hle : degreeIn H₁ᶜ v + 1 ≤ 2 * m := by
    unfold degreeIn
    calc _ + 1 ≤ #(univ.erase v) + 1 := by
          gcongr
          intro u hu
          simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj] at hu
          exact mem_erase.2 ⟨Ne.symm hu.1, mem_univ _⟩
      _ = 2 * m := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  have : ((degreeIn H₁ᶜ v + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at this
  have e' : (2 * m : ℝ) * (1 - 2 * C / log (2 * m)) = 2 * m - 2 * C * (2 * m) / log (2 * m) := by
    ring
  linarith

open Classical in
/-- **Eq. (25)** (`fail:last`), the union bound: under the conditions of Eq. (23), the probability
that some vertex is mislabelled after the flips is at most `n` times the probability of Lemma 9.
With Lemma 9 it is the bound by powers of `n` of the paper (`eq25_rate`).
For `δ > 1`, which a fraction `δ(C)` excludes, the right side is at least `1`. -/
theorem eq25 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {m : ℕ} {δ C : ℝ}
    (σ : Fin (2 * m) → Bool) (hσ : σ ∈ balancedLabellings (2 * m)) (σ' : Fin (2 * m) → Bool)
    (hσ' : σ' ∈ balancedLabellings (2 * m))
    (hagree : (#{v | σ' v ≠ σ v} : ℝ) ≤ δ * (2 * m))
    (H₁ : SimpleGraph (Fin (2 * m)))
    (hH : ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn H₁ᶜ v : ℝ)) :
    condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) σ
        (fun G => ∃ e, flipLabel (G \ H₁) σ' e ≠ σ e) ≤
      2 * m * tail4 ⌈(1 - δ) * m⌉₊ ⌊δ * m⌋₊ ⌊(1 - δ) * m - 2 * C * (2 * m) / log (2 * m)⌋₊
        ⌊δ * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) := by
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hqp := edgeProb_mono_of_le hβ hβα.le (2 * m)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (fun G : SimpleGraph (Fin (2 * 0)) => ∃ e, flipLabel (G \ H₁) σ' e ≠ σ e) =
        fun _ => False := by
      funext G; simp only [eq_iff_iff, iff_false, not_exists]; intro e; exact absurd e.2 (by simp)
    rw [this]
    simp [condProb]
  rcases le_or_gt δ 1 with hδ | hδ
  · -- the union bound over the vertices (Eq. (25))
    have hev : (fun G : SimpleGraph (Fin (2 * m)) => ∃ e, flipLabel (G \ H₁) σ' e ≠ σ e) =
        fun G => ∃ e ∈ (univ : Finset (Fin (2 * m))), flipLabel (G \ H₁) σ' e ≠ σ e := by
      funext G; simp
    rw [hev]
    refine (condProb_exists_le hp hq σ univ _).trans ?_
    refine (sum_le_sum fun e _ => eq23 hβ hβα hδ σ hσ σ' hσ' hagree H₁ hH e).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_rfl
  · -- for `δ > 1` the bound is at least `1`
    set D := 2 * C * (2 * m) / log (2 * m)
    have hD : 1 ≤ D := fr_D_ge_one hm H₁ hH
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have ha : ⌈(1 - δ) * m⌉₊ = 0 := Nat.ceil_eq_zero.2 (by nlinarith)
    have hc : ⌊(1 - δ) * m - D⌋₊ = 0 := Nat.floor_of_nonpos (by nlinarith)
    have hbd : ⌊δ * m - D⌋₊ ≤ ⌊δ * m⌋₊ := Nat.floor_le_floor (by linarith)
    rw [ha, hc]
    have h1 := fr_tail4_le (a := 0) (b := ⌊δ * m⌋₊) (c := 0) (d := ⌊δ * m - D⌋₊)
      (a' := 0) (b' := ⌊δ * m⌋₊) (c' := ⌊δ * m⌋₊) (d' := 0) hp hq hqp le_rfl le_rfl
      (Nat.zero_le _) (by omega)
    have h2 := fr_tail4_half ⌊δ * m⌋₊ _ (edgeProb β (2 * m)) hp
    have h3 := condProb_le_one hp hq σ (fun G => ∃ e, flipLabel (G \ H₁) σ' e ≠ σ e)
    have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

/-- **Eq. (25)** (`fail:last`), with the bound (24) of Lemma 9: for `δ` small enough, `C > 0` and `n`
large, under the conditions of Eq. (23), the probability that some vertex is mislabelled after the
flips is at most `n^{1 - g(α, β, -γδ) + o(1)} + n^{-Ω(1)}`. -/
theorem eq25_rate {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∀ C : ℝ, 0 < C → ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ m : ℕ in atTop, ∀ σ ∈ balancedLabellings (2 * m), ∀ σ' ∈ balancedLabellings (2 * m),
        (#{v | σ' v ≠ σ v} : ℝ) ≤ δ * (2 * m) → ∀ H₁ : SimpleGraph (Fin (2 * m)),
        (∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn H₁ᶜ v : ℝ)) →
        condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) σ
            (fun G => ∃ e, flipLabel (G \ H₁) σ' e ≠ σ e) ≤
          (2 * m : ℝ) ^ (1 - (gFun4 α β (-(gammaC δ * δ)) - η)) + (2 * m : ℝ) ^ (-κ) := by
  obtain ⟨δ₀, hδ₀, h9⟩ := lemma9 hβ hβα
  refine ⟨δ₀, hδ₀, fun δ hδ C hC => ?_⟩
  obtain ⟨κ, hκ, h9⟩ := h9 δ hδ C hC
  refine ⟨κ, hκ, fun η hη => ?_⟩
  filter_upwards [h9 η hη, eventually_ge_atTop 1] with m hm hm1 σ hσ σ' hσ' hagree H₁ hH
  have hn : (0 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  refine (eq25 hβ.le hβα σ hσ σ' hσ' hagree H₁ hH).trans
    ((mul_le_mul_of_nonneg_left hm hn.le).trans (le_of_eq ?_))
  rw [mul_add, sub_eq_add_neg 1, Real.rpow_add hn, Real.rpow_one,
    show -κ = 1 + -(1 + κ) by ring, Real.rpow_add hn, Real.rpow_one]

/-! ### Theorem 4 -/

/-- The local improvement commutes with complementing its input: the flipped vertices and the
balance rule do not depend on the names of the two communities. -/
private theorem fr_localImprovement_not {n : ℕ} (G₂ : SimpleGraph (Fin n)) (σ' : Fin n → Bool) :
    localImprovement G₂ (fun v => !σ' v) = fun v => !localImprovement G₂ σ' v := by
  classical
  have hF : flippedVertices G₂ (fun v => !σ' v) = flippedVertices G₂ σ' := by
    ext v
    simp only [flippedVertices, mem_filter, mem_univ, true_and, Bool.not_inj_iff, ne_eq]
  have h1 : #{v ∈ flippedVertices G₂ σ' | (!σ' v) = true} =
      #{v ∈ flippedVertices G₂ σ' | σ' v = false} := by
    congr 1
  have h2 : #{v ∈ flippedVertices G₂ σ' | (!σ' v) = false} =
      #{v ∈ flippedVertices G₂ σ' | σ' v = true} := by
    congr 1; ext v; simp
  unfold localImprovement
  rw [hF]
  simp only [h1, h2]
  by_cases hc : #{v ∈ flippedVertices G₂ σ' | σ' v = true} =
      #{v ∈ flippedVertices G₂ σ' | σ' v = false}
  · rw [ite_eq_left hc.symm, ite_eq_left hc]
    funext v; split_ifs <;> rfl
  · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc]

open Classical in
/-- The output of the partial recovery, or its complement, whichever agrees with `σ` on more
vertices. -/
private noncomputable def fr_pick {n : ℕ} (σ σ' : Fin n → Bool) : Fin n → Bool :=
  if #{v | σ' v ≠ σ v} ≤ #{v | σ' v = σ v} then σ' else fun v => !σ' v

/-- If the local improvement maps `fr_pick σ σ'` to `σ`, it recovers the partition from `σ'`. -/
private theorem fr_samePartition_of {n : ℕ} (σ σ' : Fin n → Bool) (G₂ : SimpleGraph (Fin n))
    (h : localImprovement G₂ (fr_pick σ σ') = σ) :
    SamePartition σ (localImprovement G₂ σ') := by
  unfold fr_pick at h
  split_ifs at h
  · exact Or.inl h
  · right
    rw [fr_localImprovement_not] at h
    funext v
    have := congrFun h v
    rw [← this, Bool.not_not]

open Classical in
/-- A balanced partial recovery correct on `(1 - δ) n` vertices up to a global flip gives a
balanced labelling that differs from `σ` on at most `δ n` vertices. -/
private theorem fr_pick_good {m : ℕ} (σ σ' : Fin (2 * m) → Bool)
    (hσ' : σ' ∈ balancedLabellings (2 * m)) {δ : ℝ}
    (hag : (1 - δ) * (2 * m : ℝ) ≤ agreement σ σ') :
    fr_pick σ σ' ∈ balancedLabellings (2 * m) ∧
      (#{v | fr_pick σ σ' v ≠ σ v} : ℝ) ≤ δ * (2 * m) := by
  have htot : #{v | σ' v = σ v} + #{v | ¬ σ' v = σ v} = 2 * m := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  unfold agreement at hag
  unfold fr_pick
  split_ifs with hc
  · refine ⟨hσ', ?_⟩
    rw [max_eq_left hc] at hag
    have : ((#{v | σ' v = σ v} + #{v | ¬ σ' v = σ v} : ℕ) : ℝ) = 2 * m := by
      rw [htot]; push_cast; ring
    push_cast at this
    linarith
  · refine ⟨?_, ?_⟩
    · simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ' ⊢
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
        (fun v => σ' v = true)
      simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
      have e : #{v | (!σ' v) = true} = #{v | σ' v = false} := by
        congr 1
      omega
    · rw [max_eq_right (le_of_lt (not_le.1 hc))] at hag
      have e : #{v | (!σ' v) ≠ σ v} = #{v | σ' v = σ v} := by
        congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
        cases σ' v <;> cases σ v <;> simp
      rw [e]
      have : ((#{v | σ' v = σ v} + #{v | ¬ σ' v = σ v} : ℕ) : ℝ) = 2 * m := by
        rw [htot]; push_cast; ring
      push_cast at this
      linarith

open Classical in
/-- The probability of an event of `(G, H₁)` given the labelling `σ`, with `G` from the model and
`H₁` an independent Erdős–Rényi graph with edge probability `r`. -/
private noncomputable def fr_Q {n : ℕ} (p q r : ℝ) (σ : Fin n → Bool)
    (E : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
    if E G H then graphProb p q σ G * graphProb r r σ H else 0

private theorem fr_sbmERProb_eq {n : ℕ} (p q r : ℝ)
    (E : (Fin n → Bool) → SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) :
    sbmERProb n p q r E = (∑ σ ∈ balancedLabellings n, fr_Q p q r σ (E σ)) /
      #(balancedLabellings n) := rfl

private theorem fr_Q_add_not {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (E : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) :
    fr_Q p q r σ E + fr_Q p q r σ (fun G H => ¬ E G H) = 1 := by
  classical
  have h1 : ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
      graphProb p q σ G * graphProb r r σ H = 1 := by
    rw [← sum_mul_sum, sum_graphProb hp hq, sum_graphProb hr hr, one_mul]
  rw [← h1]
  unfold fr_Q
  rw [← sum_add_distrib]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun H _ => ?_
  by_cases h : E G H <;> simp [h]

private theorem fr_Q_mono {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    {E E' : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop} (h : ∀ G H, E G H → E' G H) :
    fr_Q p q r σ E ≤ fr_Q p q r σ E' := by
  classical
  unfold fr_Q
  refine sum_le_sum fun G _ => sum_le_sum fun H _ => ?_
  have := mul_nonneg (graphProb_nonneg hp hq σ G) (graphProb_nonneg hr hr σ H)
  split_ifs with h1 h2 <;> first | exact le_rfl | exact this | exact absurd (h G H h1) h2

private theorem fr_Q_or_le {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (E E' : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) :
    fr_Q p q r σ (fun G H => E G H ∨ E' G H) ≤ fr_Q p q r σ E + fr_Q p q r σ E' := by
  classical
  unfold fr_Q
  rw [← sum_add_distrib]
  refine sum_le_sum fun G _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun H _ => ?_
  have := mul_nonneg (graphProb_nonneg hp hq σ G) (graphProb_nonneg hr hr σ H)
  by_cases h1 : E G H <;> by_cases h2 : E' G H <;> simp [h1, h2, this]

/-- An event of `H₁` alone has its probability under the Erdős–Rényi graph, whatever the
labelling. -/
private theorem fr_Q_of_H {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ τ : Fin n → Bool) (E : SimpleGraph (Fin n) → Prop) :
    fr_Q p q r σ (fun _ H => E H) = condProb r r τ E := by
  classical
  have hσ : ∀ H, graphProb r r σ H = graphProb r r τ H := by
    intro H; unfold graphProb
    refine prod_congr rfl fun u _ => prod_congr rfl fun w _ => ?_
    split_ifs <;> rfl
  unfold fr_Q condProb
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  by_cases h : E H
  · simp only [h, ite_true, ← sum_mul, sum_graphProb hp hq, one_mul, hσ]
  · simp [h]

open Classical in
/-- Given `H`, the parts `G ⊓ H` and `G \ H` of a graph `G` of the model are independent: they are
made of disjoint sets of pairs. -/
private theorem fr_indep {n : ℕ} {p q : ℝ} (σ : Fin n → Bool) (H : SimpleGraph (Fin n))
    (A B : SimpleGraph (Fin n) → Prop) :
    condProb p q σ (fun G => A (G ⊓ H) ∧ B (G \ H)) =
      condProb p q σ (fun G => A (G ⊓ H)) * condProb p q σ (fun G => B (G \ H)) := by
  have hEH : edgePairs H ⊆ pairs n := edgePairs_subset H
  have hdisj : Disjoint (edgePairs H) (pairs n \ edgePairs H) := disjoint_sdiff
  have hmem : ∀ s ⊆ pairs n, ∀ x, x ∈ s ↔ x.1 < x.2 ∧ (graphOfPairs s).Adj x.1 x.2 := by
    intro s hs x; rw [← mem_edgePairs, edgePairs_graphOfPairs hs]
  have hinf : ∀ s ⊆ pairs n, graphOfPairs s ⊓ H = graphOfPairs (s ∩ edgePairs H) := by
    intro s hs
    rw [← graphOfPairs_edgePairs (graphOfPairs s ⊓ H)]
    congr 1; ext x
    simp only [mem_edgePairs, SimpleGraph.inf_adj, mem_inter, hmem s hs]
    tauto
  have hsd : ∀ s ⊆ pairs n,
      graphOfPairs s \ H = graphOfPairs (s ∩ (pairs n \ edgePairs H)) := by
    intro s hs
    rw [← graphOfPairs_edgePairs (graphOfPairs s \ H)]
    congr 1; ext x
    simp only [mem_edgePairs, SimpleGraph.sdiff_adj, mem_inter, Finset.mem_sdiff, hmem s hs,
      mem_pairs]
    tauto
  set w := pairWeight p q σ
  have hform : ∀ E : SimpleGraph (Fin n) → Prop, condProb p q σ E =
      ∑ s ∈ (pairs n).powerset, subsetWeight w (pairs n) s *
        (if E (graphOfPairs s) then 1 else 0) := by
    intro E
    unfold condProb
    rw [sum_graphs]
    refine sum_congr rfl fun s hs => ?_
    rw [graphProb_graphOfPairs p q σ (mem_powerset.1 hs)]
    simp only [subsetWeight, w]
    split_ifs <;> ring
  set P₁ := edgePairs H
  set P₂ := pairs n \ edgePairs H
  set x : Finset (Fin n × Fin n) → ℝ := fun a => if A (graphOfPairs a) then 1 else 0
  set y : Finset (Fin n × Fin n) → ℝ := fun b => if B (graphOfPairs b) then 1 else 0
  have hsplit := fun (F : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) → ℝ) =>
    fr_sum_split w hdisj hEH sdiff_subset F
  have e1 : condProb p q σ (fun G => A (G ⊓ H) ∧ B (G \ H)) =
      ∑ a ∈ P₁.powerset, subsetWeight w P₁ a *
        ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * (x a * y b) := by
    rw [hform, ← hsplit]
    refine sum_congr rfl fun s hs => ?_
    rw [hinf s (mem_powerset.1 hs), hsd s (mem_powerset.1 hs)]
    simp only [x, y]
    split_ifs <;> simp_all
  have e2 : condProb p q σ (fun G => A (G ⊓ H)) =
      ∑ a ∈ P₁.powerset, subsetWeight w P₁ a * ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * x a := by
    rw [hform, ← hsplit (fun a _ => x a)]
    refine sum_congr rfl fun s hs => ?_
    rw [hinf s (mem_powerset.1 hs)]
  have e3 : condProb p q σ (fun G => B (G \ H)) =
      ∑ a ∈ P₁.powerset, subsetWeight w P₁ a * ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * y b := by
    rw [hform, ← hsplit (fun _ b => y b)]
    refine sum_congr rfl fun s hs => ?_
    rw [hsd s (mem_powerset.1 hs)]
  have h1 := sum_subsetWeight w P₁
  have h2 := sum_subsetWeight w P₂
  have e4 : ∀ a, ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * (x a * y b) =
      x a * ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * y b := by
    intro a; rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  have e5 : ∀ a, ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * x a = x a := by
    intro a; rw [← sum_mul, h2, one_mul]
  have e6 : ∑ a ∈ P₁.powerset, subsetWeight w P₁ a *
      ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * y b =
      ∑ b ∈ P₂.powerset, subsetWeight w P₂ b * y b := by
    rw [← sum_mul, h1, one_mul]
  rw [e1, e2, e3]
  simp only [e4, e5]
  rw [e6, sum_mul]
  refine sum_congr rfl fun a _ => by ring

private theorem fr_condProb_false {n : ℕ} (p q : ℝ) (σ : Fin n → Bool)
    {E : SimpleGraph (Fin n) → Prop} (h : ∀ G, ¬ E G) : condProb p q σ E = 0 := by
  classical
  unfold condProb
  exact sum_eq_zero fun G _ => by simp [h G]

private theorem fr_tail4_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (a b c d : ℕ) : 0 ≤ tail4 a b c d p q := by
  unfold tail4
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => ?_
  have := mul_nonneg (mul_nonneg (mul_nonneg (fr_binPMF_nonneg hq a i) (fr_binPMF_nonneg hp b j))
    (fr_binPMF_nonneg hp c k)) (fr_binPMF_nonneg hq d l)
  split_ifs <;> first | exact this | exact le_rfl

open Classical in
/-- Eq. (25) given `H₁`, averaged over the output of the partial recovery on `G₁ = G ⊓ H₁`: the
probability that this output is good and that some vertex is mislabelled after the flips on
`G₂ = G \ H₁` is at most `n` times the probability of Lemma 9, since `G₁` and `G₂` are
independent given `H₁`. -/
private theorem fr_flips_fail {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {m : ℕ} {δ δ' C : ℝ}
    (hδ : δ ≤ δ') (σ : Fin (2 * m) → Bool)
    (PRm : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool) (H₁ : SimpleGraph (Fin (2 * m)))
    (hσ : σ ∈ balancedLabellings (2 * m))
    (hH : ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn H₁ᶜ v : ℝ)) :
    condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) σ
        (fun G => (PRm (G ⊓ H₁) ∈ balancedLabellings (2 * m) ∧
            (1 - δ) * (2 * m : ℝ) ≤ agreement σ (PRm (G ⊓ H₁))) ∧
          ∃ e, flipLabel (G \ H₁) (fr_pick σ (PRm (G ⊓ H₁))) e ≠ σ e) ≤
      2 * m * tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊ ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
        ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) := by
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  set p := edgeProb α (2 * m)
  set q := edgeProb β (2 * m)
  set T := 2 * m * tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊
    ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
    ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ p q with hT
  have hT0 : 0 ≤ T := mul_nonneg (by positivity) (fr_tail4_nonneg hp hq _ _ _ _)
  set good : SimpleGraph (Fin (2 * m)) → Prop := fun K => PRm K ∈ balancedLabellings (2 * m) ∧
    (1 - δ) * (2 * m : ℝ) ≤ agreement σ (PRm K)
  set A : (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) → Prop :=
    fun τ K => fr_pick σ (PRm K) = τ ∧ good K
  set B : (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) → Prop :=
    fun τ K => ∃ e, flipLabel K τ e ≠ σ e
  have hincl : ∀ G : SimpleGraph (Fin (2 * m)), (good (G ⊓ H₁) ∧
      ∃ e, flipLabel (G \ H₁) (fr_pick σ (PRm (G ⊓ H₁))) e ≠ σ e) →
      ∃ τ ∈ (univ : Finset (Fin (2 * m) → Bool)), A τ (G ⊓ H₁) ∧ B τ (G \ H₁) := by
    intro G ⟨hg, hf⟩
    exact ⟨fr_pick σ (PRm (G ⊓ H₁)), mem_univ _, ⟨rfl, hg⟩, hf⟩
  have hterm : ∀ τ, condProb p q σ (fun G => A τ (G ⊓ H₁) ∧ B τ (G \ H₁)) ≤
      condProb p q σ (fun G => fr_pick σ (PRm (G ⊓ H₁)) = τ) * T := by
    intro τ
    rw [fr_indep σ H₁ (A τ) (B τ)]
    by_cases hex : ∃ G : SimpleGraph (Fin (2 * m)), A τ (G ⊓ H₁)
    · obtain ⟨G₀, hτ, hg⟩ := hex
      have hgood := fr_pick_good σ (PRm (G₀ ⊓ H₁)) hg.1 hg.2
      rw [hτ] at hgood
      have hagree : (#{v | τ v ≠ σ v} : ℝ) ≤ δ' * (2 * m) :=
        hgood.2.trans (mul_le_mul_of_nonneg_right hδ (by positivity))
      have h25 := eq25 hβ hβα σ hσ τ hgood.1 hagree H₁ hH
      refine mul_le_mul (condProb_mono hp hq σ fun G h => h.1) h25
        (condProb_nonneg hp hq σ _) (condProb_nonneg hp hq σ _)
    · push Not at hex
      rw [fr_condProb_false p q σ hex, zero_mul]
      exact mul_nonneg (condProb_nonneg hp hq σ _) hT0
  have hsum : ∑ τ : Fin (2 * m) → Bool,
      condProb p q σ (fun G => fr_pick σ (PRm (G ⊓ H₁)) = τ) = 1 := by
    unfold condProb
    rw [sum_comm]
    rw [← sum_graphProb hp hq σ]
    refine sum_congr rfl fun G _ => ?_
    beta_reduce
    rw [Fintype.sum_eq_single (fr_pick σ (PRm (G ⊓ H₁))) fun τ hτ => by simp [Ne.symm hτ]]
    simp
  calc condProb p q σ (fun G => good (G ⊓ H₁) ∧
        ∃ e, flipLabel (G \ H₁) (fr_pick σ (PRm (G ⊓ H₁))) e ≠ σ e)
      ≤ condProb p q σ (fun G => ∃ τ ∈ (univ : Finset (Fin (2 * m) → Bool)),
          A τ (G ⊓ H₁) ∧ B τ (G \ H₁)) := condProb_mono hp hq σ hincl
    _ ≤ ∑ τ : Fin (2 * m) → Bool, condProb p q σ (fun G => A τ (G ⊓ H₁) ∧ B τ (G \ H₁)) :=
        condProb_exists_le hp hq σ univ _
    _ ≤ ∑ τ : Fin (2 * m) → Bool, condProb p q σ (fun G => fr_pick σ (PRm (G ⊓ H₁)) = τ) * T :=
        sum_le_sum fun τ _ => hterm τ
    _ = T := by rw [← sum_mul, hsum, one_mul]

private theorem fr_Q_nonneg {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool)
    (E : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) : 0 ≤ fr_Q p q r σ E := by
  classical
  unfold fr_Q
  refine sum_nonneg fun G _ => sum_nonneg fun H _ => ?_
  have := mul_nonneg (graphProb_nonneg hp hq σ G) (graphProb_nonneg hr hr σ H)
  split_ifs <;> first | exact this | exact le_rfl

open Classical in
/-- The third term of the failure of the algorithm: `H₂` has the degrees of `rt:degH2`, the partial
recovery on `G₁` is good, and some vertex is mislabelled after the flips. -/
private theorem fr_Q_flips {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {m : ℕ} {δ δ' C r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ≤ δ') (σ : Fin (2 * m) → Bool)
    (hσ : σ ∈ balancedLabellings (2 * m))
    (PRm : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool) :
    fr_Q (edgeProb α (2 * m)) (edgeProb β (2 * m)) r σ
        (fun G H => (∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ)) ∧
          (PRm (G ⊓ H) ∈ balancedLabellings (2 * m) ∧
            (1 - δ) * (2 * m : ℝ) ≤ agreement σ (PRm (G ⊓ H))) ∧
          ∃ e, flipLabel (G \ H) (fr_pick σ (PRm (G ⊓ H))) e ≠ σ e) ≤
      2 * m * tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊ ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
        ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) := by
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  set p := edgeProb α (2 * m)
  set q := edgeProb β (2 * m)
  set T := 2 * m * tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊
    ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
    ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ p q
  have hT0 : 0 ≤ T := mul_nonneg (by positivity) (fr_tail4_nonneg hp hq _ _ _ _)
  set Hgood : SimpleGraph (Fin (2 * m)) → Prop :=
    fun H => ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ)
  set F : SimpleGraph (Fin (2 * m)) → SimpleGraph (Fin (2 * m)) → Prop := fun G H =>
    (PRm (G ⊓ H) ∈ balancedLabellings (2 * m) ∧
      (1 - δ) * (2 * m : ℝ) ≤ agreement σ (PRm (G ⊓ H))) ∧
    ∃ e, flipLabel (G \ H) (fr_pick σ (PRm (G ⊓ H))) e ≠ σ e
  have e1 : fr_Q p q r σ (fun G H => Hgood H ∧ F G H) =
      ∑ H : SimpleGraph (Fin (2 * m)),
        if Hgood H then graphProb r r σ H * condProb p q σ (fun G => F G H) else 0 := by
    unfold fr_Q condProb
    rw [sum_comm]
    refine sum_congr rfl fun H _ => ?_
    by_cases hH : Hgood H
    · simp only [hH, true_and, ite_true, mul_sum]
      refine sum_congr rfl fun G _ => ?_
      split_ifs <;> ring
    · simp [hH]
  rw [e1]
  calc ∑ H : SimpleGraph (Fin (2 * m)),
        (if Hgood H then graphProb r r σ H * condProb p q σ (fun G => F G H) else 0)
      ≤ ∑ H : SimpleGraph (Fin (2 * m)), graphProb r r σ H * T := by
        refine sum_le_sum fun H _ => ?_
        have hgr := graphProb_nonneg hr hr σ H
        split_ifs with hH
        · exact mul_le_mul_of_nonneg_left (fr_flips_fail hβ hβα hδ σ PRm H hσ hH) hgr
        · exact mul_nonneg hgr hT0
    _ = T := by rw [← sum_mul, sum_graphProb hr hr σ, one_mul]

open Classical in
/-- Given a balanced labelling `σ`, the algorithm fails only if the partial recovery on `G₁` is not
good, or `H₂` has a vertex of small degree, or some vertex is mislabelled after the flips. -/
private theorem fr_fail_le {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {m : ℕ} {δ δ' C : ℝ}
    (hδ : δ ≤ δ') (hC : 0 < C) (σ : Fin (2 * m) → Bool) (hσ : σ ∈ balancedLabellings (2 * m))
    (PRm : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool) :
    1 - fr_Q (edgeProb α (2 * m)) (edgeProb β (2 * m)) (min 1 (C / log (2 * m))) σ
        (fun G H₁ => SamePartition σ (twoStageAlgorithm PRm G H₁)) ≤
      condProb (edgeProb α (2 * m) * min 1 (C / log (2 * m)))
          (edgeProb β (2 * m) * min 1 (C / log (2 * m))) σ
          (fun K => ¬ (PRm K ∈ balancedLabellings (2 * m) ∧
            (1 - δ) * (2 * m : ℝ) ≤ agreement σ (PRm K))) +
        condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m))) (stdLabelling m)
          (fun H => ¬ ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ)) +
        2 * m * tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊ ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
          ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) := by
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hr := fr_r_mem hC m
  set p := edgeProb α (2 * m)
  set q := edgeProb β (2 * m)
  set r := min 1 (C / log (2 * m))
  set good : SimpleGraph (Fin (2 * m)) → Prop := fun K => PRm K ∈ balancedLabellings (2 * m) ∧
    (1 - δ) * (2 * m : ℝ) ≤ agreement σ (PRm K)
  set Hgood : SimpleGraph (Fin (2 * m)) → Prop :=
    fun H => ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ)
  set Fl : SimpleGraph (Fin (2 * m)) → SimpleGraph (Fin (2 * m)) → Prop :=
    fun G H => ∃ e, flipLabel (G \ H) (fr_pick σ (PRm (G ⊓ H))) e ≠ σ e
  have hsum := fr_Q_add_not hp hq hr σ (fun G H₁ => SamePartition σ (twoStageAlgorithm PRm G H₁))
  have hincl : ∀ G H, ¬ SamePartition σ (twoStageAlgorithm PRm G H) →
      ¬ good (G ⊓ H) ∨ (¬ Hgood H ∨ (Hgood H ∧ good (G ⊓ H) ∧ Fl G H)) := by
    intro G H hS
    by_contra hc
    push Not at hc
    obtain ⟨hg, hH, hfl⟩ := hc
    have hfl' := hfl hH hg
    simp only [Fl, not_exists, not_not] at hfl'
    have hpick := fr_pick_good σ (PRm (G ⊓ H)) hg.1 hg.2
    exact hS (fr_samePartition_of σ _ _
      (localImprovement_eq_of_flipLabel_eq σ _ hσ hpick.1 (G \ H) hfl'))
  have h1 := fr_Q_mono hp hq hr σ hincl
  have h2 := fr_Q_or_le hp hq hr σ (fun G H => ¬ good (G ⊓ H))
    (fun G H => ¬ Hgood H ∨ (Hgood H ∧ good (G ⊓ H) ∧ Fl G H))
  have h3 := fr_Q_or_le hp hq hr σ (fun _ H => ¬ Hgood H)
    (fun G H => Hgood H ∧ good (G ⊓ H) ∧ Fl G H)
  have e1 : fr_Q p q r σ (fun G H => ¬ good (G ⊓ H)) =
      condProb (p * r) (q * r) σ (fun K => ¬ good K) :=
    condProb_inf hp hq hr σ (fun K => ¬ good K)
  have e2 : fr_Q p q r σ (fun _ H => ¬ Hgood H) =
      condProb r r (stdLabelling m) (fun H => ¬ Hgood H) :=
    fr_Q_of_H hp hq σ (stdLabelling m) (fun H => ¬ Hgood H)
  have h4 := fr_Q_flips hβ hβα (C := C) hr hδ σ hσ PRm
  linarith

/-- `n x^{-a}` with `n = 2m` is `n^{1 - a}`. -/
private theorem fr_mul_rpow {m : ℕ} (hm : 0 < m) (a : ℝ) :
    (2 * m : ℝ) * (2 * m : ℝ) ^ (-a) = (2 * m : ℝ) ^ (1 - a) := by
  have hn : (0 : ℝ) < 2 * m := by positivity
  rw [sub_eq_add_neg, rpow_add hn, rpow_one]

/-! #### The bound of Lemma 9 at `β = 0`

For `β = 0` the sums `∑ Z_i`, `∑ Z'_i` vanish and the probability of Eq. (23) is
`P(∑_{i ≤ δ n/2} W_i ≥ ∑_{i ≤ (1 - δ) n/2 - 2Cn/log n} W'_i)`. The steps are those of the proof of
Lemma 9: complete the second sum to `n/2` terms, split at `γ δ log n`, bound the sum of the few
terms by the multiplicative Chernoff bound, and the complete sum by the number of its terms times
the largest one. -/

private theorem fr_E_zero_right (N : ℕ) (g : ℕ → ℝ) : fr_E N 0 g = g 0 := by
  unfold fr_E
  rw [sum_eq_single 0]
  · simp [binPMF]
  · intro k _ hk; simp [binPMF, hk]
  · simp

private theorem fr_E_const (N : ℕ) (r a : ℝ) : fr_E N r (fun _ => a) = a := by
  unfold fr_E; rw [← sum_mul, fr_sum_binPMF, one_mul]

private theorem fr_E_add_fun (N : ℕ) (r : ℝ) (g h : ℕ → ℝ) :
    fr_E N r (fun i => g i + h i) = fr_E N r g + fr_E N r h := by
  simpa using fr_E_lin N r 1 1 g h

/-- The sum of independent `Bin(c, r)` and `Bin(e, r)` variables is `Bin(c + e, r)`. -/
private theorem fr_E_add (c e : ℕ) (r : ℝ) (g : ℕ → ℝ) :
    fr_E e r (fun i => fr_E c r (fun k => g (k + i))) = fr_E (c + e) r g := by
  induction e generalizing g with
  | zero => simp [fr_E, binPMF]
  | succ e ih =>
    rw [fr_E_succ, ← Nat.add_assoc, fr_E_succ (c + e), ih, ← ih fun i => g (i + 1)]
    rfl

/-- The first steps of the proof of Lemma 9 at `β = 0`: with the second sum completed to `m`
terms, the probability is at most `P(∑_{i ≤ m} W'_i ≤ K) + P(∑ W_i ≥ K)`, the last sum over the
`b` terms on the left and the `m - c` terms added to the second sum. -/
private theorem fr_tail4_zero_le (a d : ℕ) {b c m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ≤ m) (K : ℝ) :
    tail4 a b c d p 0 ≤ fr_E m p (fun k => if (k : ℝ) ≤ K then 1 else 0) +
      fr_E (b + (m - c)) p (fun k => if K ≤ (k : ℝ) then 1 else 0) := by
  set e := m - c
  have hm : c + e = m := by omega
  have h1 : tail4 a b c d p 0 =
      fr_E e p (fun _ => fr_E b p (fun j => fr_E c p (fun k => if k ≤ j then 1 else 0))) := by
    rw [fr_E_const, fr_tail4_eq, fr_E_zero_right]
    simp only [fr_h, fr_E_zero_right, zero_add, add_zero]
  have h2 : fr_E m p (fun k => if (k : ℝ) ≤ K then 1 else 0) +
      fr_E (b + e) p (fun k => if K ≤ (k : ℝ) then 1 else 0) =
      fr_E e p (fun i => fr_E b p (fun j => fr_E c p (fun k =>
        (if ((k + i : ℕ) : ℝ) ≤ K then 1 else 0) + if K ≤ ((j + i : ℕ) : ℝ) then 1 else 0))) := by
    simp only [fr_E_add_fun, fr_E_const]
    rw [fr_E_add b e p (fun k => if K ≤ (k : ℝ) then 1 else 0),
      fr_E_add c e p (fun k => if (k : ℝ) ≤ K then 1 else 0), hm]
  rw [h1, h2]
  refine fr_E_mono hp fun i => fr_E_mono hp fun j => fr_E_mono hp fun k => ?_
  by_cases hkj : k ≤ j
  · have hkj' : ((k + i : ℕ) : ℝ) ≤ ((j + i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + i ≤ j + i)
    rw [ite_eq_left hkj]
    split_ifs with h3 h4 h4 <;> first | (exfalso; linarith) | norm_num
  · rw [ite_eq_right hkj]
    split_ifs <;> norm_num

/-- The largest term of the lower tail (the bound of Lemma 7 at `q = 0`): for `k ≤ K ≤ μ = m r`,
`C(m, k) r^k (1 - r)^(m - k) ≤ exp(-(μ - K log(e μ/K)) + r K)`, from `C(m, k) ≤ (m e/k)^k`,
`1 - r ≤ e^{-r}` and the convexity of `x log(x/e)`. -/
private theorem fr_lower_term {m k : ℕ} {r K : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K)
    (hKμ : K ≤ m * r) (hk : (k : ℝ) ≤ K) :
    binPMF m r k ≤ exp (K + K * log (m * r / K) - m * r + r * K) := by
  have hμ : 0 < m * r := hK.trans_le hKμ
  have hlogK : 0 ≤ log (m * r / K) := log_nonneg ((one_le_div hK).2 hKμ)
  have hrK : r * k ≤ r * K := mul_le_mul_of_nonneg_left hk hr.1
  rcases lt_or_ge m k with hkm | hkm
  · rw [binPMF, Nat.choose_eq_zero_of_lt hkm]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have h1 : (1 - r) ^ (m - k) ≤ exp (-r) ^ (m - k) :=
    pow_le_pow_left₀ (by linarith [hr.2]) (by linarith [add_one_le_exp (-r)]) _
  rw [← Real.exp_natCast_mul, Nat.cast_sub hkm] at h1
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [binPMF, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    refine h1.trans (exp_le_exp.2 ?_)
    have := mul_nonneg hK.le hlogK
    have := mul_nonneg hr.1 hK.le
    push_cast
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hC := Nat.choose_le_mul_exp_div_pow m k
  have hx : 0 < m * r * exp 1 / k := by positivity
  have hpow : (m * exp 1 / k : ℝ) ^ k * r ^ k = exp (k * log (m * r * exp 1 / k)) := by
    rw [← mul_pow, Real.exp_natCast_mul, exp_log hx]
    congr 1
    ring
  have hlogx : log (m * r * exp 1 / k) = log (m * r) + 1 - log k := by
    rw [log_div (by positivity) hk'.ne', log_mul hμ.ne' (exp_pos 1).ne', log_exp]
  calc binPMF m r k ≤ (m * exp 1 / k : ℝ) ^ k * r ^ k * exp ((m - k) * -r) := by
        rw [binPMF]
        have := hr.1
        have : 0 ≤ 1 - r := by linarith [hr.2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) h1 (by positivity)
          (by positivity)
    _ = exp (k * log (m * r * exp 1 / k) + (m - k) * -r) := by rw [hpow, exp_add]
    _ ≤ _ := by
      refine exp_le_exp.2 ?_
      have hconv := mul_log_div_exp_add_le hk' hK
      rw [log_div hk'.ne' (exp_pos 1).ne', log_div hK.ne' (exp_pos 1).ne', log_exp] at hconv
      rw [log_div hμ.ne' hK.ne'] at hlogK ⊢
      have := mul_le_mul_of_nonneg_right hk hlogK
      rw [hlogx]
      nlinarith

/-- The lower tail of `Bin(m, r)` is at most the number of its terms times the largest one. -/
private theorem fr_lower_le {m : ℕ} {r K : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K)
    (hKμ : K ≤ m * r) :
    fr_E m r (fun k => if (k : ℝ) ≤ K then 1 else 0) ≤
      (K + 1) * exp (K + K * log (m * r / K) - m * r + r * K) := by
  unfold fr_E
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ _ fun k hk => fr_lower_term hr hK hKμ (mem_filter.1 hk).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hsub : {k ∈ range (m + 1) | ((k : ℕ) : ℝ) ≤ K} ⊆ range (⌊K⌋₊ + 1) := fun k hk =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.1 hk).2))
  have := card_le_card hsub
  rw [card_range] at this
  calc ((#{k ∈ range (m + 1) | ((k : ℕ) : ℝ) ≤ K} : ℕ) : ℝ) ≤ ((⌊K⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
    _ ≤ K + 1 := by push_cast; linarith [Nat.floor_le hK.le]

/-- The multiplicative Chernoff bound for a sum of at most `N'` terms, `N' r ≤ ν < K`:
`P(Bin(N, r) ≥ K) ≤ (K/(e ν))^{-K}`. -/
private theorem fr_upper_le {N N' : ℕ} {r K ν : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hN : N ≤ N')
    (hμ : 0 < N' * r) (hν : N' * r ≤ ν) (hK : ν < K) :
    fr_E N r (fun k => if K ≤ (k : ℝ) then 1 else 0) ≤ exp (K - K * log (K / ν)) := by
  have hν0 : 0 < ν := hμ.trans_le hν
  have hK0 : 0 < K := hν0.trans hK
  refine (fr_E_le_of_le hr (fun i => ?_) hN).trans
    ((fr_chernoff_exp hr hμ (hν.trans_lt hK)).trans (exp_le_exp.2 ?_))
  · split_ifs with h1 h2 <;> first | exact le_rfl | norm_num
    push_cast at h2; linarith
  · have h1 : log (K / ν) ≤ log (K / (N' * r)) :=
      log_le_log (by positivity) (div_le_div_of_nonneg_left hK0.le hμ hν)
    have := mul_le_mul_of_nonneg_left h1 hK0.le
    linarith

/-- The choice of `δ` at `β = 0`, with `x = γ δ = 1/√(log(1/δ))`: for `δ` small the exponent
`α/2 - x log(e α/(2 x))` of the complete sum (the limit of `g(α, β, -x)` as `β → 0`) and the
exponent `x log(2 x/(3 e α δ))` of the sum of the few terms are larger than `1`. -/
private theorem fr_exists_delta {α : ℝ} (h : 1 < α / 2) :
    ∃ δ x : ℝ, 0 < δ ∧ x = gammaC δ * δ ∧ 0 < x ∧ x ≤ α / 2 ∧
      1 < α / 2 - x - x * log (α / 2 / x) ∧ 1 < x * log (x / (3 * δ * α / 2)) - x := by
  have hα : 0 < α := by linarith
  have hx := (tendsto_gFun4 hα one_pos).2
  -- the exponent of the complete sum tends to `α/2`
  have hG : Tendsto (fun x : ℝ => α / 2 - x - x * log (α / 2) + x * log x) (𝓝 0) (𝓝 (α / 2)) := by
    have hc : Continuous fun x : ℝ => α / 2 - x - x * log (α / 2) + x * log x :=
      (by fun_prop : Continuous fun x : ℝ => α / 2 - x - x * log (α / 2)).add
        Real.continuous_mul_log
    simpa using hc.tendsto 0
  -- the exponent of the sum of the few terms tends to `∞`
  have hR : Tendsto (fun x : ℝ => x * log x - x * log (3 * α / 2) - x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => x * log x - x * log (3 * α / 2) - x :=
      (Real.continuous_mul_log.sub (by fun_prop)).sub continuous_id
    simpa using hc.tendsto 0
  have hS : Tendsto (fun δ : ℝ => √(log δ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  have hS' := hS.atTop_add (hR.comp hx)
  obtain ⟨δ, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hδ⟩ := ((((hG.comp hx).eventually (lt_mem_nhds h)).and
    (hS'.eventually (eventually_gt_atTop 1)) |>.and (hx.eventually (gt_mem_nhds
      (show (0 : ℝ) < α / 2 by linarith)))).and (hS.eventually (eventually_gt_atTop 0))
    |>.and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  set x := gammaC δ * δ with hxdef
  have hxs : x = (√(log δ⁻¹))⁻¹ := by
    rw [hxdef]; simp only [gammaC, one_div]; field_simp
  have hx0 : 0 < x := by rw [hxs]; positivity
  have hxlog : x * log δ⁻¹ = √(log δ⁻¹) := by
    have hl : 0 < log δ⁻¹ := Real.sqrt_pos.1 h4
    rw [hxs, inv_mul_eq_div, div_eq_iff h4.ne', Real.mul_self_sqrt hl.le]
  refine ⟨δ, x, hδ0, rfl, hx0, h3.le, ?_, ?_⟩
  · rw [log_div (by positivity) hx0.ne']
    simp only [Function.comp] at h1
    linarith
  · have e : log (x / (3 * δ * α / 2)) = log x - log (3 * α / 2) + log δ⁻¹ := by
      rw [show x / (3 * δ * α / 2) = x / (3 * α / 2) * δ⁻¹ by field_simp,
        log_mul (by positivity) (by positivity), log_div hx0.ne' (by positivity)]
    simp only [Function.comp] at h2
    rw [e, mul_add, hxlog]
    linarith

/-- `(x L + 1) e^{-a L} + e^{-b L} → 0` as `L → ∞`. -/
private theorem fr_tendsto_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Tendsto (fun L : ℝ => (x * L + 1) * exp (-(a * L)) + exp (-(b * L))) atTop (𝓝 0) := by
  have h1 : ∀ {c : ℝ}, 0 < c → Tendsto (fun L : ℝ => c * L) atTop atTop :=
    fun hc => tendsto_id.const_mul_atTop hc
  have h2 : ∀ {c : ℝ}, 0 < c → Tendsto (fun L : ℝ => exp (-(c * L))) atTop (𝓝 0) :=
    fun hc => tendsto_exp_neg_atTop_nhds_zero.comp (h1 hc)
  have h3 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (h1 ha)
  have h4 := ((h3.const_mul (x / a)).add (h2 ha)).add (h2 hb)
  simp only [mul_zero, add_zero] at h4
  refine h4.congr fun L => ?_
  simp only [Function.comp, pow_one]
  field_simp

/-- The union bound of Eq. (25) tends to `0` at `β = 0`, `f(α, 0) = α/2 > 1`: `n` times the
probability of Lemma 9 is at most `(γ δ log n + 1) n^{1 - α/2 + o_δ(1)} + n^{-Ω(1)}`.

Departure from the paper: Lemma 9 and the function `g` of Eq. (24) contain `log β`, and the paper
does not treat `β = 0` separately. The proof is that of Lemma 9 with the sums `∑ Z_i`, `∑ Z'_i`
equal to `0`: the same split at `γ δ log n` and the same Chernoff bound for the sum of the few
terms; for the complete sum, the number of its terms times the largest one, which Lemma 7
bounds for `β > 0` only and which is a single binomial probability here (`fr_lower_term`). The
sum of the few terms has `δ n + 2Cn/log n + O(1)` terms; the paper bounds it by a sum of `δ n`
terms, and here it is bounded by one of `3 δ n/2` terms. -/
private theorem fr_tail4_lim_zero {α : ℝ} (h : 1 < α / 2) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ C : ℝ, 0 < C → Tendsto (fun m : ℕ => 2 * m *
        tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊ ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
          ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) 0)
        atTop (𝓝 0) := by
  obtain ⟨δ, x, hδ, -, hx0, hxα, hG, hS⟩ := fr_exists_delta h
  have hα : 0 < α := by linarith
  refine ⟨δ, hδ, fun C hC => ?_⟩
  set G := α / 2 - x - x * log (α / 2 / x) with hGdef
  set S := x * log (x / (3 * δ * α / 2)) - x with hSdef
  have hν : 3 * δ * α / 2 < x := by
    by_contra hc
    push Not at hc
    have : log (x / (3 * δ * α / 2)) ≤ 0 :=
      log_nonpos (by positivity) ((div_le_one (by positivity)).2 hc)
    nlinarith
  have hn : Tendsto (fun m : ℕ => (2 * m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hn' : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have hL : Tendsto (fun m : ℕ => log (2 * m : ℝ)) atTop atTop := tendsto_log_atTop.comp hn
  have hlim :=
    (fr_tendsto_exp (a := (G - 1) / 2) (b := S - 1) (by linarith) (by linarith) x).comp hL
  -- `log n / n` is small
  have hε : 0 < (G - 1) / (2 * α * x) := div_pos (by linarith) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun m => mul_nonneg (by positivity)
      (fr_tail4_nonneg (edgeProb_mem_Icc hα.le _) ⟨le_rfl, zero_le_one⟩ _ _ _ _)
  filter_upwards [hn'.eventually (edgeProb_eventually_eq α), hn.eventually (l8_log_le hε),
    hL.eventually (eventually_ge_atTop (8 * C / δ)), hn.eventually (eventually_ge_atTop (4 / δ)),
    eventually_gt_atTop 0] with m hp hlog hLC hmδ hm
  have hpI := edgeProb_mem_Icc hα.le (2 * m)
  rw [hp] at hpI ⊢
  push_cast at hpI ⊢
  set L := log (2 * m : ℝ) with hLdef
  obtain ⟨hL1, hLε⟩ := hlog
  have hL0 : 0 < L := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set p := α * L / (2 * m) with hpdef
  have hp0 : 0 < p := by positivity
  have hmp : m * p = α / 2 * L := by rw [hpdef]; field_simp
  set D := 2 * C * (2 * m) / L with hDdef
  have hD0 : 0 < D := by positivity
  -- `D + 1 ≤ δ m`
  have hD1 : D ≤ δ * m / 2 := by
    rw [div_le_iff₀ hδ] at hLC
    rw [hDdef, div_le_iff₀ hL0]
    nlinarith
  have hδm : 2 ≤ δ * m := by
    rw [div_le_iff₀ hδ] at hmδ
    linarith
  set b := ⌊δ * m⌋₊
  set c := ⌊(1 - δ) * m - D⌋₊
  have hcm : c ≤ m := Nat.floor_le_of_le (by nlinarith)
  -- the number of the few terms
  have hN : b + (m - c) ≤ ⌊3 * δ * m⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (b : ℝ) ≤ δ * m := Nat.floor_le (by positivity)
    have h2 : (1 - δ) * m - D < c + 1 := Nat.lt_floor_add_one _
    push_cast [Nat.cast_sub hcm]
    linarith
  have hN0 : (1 : ℝ) ≤ (⌊3 * δ * m⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (by push_cast; linarith)
  have hKpos : 0 < x * L := by positivity
  have hsplit := fr_tail4_zero_le ⌈(1 - δ) * m⌉₊ ⌊δ * m - D⌋₊ (b := b) hpI hcm (x * L)
  have hlow := fr_lower_le (m := m) hpI hKpos (by rw [hmp]; gcongr)
  have hup := fr_upper_le (K := x * L) (ν := 3 * δ * α / 2 * L) hpI hN (by positivity)
    (by
      have h1 : (⌊3 * δ * m⌋₊ : ℝ) ≤ 3 * δ * m := Nat.floor_le (by positivity)
      calc (⌊3 * δ * m⌋₊ : ℝ) * p ≤ 3 * δ * m * p := by gcongr
        _ = 3 * δ * α / 2 * L := by rw [mul_assoc, hmp]; ring)
    (by gcongr)
  rw [hmp, mul_div_mul_right _ _ hL0.ne'] at hlow
  rw [mul_div_mul_right _ _ hL0.ne'] at hup
  -- the exponents
  have hpx : p * x ≤ (G - 1) / 2 := by
    have : L / (2 * m) ≤ (G - 1) / (2 * α * x) := (div_le_iff₀ (by positivity)).2 hLε
    calc p * x = L / (2 * m) * (α * x) := by rw [hpdef]; ring
      _ ≤ (G - 1) / (2 * α * x) * (α * x) := by gcongr
      _ = (G - 1) / 2 := by field_simp
  have hnexp : (2 * m : ℝ) = exp L := by rw [hLdef, exp_log (by positivity)]
  have e1 : 2 * m * ((x * L + 1) *
      exp (x * L + x * L * log (α / 2 / x) - α / 2 * L + p * (x * L))) ≤
      (x * L + 1) * exp (-((G - 1) / 2 * L)) := by
    rw [hnexp, mul_left_comm, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have := mul_le_mul_of_nonneg_right hpx hL0.le
    rw [hGdef] at this ⊢
    linarith
  have e2 : 2 * m * exp (x * L - x * L * log (x / (3 * δ * α / 2))) = exp (-((S - 1) * L)) := by
    rw [hnexp, ← exp_add, hSdef]
    congr 1; ring
  have hfin := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hlow hup))
    (show (0 : ℝ) ≤ 2 * m by positivity)
  rw [mul_add, e2] at hfin
  exact hfin.trans (add_le_add_left e1 _)

/-- The union bound of Eq. (25) tends to `0`: for `δ` small, `n` times the probability of Lemma 9
tends to `0`, for every `C > 0`. For `β > 0` this is Lemma 9 with the continuity of `g`
(`tendsto_gFun4`): `g(α, β, -γδ) > 1` for `δ` small, since `f(α, β) > 1`. The case `β = 0`, where
`log β` has no meaning, is `fr_tail4_lim_zero`. -/
private theorem fr_tail4_lim {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < thresholdF α β) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ C : ℝ, 0 < C → Tendsto (fun m : ℕ => 2 * m *
        tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊ ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊
          ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)))
        atTop (𝓝 0) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  rcases hβ.lt_or_eq with hβ0 | hβ0
  · obtain ⟨δ₀, hδ₀, H9⟩ := lemma9 hβ0 hβα
    obtain ⟨hg, hγ⟩ := tendsto_gFun4 hα hβ0
    have hcomp : Tendsto (fun δ => gFun4 α β (-(gammaC δ * δ))) (𝓝[>] 0)
        (𝓝 (thresholdF α β)) := by
      have := hγ.neg; rw [neg_zero] at this; exact hg.comp this
    obtain ⟨δ', hδ'g, hδ'⟩ :=
      ((hcomp.eventually (lt_mem_nhds h)).and (Ioo_mem_nhdsGT hδ₀)).exists
    refine ⟨δ', hδ'.1, fun C hC => ?_⟩
    set g := gFun4 α β (-(gammaC δ' * δ'))
    obtain ⟨κ, hκ, H⟩ := H9 δ' hδ' C hC
    have hη : 0 < (g - 1) / 2 := by linarith
    have hx : Tendsto (fun m : ℕ => (2 * m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    have hlim : Tendsto (fun m : ℕ => (2 * m : ℝ) ^ (-((g - 1) / 2)) + (2 * m : ℝ) ^ (-κ))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hη).comp hx).add ((tendsto_rpow_neg_atTop hκ).comp hx)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun m => mul_nonneg (by positivity)
        (fr_tail4_nonneg (edgeProb_mem_Icc hα.le _) (edgeProb_mem_Icc hβ _) _ _ _ _)
    · filter_upwards [H ((g - 1) / 2) hη, eventually_gt_atTop 0] with m hm hm0
      have hn : (0 : ℝ) < 2 * m := by positivity
      refine (mul_le_mul_of_nonneg_left hm hn.le).trans (le_of_eq ?_)
      rw [mul_add, fr_mul_rpow hm0, fr_mul_rpow hm0]
      congr 2 <;> ring
  · subst hβ0
    have h0 : ∀ n : ℕ, edgeProb 0 n = 0 := fun n => by simp [edgeProb]
    simp only [h0]
    exact fr_tail4_lim_zero (by simpa [thresholdF] using h)

/-- **Theorem 4** (`thm:full-recovery`), the statement of `theorem4` of `Abbe2016.MainResults`:
for `α > β ≥ 0` with `f(α, β) > 1` and a partial recovery procedure with the guarantee of
Section VII-B, there is `C` such that the algorithm of Section VII-B recovers the communities with
high probability.

The proof of Section VII-B, for the model with a uniform labelling: given the labelling `σ`, the
algorithm fails only if the partial recovery on `G₁ = G ⊓ H₁` is not good (its probability is that
of the sparse model, `condProb_inf`, which tends to `0` by the guarantee), or `H₂` has a vertex of
small degree (`degree_compl_ge`), or some vertex is mislabelled after the flips; given `H₁`, the
graphs `G₁` and `G₂ = G \ H₁` are independent, so that the last probability is at most `n` times
the probability of Lemma 9 (Eq. (25)), which tends to `0` for `δ(C)` small (`fr_tail4_lim`). When
every vertex ends in its community after the flips, the local improvement returns the communities
from the output of the partial recovery or from its complement
(`localImprovement_eq_of_flipLabel_eq`).

Departure from the paper: the paper bounds the probability of a mislabelled vertex for a fixed
partition `A'`, `B'` and calls the two steps "(almost) independent"; here the bound is averaged
over the output of the partial recovery with the independence of `G₁` and `G₂` given `H₁`
(`fr_indep`, `fr_flips_fail`). The paper names the clusters so that `A'` is close to `A`; here
the output or its complement is close to `σ` (`fr_pick`), and the local improvement commutes with
the complement. The paper applies Lemma 9 at `δ = δ(C)`; here it is applied at a fixed `δ'` with
`δ(C) < δ'`, since the guarantee allows `δ(C) = 0`, where `γ` is not defined. -/
theorem fr_theorem4 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β))
    (PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool)
    (hPR : PartialRecoveryGuarantee α β PR) :
    ∃ C > 0, Tendsto (fun m : ℕ =>
        sbmERProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (min 1 (C / Real.log (2 * m)))
          (fun σ G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁)))
      atTop (𝓝 1) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  obtain ⟨δ', hδ'0, hlim⟩ := fr_tail4_lim hβ hβα h
  obtain ⟨δf, hδf, hev⟩ := hPR
  obtain ⟨C, ⟨hδC, hPRC⟩, hC⟩ :=
    (((hδf.eventually (gt_mem_nhds hδ'0)).and hev).and (eventually_gt_atTop 0)).exists
  refine ⟨C, hC, ?_⟩
  set good : (m : ℕ) → (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) → Prop :=
    fun m σ K => PR C (2 * m) K ∈ balancedLabellings (2 * m) ∧
      (1 - δf C) * (2 * m : ℝ) ≤ agreement σ (PR C (2 * m) K)
  set a : ℕ → ℝ := fun m => sbmProb (2 * m) (edgeProb α (2 * m) * min 1 (C / log (2 * m)))
    (edgeProb β (2 * m) * min 1 (C / log (2 * m))) (fun σ K => ¬ good m σ K)
  set b : ℕ → ℝ := fun m => condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m)))
    (stdLabelling m) (fun H => ¬ ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ))
  set c : ℕ → ℝ := fun m => 2 * m * tail4 ⌈(1 - δ') * m⌉₊ ⌊δ' * m⌋₊
    ⌊(1 - δ') * m - 2 * C * (2 * m) / log (2 * m)⌋₊ ⌊δ' * m - 2 * C * (2 * m) / log (2 * m)⌋₊
    (edgeProb α (2 * m)) (edgeProb β (2 * m))
  have hx : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have hbal : ∀ m : ℕ, (0 : ℝ) < #(balancedLabellings (2 * m)) := fun m => by
    exact_mod_cast card_pos.2 ⟨_, stdLabelling_mem m⟩
  have hpq : ∀ c : ℝ, 0 ≤ c → ∀ᶠ m : ℕ in atTop,
      edgeProb c (2 * m) * min 1 (C / log (2 * m)) = min 1 (C * c / (2 * m)) := by
    intro c hc0
    have hsmall : Tendsto (fun m : ℕ => C * c / (2 * m : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos (α := ℝ)))).const_mul (C * c)
      simpa [div_eq_mul_inv] using this
    filter_upwards [hx.eventually (edgeProb_eventually_eq c), fr_eventually_r hC,
      hsmall.eventually (gt_mem_nhds zero_lt_one)] with m h1 ⟨hm, hL, hmin, _⟩ h3
    rw [h1, hmin, min_eq_right h3.le]
    push_cast
    field_simp
  -- `a m → 0`: the guarantee of the partial recovery, on `G₁`, a graph of the sparse model
  have ha : Tendsto a atTop (𝓝 0) := by
    have hcompl : ∀ m : ℕ, ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
        sbmProb (2 * m) p q (fun σ K => ¬ good m σ K) = 1 - sbmProb (2 * m) p q (good m) := by
      intro m p q hp hq
      rw [sbmProb_eq_sum_condProb, sbmProb_eq_sum_condProb, eq_sub_iff_add_eq, ← add_div,
        ← sum_add_distrib, div_eq_one_iff_eq (hbal m).ne']
      rw [sum_congr rfl fun σ _ => by rw [add_comm, condProb_add_condProb_not hp hq σ],
        sum_const, nsmul_eq_mul, mul_one]
    have hPR' : Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m) * min 1 (C / log (2 * m)))
        (edgeProb β (2 * m) * min 1 (C / log (2 * m))) (good m)) atTop (𝓝 1) := by
      refine hPRC.congr' ?_
      filter_upwards [hpq α hα.le, hpq β hβ] with m h1 h2
      rw [h1, h2]
    have : Tendsto (fun m : ℕ => 1 - sbmProb (2 * m) (edgeProb α (2 * m) * min 1 (C / log (2 * m)))
        (edgeProb β (2 * m) * min 1 (C / log (2 * m))) (good m)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hPR'
      rwa [sub_self] at this
    refine this.congr' (Eventually.of_forall fun m => ?_)
    have hr := fr_r_mem hC m
    have hp := edgeProb_mem_Icc hα.le (2 * m)
    have hq := edgeProb_mem_Icc hβ (2 * m)
    have hpr : edgeProb α (2 * m) * min 1 (C / log (2 * m)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hp.1 hr.1, (mul_le_of_le_one_left hr.1 hp.2).trans hr.2⟩
    have hqr : edgeProb β (2 * m) * min 1 (C / log (2 * m)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hq.1 hr.1, (mul_le_of_le_one_left hr.1 hq.2).trans hr.2⟩
    exact (hcompl m _ _ hpr hqr).symm
  -- `b m → 0`: the degrees of `H₂` (`rt:degH2`)
  have hb : Tendsto b atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (degree_compl_ge hC)
    rw [sub_self] at this
    refine this.congr' (Eventually.of_forall fun m => ?_)
    have hr := fr_r_mem hC m
    have := condProb_add_condProb_not hr hr (stdLabelling m)
      (fun H => ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ))
    simp only [b]
    linarith
  have hc' : Tendsto c atTop (𝓝 0) := hlim C hC
  have hlow : Tendsto (fun m => 1 - (a m + b m + c m)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((ha.add hb).add hc')
    rwa [add_zero, add_zero, sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_)
    (fun m => ?_)
  · have hp := edgeProb_mem_Icc hα.le (2 * m)
    have hq := edgeProb_mem_Icc hβ (2 * m)
    have hr := fr_r_mem hC m
    rw [fr_sbmERProb_eq]
    have hfail : ∀ σ ∈ balancedLabellings (2 * m),
        1 - fr_Q (edgeProb α (2 * m)) (edgeProb β (2 * m)) (min 1 (C / log (2 * m))) σ
          (fun G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁)) ≤
        condProb (edgeProb α (2 * m) * min 1 (C / log (2 * m)))
          (edgeProb β (2 * m) * min 1 (C / log (2 * m))) σ (fun K => ¬ good m σ K) + b m + c m :=
      fun σ hσ => fr_fail_le hβ hβα hδC.le hC σ hσ (PR C (2 * m))
    have hsum := sum_le_sum hfail
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
    have ha' : a m * #(balancedLabellings (2 * m)) = ∑ σ ∈ balancedLabellings (2 * m),
        condProb (edgeProb α (2 * m) * min 1 (C / log (2 * m)))
          (edgeProb β (2 * m) * min 1 (C / log (2 * m))) σ (fun K => ¬ good m σ K) := by
      simp only [a]
      rw [sbmProb_eq_sum_condProb, div_mul_cancel₀ _ (hbal m).ne']
    rw [le_div_iff₀ (hbal m)]
    nlinarith
  · have hp := edgeProb_mem_Icc hα.le (2 * m)
    have hq := edgeProb_mem_Icc hβ (2 * m)
    have hr := fr_r_mem hC m
    rw [fr_sbmERProb_eq, div_le_one (hbal m)]
    calc ∑ σ ∈ balancedLabellings (2 * m), fr_Q (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (min 1 (C / log (2 * m))) σ
          (fun G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁))
        ≤ ∑ σ ∈ balancedLabellings (2 * m), (1 : ℝ) := by
          refine sum_le_sum fun σ _ => ?_
          have h1 := fr_Q_add_not hp hq hr σ
            (fun G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁))
          have h2 := fr_Q_nonneg hp hq hr σ
            (fun G H₁ => ¬ SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁))
          linarith
      _ = #(balancedLabellings (2 * m)) := by rw [sum_const, nsmul_eq_mul, mul_one]

end Abbe2016
