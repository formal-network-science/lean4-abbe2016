module

public import Abbe2016.FullRecovery.SpectralPartition
public import Abbe2016.Model.Measure
public import Abbe2016.Basic.Binomial
public import Abbe2016.External.FeigeOfek2005.SpectralNorm

/-! # Section VII-B: partial recovery by the trimmed spectral partition

The guarantee of `PartialRecoveryGuarantee`, which Section VII-B takes from the literature, holds
for `spectralPartition` with the parameters `a = ⌊C (α + β) / 2⌋` and `D = ⌈20 C α⌉`
(`spectralPartition_guarantee`). The cited theorem of Massoulié (the paper's reference [29]) gives
a partition positively correlated with the communities, not one correct on all but a fraction
`δ(C) → 0` of the vertices; the algorithm and its analysis follow P. Chin, A. Rao, V. Vu,
*Stochastic block model and community detection in sparse graphs: a spectral algorithm with
optimal rate of recovery*, COLT 2015, <https://arxiv.org/abs/1501.05021>.

With `d = C α`, the graph has two properties with high probability, given every labelling:

- fewer than `n / d` vertices have degree larger than `20 d` (`pr_condProb_highDegree_le`), by
  Chernoff's bound for the edges that touch a set of vertices and the union bound over the sets;
- the centred adjacency matrix restricted to any set of vertices of degree at most `21 d` has norm
  at most `c₁ √d` (`pr_condProb_norm_ge`), by the theorem of Feige and Ofek.

Under these two properties the deterministic analysis of the algorithm (`pr_errors_le`) bounds the
fraction of errors by `2 / (C α) + 32 (8 (c₁ √(C α) + 2) / (C (α - β)))² + 1 / C`
(`pr_agreement_ge`), which tends to `0` as `C → ∞` (`pr_tendsto_delta`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ### The vertices of high degree -/

open Classical in
/-- The moment generating function, at `1`, of the number `X` of edges in a set `S` of pairs: if
every pair is an edge with probability at most `r`, then `E e^X ≤ exp(|S| r (e - 1))`. The
expectation is a product over the pairs, whose factors for the pairs of `S` are
`1 + w (e - 1) ≤ exp(r (e - 1))`, `w` the probability of the pair. -/
theorem pr_sum_graphProb_mul_exp_le {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpr : p ≤ r) (hqr : q ≤ r) (σ : Fin n → Bool)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ pairs n) :
    ∑ G : SimpleGraph (Fin n), graphProb p q σ G *
      Real.exp 1 ^ #{x ∈ S | G.Adj x.1 x.2} ≤ Real.exp (#S * (r * (Real.exp 1 - 1))) := by
  set w := pairWeight p q σ with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => by simp only [hw, pairWeight]; split_ifs; exacts [hp.1, hq.1]
  have hwr : ∀ x, w x ≤ r := fun x => by simp only [hw, pairWeight]; split_ifs <;> assumption
  have hr0 : 0 ≤ r := hp.1.trans hpr
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set f : Fin n × Fin n → ℝ := fun x => if x ∈ S then Real.exp 1 else 1 with hf
  rw [sum_graphs]
  calc ∑ s ∈ (pairs n).powerset, graphProb p q σ (graphOfPairs s) *
          Real.exp 1 ^ #{x ∈ S | (graphOfPairs s).Adj x.1 x.2}
      = ∑ s ∈ (pairs n).powerset, (∏ x ∈ s, w x * f x) * ∏ x ∈ pairs n \ s, (1 - w x) := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_powerset] at hs
        have h1 : ({x ∈ S | (graphOfPairs s).Adj x.1 x.2} : Finset _) = {x ∈ s | x ∈ S} := by
          ext x
          have := congrArg (x ∈ ·) (edgePairs_graphOfPairs hs)
          simp only [mem_edgePairs, eq_iff_iff] at this
          simp only [mem_filter, ← this]
          exact ⟨fun h => ⟨⟨mem_pairs.1 (hS h.1), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
        rw [graphProb_graphOfPairs p q σ hs, h1, prod_mul_distrib]
        have h2 : ∏ x ∈ s, f x = Real.exp 1 ^ #{x ∈ s | x ∈ S} := by
          simp only [hf]
          rw [prod_ite, prod_const, prod_const_one, mul_one]
        rw [h2]; ring
    _ = ∏ x ∈ pairs n, (w x * f x + (1 - w x)) := (prod_add _ _ _).symm
    _ ≤ ∏ x ∈ pairs n, (if x ∈ S then Real.exp (r * (Real.exp 1 - 1)) else 1) := by
        refine Finset.prod_le_prod₀ (fun x _ => ?_) fun x _ => ?_
        · have hw1 : w x ≤ 1 := by
            simp only [hw, pairWeight]; split_ifs; exacts [hp.2, hq.2]
          have : 0 ≤ f x := by simp only [hf]; split_ifs <;> positivity
          have := mul_nonneg (hw0 x) this
          linarith
        · simp only [hf]
          split_ifs
          · calc w x * Real.exp 1 + (1 - w x) = w x * (Real.exp 1 - 1) + 1 := by ring
              _ ≤ r * (Real.exp 1 - 1) + 1 := by gcongr; exact hwr x
              _ ≤ _ := Real.add_one_le_exp _
          · simp
    _ = Real.exp (#S * (r * (Real.exp 1 - 1))) := by
        rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter,
          inter_eq_right.2 hS, ← Real.exp_natCast_mul]

open Classical in
/-- Chernoff's bound for the number `X` of edges in a set `S` of pairs, each an edge with
probability at most `r`: for `μ ≥ |S| r`, `P(X ≥ 10 μ) ≤ e^{-8 μ}`. It is Markov's inequality on
`e^X`: `e^{-10 μ} E e^X ≤ exp(-10 μ + (e - 1) μ)`. -/
theorem pr_condProb_edges_le {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpr : p ≤ r) (hqr : q ≤ r) (σ : Fin n → Bool)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ pairs n) {μ : ℝ} (hμ : #S * r ≤ μ) :
    condProb p q σ (fun G => 10 * μ ≤ #{x ∈ S | G.Adj x.1 x.2}) ≤ Real.exp (-(8 * μ)) := by
  have hr0 : 0 ≤ r := hp.1.trans hpr
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  have h1 : condProb p q σ (fun G => 10 * μ ≤ #{x ∈ S | G.Adj x.1 x.2}) ≤
      Real.exp (-(10 * μ)) * ∑ G : SimpleGraph (Fin n), graphProb p q σ G *
        Real.exp 1 ^ #{x ∈ S | G.Adj x.1 x.2} := by
    unfold condProb
    rw [mul_sum]
    refine sum_le_sum fun G _ => ?_
    have h0 := graphProb_nonneg hp hq σ G
    split_ifs with h
    · have h2 : 1 ≤ Real.exp (-(10 * μ)) * Real.exp 1 ^ #{x ∈ S | G.Adj x.1 x.2} := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc graphProb p q σ G = graphProb p q σ G * 1 := (mul_one _).symm
        _ ≤ graphProb p q σ G * (Real.exp (-(10 * μ)) *
              Real.exp 1 ^ #{x ∈ S | G.Adj x.1 x.2}) := by gcongr
        _ = _ := by ring
    · positivity
  refine h1.trans ?_
  calc _ ≤ Real.exp (-(10 * μ)) * Real.exp (#S * (r * (Real.exp 1 - 1))) := by
        gcongr; exact pr_sum_graphProb_mul_exp_le hp hq hpr hqr σ hS
    _ = Real.exp (-(10 * μ) + #S * (r * (Real.exp 1 - 1))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(8 * μ)) := by
        apply Real.exp_le_exp.2
        have he := Real.exp_one_lt_d9
        have he' : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : #S * (r * (Real.exp 1 - 1)) ≤ μ * 2 := by
          calc #S * (r * (Real.exp 1 - 1)) = #S * r * (Real.exp 1 - 1) := by ring
            _ ≤ μ * 2 := by gcongr; linarith
        linarith

open Classical in
/-- The pairs that touch a set `W` of vertices. -/
noncomputable def pr_touching (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  {x ∈ pairs n | x.1 ∈ W ∨ x.2 ∈ W}

/-- At most `|W| n` pairs touch `W`. -/
theorem pr_card_touching_le (W : Finset (Fin n)) : #(pr_touching W) ≤ #W * n := by
  classical
  have h1 : pr_touching W ⊆ (W ×ˢ (univ : Finset (Fin n))).image fun x => sortPair x.1 x.2 := by
    intro x hx
    simp only [pr_touching, mem_filter, mem_pairs] at hx
    rw [mem_image]
    rcases hx.2 with h | h
    · exact ⟨(x.1, x.2), by simp [h], sortPair_of_lt hx.1⟩
    · exact ⟨(x.2, x.1), by simp [h], sortPair_of_gt hx.1⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product, card_univ, Fintype.card_fin]

open Classical in
/-- The degrees of the vertices of `W` sum to at most twice the number of edges that touch `W`. -/
theorem pr_sum_degree_le (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    ∑ v ∈ W, #{u | G.Adj v u} ≤ 2 * #{x ∈ pr_touching W | G.Adj x.1 x.2} := by
  have h0 : ∑ v ∈ W, #{u | G.Adj v u} = #{x ∈ W ×ˢ (univ : Finset (Fin n)) | G.Adj x.1 x.2} := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun v _ => card_filter _ _
  rw [h0, ← card_filter_add_card_filter_not (fun x : Fin n × Fin n => x.1 < x.2), two_mul]
  refine add_le_add ?_ ?_
  · refine card_le_card_of_injOn id (fun x hx => ?_) Function.injective_id.injOn
    simp only [coe_filter, mem_product, mem_univ, and_true, mem_filter, Set.mem_ofPred_eq,
      pr_touching, mem_pairs, id] at hx ⊢
    exact ⟨⟨hx.2, Or.inl hx.1.1⟩, hx.1.2⟩
  · refine card_le_card_of_injOn Prod.swap (fun x hx => ?_) Prod.swap_injective.injOn
    simp only [coe_filter, mem_product, mem_univ, and_true, mem_filter, Set.mem_ofPred_eq,
      pr_touching, mem_pairs, Prod.fst_swap, Prod.snd_swap] at hx ⊢
    exact ⟨⟨lt_of_le_of_ne (not_lt.1 hx.2) (G.ne_of_adj hx.1.2).symm, Or.inr hx.1.1⟩,
      hx.1.2.symm⟩

open Classical in
/-- Few vertices have a high degree: if every pair is an edge with probability at most `d / n`, then
`n / d` or more vertices have degree larger than `20 d` with probability at most `e^{-n / d}`.

Proof: in that event some set `W` of `k = ⌈n / d⌉` vertices has degrees of sum larger than `20 d k`,
so at least `10 d k` edges touch `W`, out of at most `k n` pairs. By Chernoff's bound this has
probability at most `e^{-8 d k}` for each `W`, and there are at most
`C(n, k) ≤ (e n / k)^k ≤ (e d)^k ≤ e^{(1 + d) k}` sets `W`. -/
theorem pr_condProb_highDegree_le (hn : 0 < n) {p q d : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 1 ≤ d) (hpd : p ≤ d / n) (hqd : q ≤ d / n)
    (σ : Fin n → Bool) :
    condProb p q σ (fun G => n / d ≤ #{v | 20 * d < #{u | G.Adj v u}}) ≤
      Real.exp (-(n / d)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  set k := ⌈(n / d : ℝ)⌉₊ with hk
  have hkge : (n / d : ℝ) ≤ k := Nat.le_ceil _
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkge
  -- the event gives a set of `k` vertices touched by many edges
  have h1 : condProb p q σ (fun G => n / d ≤ #{v | 20 * d < #{u | G.Adj v u}}) ≤
      condProb p q σ (fun G => ∃ W ∈ powersetCard k (univ : Finset (Fin n)),
        10 * (k * d) ≤ #{x ∈ pr_touching W | G.Adj x.1 x.2}) := by
    refine condProb_mono hp hq σ fun G hG => ?_
    obtain ⟨W, hW, hWk⟩ := exists_subset_card_eq (Nat.ceil_le.2 hG)
    refine ⟨W, mem_powersetCard.2 ⟨subset_univ _, hWk⟩, ?_⟩
    have h2 : 20 * d * k ≤ ∑ v ∈ W, (#{u | G.Adj v u} : ℝ) := by
      calc 20 * d * k = ∑ _v ∈ W, 20 * d := by
            rw [sum_const, hWk, nsmul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => (mem_filter.1 (hW hv)).2.le
    have h3 : ∑ v ∈ W, (#{u | G.Adj v u} : ℝ) ≤ 2 * #{x ∈ pr_touching W | G.Adj x.1 x.2} := by
      exact_mod_cast pr_sum_degree_le G W
    linarith
  refine h1.trans ((condProb_exists_le hp hq σ _ _).trans ?_)
  have h2 : ∀ W ∈ powersetCard k (univ : Finset (Fin n)),
      condProb p q σ (fun G => 10 * (k * d) ≤ #{x ∈ pr_touching W | G.Adj x.1 x.2}) ≤
        Real.exp (-(8 * (k * d))) := by
    intro W hW
    refine pr_condProb_edges_le hp hq hpd hqd σ (filter_subset _ _) ?_
    have h3 : (#(pr_touching W) : ℝ) ≤ k * n := by
      have := pr_card_touching_le W
      rw [(mem_powersetCard.1 hW).2] at this
      exact_mod_cast this
    calc (#(pr_touching W) : ℝ) * (d / n) ≤ k * n * (d / n) := by gcongr
      _ = k * d := by field_simp
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (n.choose k : ℝ) ≤ Real.exp (k * (1 + d)) := by
    refine (Nat.choose_le_mul_exp_div_pow n k).trans ?_
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have h4 : (n : ℝ) / k ≤ d := by
      rw [div_le_iff₀ hkpos]; rw [div_le_iff₀ hd0] at hkge; linarith
    calc (n : ℝ) * Real.exp 1 / k = Real.exp 1 * (n / k) := by ring
      _ ≤ Real.exp 1 * Real.exp d := by
          gcongr; exact h4.trans (by linarith [Real.add_one_le_exp d])
      _ = Real.exp (1 + d) := (Real.exp_add _ _).symm
  calc (n.choose k : ℝ) * Real.exp (-(8 * (k * d)))
      ≤ Real.exp (k * (1 + d)) * Real.exp (-(8 * (k * d))) := by gcongr
    _ = Real.exp (k * (1 + d) + -(8 * (k * d))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(n / d)) := by
        apply Real.exp_le_exp.2
        nlinarith

/-! ### The norm of the centred adjacency matrix -/

/-- The probability of one edge. -/
theorem pr_edgeMeasure_eval {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (x : PairIdx n) :
    (edgeMeasure p q σ).real {ω | ω x = true} = pairWeight p q σ x.1 := by
  have h1 : (edgeMeasure p q σ).real {ω | ω x = true} = (pairBernoulli p q σ x).real {true} := by
    have h2 : {ω : PairIdx n → Bool | ω x = true} =
        (fun ω : PairIdx n → Bool => ω x) ⁻¹' ({true} : Set Bool) := by
      ext ω; simp
    rw [h2, edgeMeasure]
    exact (measurePreserving_eval (pairBernoulli p q σ) x).measureReal_preimage
      (measurableSet_singleton true).nullMeasurableSet
  rw [h1, pairBernoulli_real_singleton hp hq]
  simp

open Classical in
/-- The theorem of Feige and Ofek in the model: there is a constant `c₁` such that, for edge
probabilities at most `d / n`, with probability at least `1 - 1 / n`, every set `S` of vertices of
degree at most `21 d` satisfies `‖(A - E A)_S‖ ≤ c₁ √d`. -/
theorem pr_condProb_norm_ge : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (n : ℕ) (p q d : ℝ), 2 ≤ n →
    p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ d → p ≤ d / n → q ≤ d / n →
    ∀ σ : Fin n → Bool, 1 - (n : ℝ) ^ (-1 : ℝ) ≤ condProb p q σ (fun G => ∀ S : Finset (Fin n),
      (∀ i ∈ S, (#{u | G.Adj i u} : ℝ) ≤ 21 * d) →
        ‖Matrix.of fun i j => if i ∈ S ∧ j ∈ S then (if G.Adj i j then (1 : ℝ) else 0) -
          (if i = j then 0 else if σ i = σ j then p else q) else 0‖ ≤ c₁ * √d) := by
  obtain ⟨c₁, hc₁, hFO⟩ := External.FeigeOfek2005.opNorm_restrict_sub_le (r := 1) (K := 21)
    one_pos (by norm_num)
  refine ⟨c₁, hc₁, fun n p q d hn hp hq hd hpd hqd σ => ?_⟩
  rw [condProb_eq_edgeMeasure hp hq]
  set A : (PairIdx n → Bool) → Matrix (Fin n) (Fin n) ℝ := fun ω => Matrix.of fun i j =>
    if (graphOfFun ω).Adj i j then 1 else 0 with hA
  have hsymm : ∀ ω i j, A ω i j = A ω j i := by
    intro ω i j; simp only [hA, Matrix.of_apply, (graphOfFun ω).adj_comm i j]
  have hdiag : ∀ ω i, A ω i i = 0 := by intro ω i; simp [hA]
  have h01 : ∀ ω i j, A ω i j = 0 ∨ A ω i j = 1 := by
    intro ω i j; simp only [hA, Matrix.of_apply]; split_ifs <;> simp
  have hAval : ∀ ω (x : PairIdx n), A ω x.1.1 x.1.2 = if ω x = true then 1 else 0 := by
    intro ω x; simp only [hA, Matrix.of_apply, graphOfFun_adj]
  -- the mean of the entries
  have hmeanlt : ∀ x : PairIdx n, ∫ ω, A ω x.1.1 x.1.2 ∂(edgeMeasure p q σ) =
      pairWeight p q σ x.1 := by
    intro x
    have h1 : (fun ω : PairIdx n → Bool => A ω x.1.1 x.1.2) =
        Set.indicator {ω | ω x = true} (fun _ => (1 : ℝ)) := by
      funext ω; rw [hAval]; simp [Set.indicator_apply]
    rw [h1, integral_indicator (Set.toFinite _).measurableSet]
    simp [pr_edgeMeasure_eval hp hq]
  have hmean : ∀ i j, ∫ ω, A ω i j ∂(edgeMeasure p q σ) =
      if i = j then 0 else if σ i = σ j then p else q := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [hmeanlt ⟨(i, j), h⟩, ite_eq_right h.ne]; rfl
    · subst h; simp [hdiag]
    · simp only [hsymm _ i j]
      rw [hmeanlt ⟨(j, i), h⟩, ite_eq_right h.ne']
      simp only [pairWeight, eq_comm]
  have hle : ∀ i j, (edgeMeasure p q σ).real {ω | A ω i j = 1} ≤ d / n := by
    have hlt : ∀ x : PairIdx n, (edgeMeasure p q σ).real {ω | A ω x.1.1 x.1.2 = 1} ≤ d / n := by
      intro x
      have : {ω : PairIdx n → Bool | A ω x.1.1 x.1.2 = 1} = {ω | ω x = true} := by
        ext ω; simp only [Set.mem_ofPred_eq, hAval]; split_ifs with h <;> simp [h]
      rw [this, pr_edgeMeasure_eval hp hq]
      simp only [pairWeight]; split_ifs <;> assumption
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hlt ⟨(i, j), h⟩
    · subst h
      simp only [hdiag, zero_ne_one]
      simp only [Set.ofPred_false, measureReal_empty]
      positivity
    · simp only [hsymm _ i j]; exact hlt ⟨(j, i), h⟩
  have hind : iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => A ω e.1.1 e.1.2)
      (edgeMeasure p q σ) := by
    have h1 := (iIndepFun_eval p q σ).comp (fun _ b => if b = true then (1 : ℝ) else 0)
      (fun _ => Measurable.of_discrete)
    convert h1 using 2 with x
    funext ω
    exact hAval ω x
  have key := hFO n d hn hd (edgeMeasure p q σ) A Measurable.of_discrete
    (fun ω => Matrix.IsSymm.ext fun i j => hsymm ω j i) hdiag h01 hind hle
  refine key.trans (measureReal_mono ?_)
  intro ω hω S hS
  have h1 := hω S fun i hi => by
    refine le_trans ?_ (hS i hi)
    calc ∑ j ∈ S, A ω i j ≤ ∑ j, A ω i j := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_
          rcases h01 ω i j with h | h <;> rw [h]
          exact zero_le_one
      _ = #{u | (graphOfFun ω).Adj i u} := by simp [hA]
  simp only [hmean] at h1
  exact h1

/-! ### The guarantee -/

/-- A lower bound for the probability given every balanced labelling is one for the model. -/
theorem pr_le_sbmProb {m : ℕ} {p q x : ℝ} {E : (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) →
    Prop} (h : ∀ σ ∈ balancedLabellings (2 * m), x ≤ condProb p q σ (E σ)) :
    x ≤ sbmProb (2 * m) p q E := by
  have hpos : (0 : ℝ) < #(balancedLabellings (2 * m)) := by
    exact_mod_cast card_pos.2 ⟨_, stdLabelling_mem m⟩
  rw [sbmProb_eq_sum_condProb, le_div_iff₀ hpos]
  calc x * #(balancedLabellings (2 * m)) = ∑ _σ ∈ balancedLabellings (2 * m), x := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum h

/-- The probabilities of the model are at most `1`. -/
theorem pr_sbmProb_le_one {m : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (E : (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) → Prop) :
    sbmProb (2 * m) p q E ≤ 1 := by
  have hpos : (0 : ℝ) < #(balancedLabellings (2 * m)) := by
    exact_mod_cast card_pos.2 ⟨_, stdLabelling_mem m⟩
  rw [sbmProb_eq_sum_condProb, div_le_iff₀ hpos, one_mul]
  calc _ ≤ ∑ _σ ∈ balancedLabellings (2 * m), (1 : ℝ) :=
        sum_le_sum fun σ _ => condProb_le_one hp hq σ _
    _ = _ := by simp

open Classical in
/-- The accuracy of the spectral partition in the parameters of the guarantee. For
`p = C α / n` and `q = C β / n`, on a graph where fewer than `n / (C α)` vertices have degree larger
than `20 C α` and where the centred adjacency matrix, restricted to any set of vertices of degree
at most `21 C α`, has norm at most `c₁ √(C α)`, the partition agrees with `σ` on all but a fraction
`2 / (C α) + 32 (8 (c₁ √(C α) + 2) / (C (α - β)))² + 1 / C` of the vertices. The conditions say that
`C` is large and that `n` is large given `C`. -/
theorem pr_agreement_ge {α β C c₁ : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hc₁ : 0 < c₁)
    (hd : 2 ≤ C * α) (hC0 : 0 < C)
    (hC : 100 * (c₁ * √(C * α) + 2) ≤ C * (α - β) / 4) (hn : 0 < n) (hpn : C * α ≤ n)
    (htail : 32 * n / 16 ^ n ≤ 1 / C) {σ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n))
    (hdeg : #{v | 20 * (C * α) < #{u | G.Adj v u}} < (n : ℝ) / (C * α))
    (hnorm : ∀ S : Finset (Fin n), (∀ i ∈ S, (#{u | G.Adj i u} : ℝ) ≤ 21 * (C * α)) →
        ‖Matrix.of fun i j => if i ∈ S ∧ j ∈ S then (if G.Adj i j then (1 : ℝ) else 0) -
          (if i = j then 0 else if σ i = σ j then C * α / n else C * β / n) else 0‖ ≤
            c₁ * √(C * α)) :
    (1 - (2 / (C * α) + 32 * (8 * (c₁ * √(C * α) + 2) / (C * (α - β))) ^ 2 + 1 / C)) * n ≤
      agreement σ (spectralPartition ⌊C * (α + β) / 2⌋₊ ⌈20 * C * α⌉₊ n G) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : 0 < C * α := by linarith
  have hα : 0 < α := by linarith
  set ε := c₁ * √(C * α) with hε
  have hε0 : 0 ≤ ε := by positivity
  set D := ⌈20 * C * α⌉₊ with hD
  have hDge : 20 * (C * α) ≤ D := by rw [← mul_assoc]; exact Nat.le_ceil _
  have hDle : (D : ℝ) ≤ 21 * (C * α) := by
    have := Nat.ceil_lt_add_one (a := 20 * C * α) (by positivity)
    rw [← hD] at this
    linarith
  set S : Finset (Fin n) := {i | #{u | G.Adj i u} ≤ D} with hS
  have hSmem : ∀ i, i ∈ S ↔ #{u | G.Adj i u} ≤ D := fun i => by simp [hS]
  -- few vertices are trimmed
  have hSc : (#Sᶜ : ℝ) ≤ n / (C * α) := by
    refine le_trans ?_ hdeg.le
    norm_cast
    refine card_le_card fun v hv => ?_
    rw [mem_compl, hSmem, not_le] at hv
    rw [mem_filter]
    exact ⟨mem_univ _, lt_of_le_of_lt hDge (by exact_mod_cast hv)⟩
  have hScard : (#S : ℝ) + #Sᶜ = n := by
    have := card_add_card_compl S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hShalf : (n : ℝ) / 2 ≤ #S := by
    have : (n : ℝ) / (C * α) ≤ n / 2 := by gcongr
    linarith
  set p := C * α / n with hp
  set q := C * β / n with hq
  have hpq : p - q = C * (α - β) / n := by rw [hp, hq]; ring
  have hαβ : 0 < α - β := by linarith
  have hL : C * (α - β) / 4 ≤ (p - q) / 2 * #S := by
    calc C * (α - β) / 4 = C * (α - β) / n / 2 * (n / 2) := by field_simp; norm_num
      _ ≤ (p - q) / 2 * #S := by rw [hpq]; gcongr
  have hLpos : 0 < C * (α - β) / 4 := by positivity
  have ha : |(p + q) / 2 * n - ⌊C * (α + β) / 2⌋₊| ≤ 1 := by
    have h1 : (p + q) / 2 * n = C * (α + β) / 2 := by rw [hp, hq]; field_simp
    have h2 := Nat.floor_le (a := C * (α + β) / 2) (by positivity)
    have h3 := Nat.lt_floor_add_one (C * (α + β) / 2)
    rw [h1, abs_le]
    constructor <;> linarith
  have h1 := pr_errors_le hn G hσ ⌊C * (α + β) / 2⌋₊ D (p := p) (q := q) (ε := ε)
    ⟨by positivity, by rw [hp, div_le_one hnR]; exact hpn⟩ ha hSmem
    (hnorm S fun i hi => le_trans (by exact_mod_cast (hSmem i).1 hi) hDle)
    (lt_of_lt_of_le hLpos hL) (hC.trans hL)
  -- the ratio of the noise to the signal
  have h2 : (ε + 2) / ((p - q) / 2 * #S - (ε + 2)) ≤ 8 * (ε + 2) / (C * (α - β)) := by
    have h3 : C * (α - β) / 8 ≤ (p - q) / 2 * #S - (ε + 2) := by linarith
    calc (ε + 2) / ((p - q) / 2 * #S - (ε + 2)) ≤ (ε + 2) / (C * (α - β) / 8) := by gcongr
      _ = _ := by field_simp
  have h3 : 0 ≤ (ε + 2) / ((p - q) / 2 * #S - (ε + 2)) := by
    apply div_nonneg (by linarith); linarith
  have h4 := pow_le_pow_left₀ h3 h2 2
  have h5 : 8 * n * (4 * ((ε + 2) / ((p - q) / 2 * #S - (ε + 2))) ^ 2 + 4 * n / 16 ^ n) ≤
      n * (32 * (8 * (ε + 2) / (C * (α - β))) ^ 2 + 1 / C) := by
    calc _ = n * (32 * ((ε + 2) / ((p - q) / 2 * #S - (ε + 2))) ^ 2 + 32 * n / 16 ^ n) := by ring
      _ ≤ _ := by gcongr
  have h6 : (2 : ℝ) * #Sᶜ ≤ n * (2 / (C * α)) := by
    calc (2 : ℝ) * #Sᶜ ≤ 2 * (n / (C * α)) := by gcongr
      _ = _ := by ring
  linarith

/-- The fraction of errors of the spectral partition tends to `0` as `C → ∞`. -/
theorem pr_tendsto_delta {α β c₁ : ℝ} (hβα : β < α) :
    Tendsto (fun C : ℝ => 2 / (C * α) + 32 * (8 * (c₁ * √(C * α) + 2) / (C * (α - β))) ^ 2 + 1 / C)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun C : ℝ => 1 / C) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h2 : Tendsto (fun C : ℝ => 1 / √C) atTop (𝓝 0) := by
    exact (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr fun C => (one_div _).symm
  have h3 : Tendsto (fun C : ℝ => 2 / α * (1 / C) +
      32 * (8 * c₁ * √α / (α - β) * (1 / √C) + 16 / (α - β) * (1 / C)) ^ 2 + 1 / C)
      atTop (𝓝 (2 / α * 0 + 32 * (8 * c₁ * √α / (α - β) * 0 + 16 / (α - β) * 0) ^ 2 + 0)) :=
    ((h1.const_mul _).add ((((h2.const_mul _).add (h1.const_mul _)).pow 2).const_mul _)).add h1
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with C hC
  have hs : 1 / √C = √C / C := by
    rw [div_eq_div_iff (Real.sqrt_pos.2 hC).ne' hC.ne', one_mul, Real.mul_self_sqrt hC.le]
  have hαβ : α - β ≠ 0 := by linarith
  have h4 : 8 * c₁ * √α / (α - β) * (√C / C) + 16 / (α - β) * (1 / C) =
      8 * (c₁ * √(C * α) + 2) / (C * (α - β)) := by
    rw [Real.sqrt_mul hC.le]; field_simp; ring
  rw [hs, h4, div_mul_div_comm, mul_one, mul_comm α]

/-- **The trimmed spectral partition has the guarantee of partial recovery** (`rt:partial-recovery`):
for `α > β ≥ 0`, the procedure `spectralPartition` with `a = ⌊C (α + β) / 2⌋` and `D = ⌈20 C α⌉`, on
the sparse model with parameters `(C α, C β)`, returns with high probability a balanced partition
correct on all but a fraction `δ(C) → 0` of the vertices.

The algorithm is that of Chin, Rao and Vu (2015), Figure 1, with integer computations. The proof is
theirs in outline: trimming the vertices of high degree makes the noise `(A - E A)_S` of norm
`O(√C)` (their Lemma 3.3; here the theorem of Feige and Ofek), while the signal `((p - q) / 2) g gᵀ` has norm of order
`C`, so that the leading eigenvector is close to the communities. The eigenvector perturbation bound
(Davis and Kahan's theorem in the source) is proved directly in `pr_column_close`, for the pivot
column of the power that stands for the eigenvector. -/
theorem spectralPartition_guarantee {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    PartialRecoveryGuarantee α β fun C n G =>
      spectralPartition ⌊C * (α + β) / 2⌋₊ ⌈20 * C * α⌉₊ n G := by
  classical
  have hα : 0 < α := by linarith
  have hαβ : 0 < α - β := by linarith
  obtain ⟨c₁, hc₁, hFO⟩ := pr_condProb_norm_ge
  refine ⟨_, pr_tendsto_delta (c₁ := c₁) hβα, ?_⟩
  -- the conditions on `C`
  have hClarge : ∀ᶠ C : ℝ in atTop, 100 * (c₁ * √(C * α) + 2) ≤ C * (α - β) / 4 := by
    have h1 : Tendsto (fun C : ℝ => 1 / √C) atTop (𝓝 0) := by
      exact (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr fun C => (one_div _).symm
    have h2 : Tendsto (fun C : ℝ => 1 / C) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    have h3 : Tendsto (fun C : ℝ => 100 * c₁ * √α * (1 / √C) + 200 * (1 / C)) atTop
        (𝓝 (100 * c₁ * √α * 0 + 200 * 0)) := (h1.const_mul _).add (h2.const_mul _)
    simp only [mul_zero, add_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds (show 0 < (α - β) / 4 by positivity)),
      eventually_gt_atTop 0] with C hC hC0
    have hs : 1 / √C = √C / C := by
      rw [div_eq_div_iff (Real.sqrt_pos.2 hC0).ne' hC0.ne', one_mul, Real.mul_self_sqrt hC0.le]
    rw [hs] at hC
    have h4 : 100 * (c₁ * √(C * α) + 2) = C * (100 * c₁ * √α * (√C / C) + 200 * (1 / C)) := by
      rw [Real.sqrt_mul hC0.le]; field_simp; ring
    rw [h4]
    calc _ ≤ C * ((α - β) / 4) := by gcongr
      _ = _ := by ring
  filter_upwards [hClarge, eventually_ge_atTop (2 / α), eventually_gt_atTop 0] with C hC hC2 hC0
  have hd : 2 ≤ C * α := by rwa [div_le_iff₀ hα] at hC2
  have hd0 : 0 < C * α := by linarith
  -- the failure probabilities tend to zero
  have hcast : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have hlow : Tendsto (fun m : ℕ => 1 - ((2 * m : ℕ) : ℝ) ^ (-1 : ℝ) -
      Real.exp (-(((2 * m : ℕ) : ℝ) / (C * α)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop one_pos).comp hcast
    have h2 : Tendsto (fun m : ℕ => Real.exp (-(((2 * m : ℕ) : ℝ) / (C * α)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hcast.atTop_div_const hd0)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.sub h2
  have htail : ∀ᶠ m : ℕ in atTop, 32 * ((2 * m : ℕ) : ℝ) / 16 ^ (2 * m) ≤ 1 / C := by
    have h1 : Tendsto (fun n : ℕ => 32 * ((n : ℝ) / 16 ^ n)) atTop (𝓝 (32 * 0)) := by
      have := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 16 by norm_num)
      simp only [pow_one] at this
      exact this.const_mul _
    rw [mul_zero] at h1
    have h2 := (h1.comp (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))).eventually
      (gt_mem_nhds (show 0 < 1 / C by positivity))
    filter_upwards [h2] with m hm
    simp only [Function.comp_apply, id] at hm
    rw [mul_div_assoc]
    exact hm.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [htail, hcast.eventually_ge_atTop (C * α), eventually_ge_atTop 1] with
      m hm hmd hm1
    have hn2 : 2 ≤ 2 * m := by omega
    have hnR : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * m by omega)
    have hβα' : C * β ≤ C * α := by gcongr
    have hp1 : C * α / ((2 * m : ℕ) : ℝ) ≤ 1 := (div_le_one hnR).2 hmd
    have hq1 : C * β / ((2 * m : ℕ) : ℝ) ≤ 1 := (div_le_one hnR).2 (hβα'.trans hmd)
    have hpI : C * α / ((2 * m : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hp1⟩
    have hqI : C * β / ((2 * m : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hq1⟩
    have hcm : (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hcm, min_eq_right hp1, min_eq_right hq1]
    refine pr_le_sbmProb fun σ hσ => ?_
    have h1 := hFO (2 * m) (C * α / ((2 * m : ℕ) : ℝ)) (C * β / ((2 * m : ℕ) : ℝ)) (C * α) hn2 hpI
      hqI (by linarith) le_rfl (by gcongr) σ
    have h2 := pr_condProb_highDegree_le (n := 2 * m) (by omega) hpI hqI
      (show 1 ≤ C * α by linarith) le_rfl (by gcongr) σ
    have h3 := condProb_add_condProb_not (C * α / ((2 * m : ℕ) : ℝ)) (C * β / ((2 * m : ℕ) : ℝ)) σ (fun G : SimpleGraph (Fin (2 * m)) =>
      ((2 * m : ℕ) : ℝ) / (C * α) ≤ #{v | 20 * (C * α) < #{u | G.Adj v u}})
    refine le_trans ?_ (condProb_mono hpI hqI σ (E := fun G => (∀ S : Finset (Fin (2 * m)),
      (∀ i ∈ S, (#{u | G.Adj i u} : ℝ) ≤ 21 * (C * α)) →
        ‖Matrix.of fun i j => if i ∈ S ∧ j ∈ S then (if G.Adj i j then (1 : ℝ) else 0) -
          (if i = j then 0 else if σ i = σ j then C * α / ((2 * m : ℕ) : ℝ)
            else C * β / ((2 * m : ℕ) : ℝ)) else 0‖ ≤ c₁ * √(C * α)) ∧
      ¬ ((2 * m : ℕ) : ℝ) / (C * α) ≤ #{v | 20 * (C * α) < #{u | G.Adj v u}}) ?_)
    · refine le_trans ?_ (condProb_and_ge hpI hqI σ _ _)
      linarith
    · rintro G ⟨hG1, hG2⟩
      refine ⟨?_, pr_agreement_ge hβ hβα hc₁ hd hC0 hC (by omega) hmd hm hσ G (not_le.1 hG2) hG1⟩
      obtain ⟨c, hc⟩ := exists_isSpectralPivot (show 0 < 2 * m by omega)
        (spectralMatrix ⌊C * (α + β) / 2⌋₊ ⌈20 * C * α⌉₊ G ^ (2 * (2 * m)))
      rw [spectralPartition_eq_topHalf hc]
      exact pr_topHalf_mem (even_two_mul m)
  · refine Eventually.of_forall fun m => pr_sbmProb_le_one ?_ ?_ _
    · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- The partial recovery that Section VII-B takes from the literature (`rt:partial-recovery`): for
`α > β ≥ 0` there is a procedure with the guarantee of `PartialRecoveryGuarantee`, a balanced
partition correct on all but a fraction `δ(C) → 0` of the vertices of the sparse model with
parameters `(C α, C β)`: the trimmed spectral partition. The paper cites Massoulié's theorem, which
gives a partition positively correlated with the communities only. -/
theorem partialRecovery_exists {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool, PartialRecoveryGuarantee α β PR :=
  ⟨_, spectralPartition_guarantee hβ hβα⟩

end Abbe2016
