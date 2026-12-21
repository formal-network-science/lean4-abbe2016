module

public import Abbe2016.UpperBound.Theorem2
public import Abbe2016.UpperBound.Threshold
public import Abbe2016.Model.Isolated

/-! # The claims of Sections I and III about the model

- maximum a posteriori decoding maximises the probability of recovering the partition, and with
  the uniform prior it is maximum likelihood (`sbmProb_samePartition_le_map`), so every estimator
  fails at least half as often as maximum likelihood does (`sbmProb_not_samePartition_ge`);
- the cases `α = 0` and `β = 0`: below `(α + β)/2 = 1` maximum likelihood fails with high
  probability; above, the communities (for `β = 0`) and the bipartite graph (for `α = 0`) are
  connected, and maximum likelihood succeeds;
- recovery is possible at the threshold `f(α, β) = 1` when `α, β > 0`, which the paper states
  without proof (Section III).

Section III says that for `α = 0` "connectivity is ensured as long as `β > 0`", where the
bipartite Erdős–Rényi graph with `q = β log n / n` has isolated vertices with high probability for
`β < 2`; the parallel sentence for `β = 0` says `α > 2`, and `alpha_zero_recovery` assumes
`β > 2`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-! ### Almost sure implications -/

section AlmostSure

variable {n : ℕ}

/-- An implication between events that holds on every graph of positive probability gives an
inequality between their probabilities. -/
theorem dis_condProb_mono_ae {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) {E E' : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, graphProb p q σ G ≠ 0 → E G → E' G) :
    condProb p q σ E ≤ condProb p q σ E' := by
  classical
  unfold condProb
  refine sum_le_sum fun G _ => ?_
  have h0 := graphProb_nonneg hp hq σ G
  by_cases hG : graphProb p q σ G = 0
  · simp [hG]
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h G hG h1) h2
    · exact h0
    · exact le_rfl

/-- On a graph of positive probability, every edge has a positive probability. -/
theorem dis_pairWeight_ne_zero_of_adj {p q : ℝ} {σ : Fin n → Bool} {G : SimpleGraph (Fin n)}
    (hG : graphProb p q σ G ≠ 0) {u v : Fin n} (huv : G.Adj u v) :
    pairWeight p q σ (u, v) ≠ 0 := by
  classical
  rw [graphProb_eq_prod_pairs, prod_ne_zero_iff] at hG
  have hne := G.ne_of_adj huv
  have hx := hG (sortPair u v) (sortPair_mem_pairs hne)
  have hadj : sortPair u v ∈ edgePairs G := by
    rw [mem_edgePairs]
    exact ⟨mem_pairs.1 (sortPair_mem_pairs hne), (adj_sortPair G u v).2 huv⟩
  simp only [hadj, ↓reduceIte] at hx
  have hs := sortPair_symm (g := fun a b => pairWeight p q σ (a, b))
    (fun a b => by simp only [pairWeight, eq_comm]) u v
  rw [Prod.mk.eta] at hs
  rwa [hs] at hx

end AlmostSure

/-! ### Relabelling, complements and swaps -/

section Relabel

variable {n : ℕ}

/-- The probability that maximum likelihood fails is its probability given the standard
labelling, for every `p` and `q`. -/
theorem dis_sbmProb_mlFails (m : ℕ) (p q : ℝ) :
    sbmProb (2 * m) p q (MLFails p q) =
      condProb p q (stdLabelling m) (MLFails p q (stdLabelling m)) :=
  sbmProb_eq_condProb_std m _ _ _ fun ς σ G => mlFails_perm _ _ ς σ G

/-- The complement of a balanced labelling is balanced. -/
theorem dis_compl_mem_balanced {τ : Fin n → Bool} (hτ : τ ∈ balancedLabellings n) :
    (fun v => !τ v) ∈ balancedLabellings n := by
  classical
  simp only [balancedLabellings, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hτ ⊢
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => τ v = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
  omega

/-- Maximum likelihood fails for a labelling exactly when it fails for its complement. -/
theorem dis_mlFails_compl (p q : ℝ) (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    MLFails p q (fun v => !σ v) G ↔ MLFails p q σ G := by
  have hsp : ∀ τ, SamePartition (fun v => !σ v) τ ↔ SamePartition σ τ := by
    intro τ
    simp only [SamePartition, Bool.not_not]
    constructor <;> rintro (h | h)
    · right; exact h
    · left; exact h
    · right; exact h
    · left; exact h
  simp only [MLFails, hsp, graphProb_compl]

/-- Swapping two isolated vertices does not change the graph. -/
theorem dis_map_swap_eq {G : SimpleGraph (Fin n)} {i j : Fin n} (hi : ∀ u, ¬ G.Adj i u)
    (hj : ∀ u, ¬ G.Adj j u) : G.map (Equiv.swap i j).toEmbedding = G := by
  ext u v
  have key : (G.map (Equiv.swap i j).toEmbedding).Adj u v ↔
      G.Adj (Equiv.swap i j u) (Equiv.swap i j v) := by
    conv_lhs => rw [← Equiv.swap_apply_self i j u, ← Equiv.swap_apply_self i j v]
    exact SimpleGraph.map_adj_apply
  rw [key]
  have hi' : ∀ u, ¬ G.Adj u i := fun u h => hi u h.symm
  have hj' : ∀ u, ¬ G.Adj u j := fun u h => hj u h.symm
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> subst_vars <;> simp_all

/-- If both communities of the standard labelling have an isolated vertex, maximum likelihood
fails, for every `p` and `q`: swapping the two vertices gives another balanced partition with the
same likelihood, since the graph does not change. -/
theorem dis_mlFails_of_isolated {m : ℕ} (hm : 2 ≤ m) (p q : ℝ) (G : SimpleGraph (Fin (2 * m)))
    {i j : Fin (2 * m)} (hi : i ∈ commA m) (hj : j ∈ commB m) (hiG : ∀ u, ¬ G.Adj i u)
    (hjG : ∀ u, ¬ G.Adj j u) : MLFails p q (stdLabelling m) G := by
  classical
  set σ := stdLabelling m
  set ς := Equiv.swap i j
  have hσi : σ i = true := by simpa [commA] using hi
  have hσj : σ j = false := by simpa [commB] using hj
  refine ⟨σ ∘ ς.symm, (comp_symm_mem_balanced ς).2 (stdLabelling_mem m), ?_, ?_⟩
  · -- a third vertex `k` of `A` stays in place
    obtain ⟨k, hkA, hki⟩ : ∃ k : Fin (2 * m), σ k = true ∧ k ≠ i := by
      by_cases h0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · simp [σ, stdLabelling]; omega
        · intro h; rw [← h] at h0; simp at h0
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp [σ, stdLabelling]; omega
        · intro h; rw [← h] at h0; simp at h0
    have hkj : k ≠ j := by rintro rfl; rw [hσj] at hkA; exact Bool.false_ne_true hkA
    rintro (h | h)
    · have := congrFun h i
      simp only [Function.comp_apply, ς, Equiv.symm_swap, Equiv.swap_apply_left] at this
      rw [hσi, hσj] at this; exact Bool.false_ne_true this
    · have := congrFun h k
      simp only [Function.comp_apply, ς, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne hki hkj] at this
      rw [hkA] at this; simp at this
  · have h1 := graphProb_perm p q σ ς G
    rw [dis_map_swap_eq hiG hjG] at h1
    rw [h1]

end Relabel

/-! ### Maximum a posteriori decoding -/

section MAP

variable {n : ℕ}

open Classical in
/-- The step of `rt:map-optimal` for one graph `G`, with the weights `w(σ) = P(G | σ)` of the
balanced labellings, of total `W` (the posterior up to normalisation, the prior being uniform).
An estimate `τ`
recovers the partition for the labellings `τ` and `τ̄` only, of total weight at most `2 w(κ)`,
where `κ` maximises `w` (maximum a posteriori decoding). If maximum likelihood succeeds at `κ`,
maximum likelihood fails only off `{κ, κ̄}`, whose weight is `W - 2 w(κ)`; if it fails at `κ`,
another partition has the weight of `κ`, so `4 w(κ) ≤ W`. In both cases the weight on which
`τ` fails, at least `W - 2 w(κ)`, is at least half the weight on which maximum likelihood fails. -/
theorem dis_map_graph {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
    (∑ σ ∈ balancedLabellings n, if MLFails p q σ G then graphProb p q σ G else 0) / 2 ≤
      ∑ σ ∈ balancedLabellings n, if ¬ SamePartition σ τ then graphProb p q σ G else 0 := by
  classical
  set B := balancedLabellings n with hBdef
  set w : (Fin n → Bool) → ℝ := fun σ => graphProb p q σ G with hw
  have hw0 : ∀ σ, 0 ≤ w σ := fun σ => graphProb_nonneg hp hq σ G
  have hwc : ∀ σ, w (fun v => !σ v) = w σ := fun σ => graphProb_compl p q σ G
  have hR0 : 0 ≤ ∑ σ ∈ B, (if ¬ SamePartition σ τ then w σ else 0) :=
    sum_nonneg fun σ _ => by split_ifs <;> simp [hw0]
  have hF0 : 0 ≤ ∑ σ ∈ B, (if MLFails p q σ G then w σ else 0) :=
    sum_nonneg fun σ _ => by split_ifs <;> simp [hw0]
  -- for `n = 0` the only labelling is its own complement, and maximum likelihood never fails
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ σ : Fin 0 → Bool, ¬ MLFails p q σ G := by
      rintro σ ⟨τ', -, hne, -⟩
      exact hne (Or.inl (Subsingleton.elim _ _))
    simp only [h0, ↓reduceIte, sum_const_zero, zero_div]
    exact hR0
  have hne : ∀ σ : Fin n → Bool, σ ≠ fun v => !σ v := by
    intro σ h
    have := congrFun h ⟨0, hn⟩
    simp at this
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB]; simp
  obtain ⟨κ, hκB, hκmax⟩ := exists_max_image B w hB
  set W := ∑ σ ∈ B, w σ with hW
  -- the weight of a class `{ρ, ρ̄}`
  have hclass : ∀ ρ ∈ B, (∑ σ ∈ B, if SamePartition ρ σ then w σ else 0) = 2 * w ρ := by
    intro ρ hρ
    rw [← sum_filter]
    have hfil : B.filter (fun σ => SamePartition ρ σ) = {ρ, fun v => !ρ v} := by
      ext σ
      rw [mem_filter]
      simp only [SamePartition, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro (h | h)
        · exact ⟨h ▸ hρ, Or.inl h⟩
        · exact ⟨h ▸ dis_compl_mem_balanced hρ, Or.inr h⟩
    rw [hfil, sum_pair (hne ρ), hwc]
    ring
  -- the complement of an event, in weight
  have hcompl : ∀ Q : (Fin n → Bool) → Prop,
      (∑ σ ∈ B, if ¬ Q σ then w σ else 0) = W - ∑ σ ∈ B, if Q σ then w σ else 0 := by
    intro Q
    rw [hW, eq_sub_iff_add_eq, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : Q σ <;> simp [h]
  -- the estimate recovers the partition on weight at most `2 w(κ)`
  have hsucc : (∑ σ ∈ B, if SamePartition σ τ then w σ else 0) ≤ 2 * w κ := by
    rw [← sum_filter]
    have hsub : B.filter (fun σ => SamePartition σ τ) ⊆ {τ, fun v => !τ v} := by
      intro σ hσ
      rw [mem_filter] at hσ
      simp only [SamePartition] at hσ
      simp only [mem_insert, mem_singleton]
      rcases hσ.2 with h | h
      · exact Or.inl h.symm
      · right; rw [h]; funext v; simp
    calc ∑ σ ∈ B.filter (fun σ => SamePartition σ τ), w σ
        ≤ ∑ σ ∈ B.filter (fun σ => SamePartition σ τ), w κ :=
          sum_le_sum fun σ hσ => hκmax σ (mem_filter.1 hσ).1
      _ = #(B.filter (fun σ => SamePartition σ τ)) * w κ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * w κ := by
          refine mul_le_mul_of_nonneg_right ?_ (hw0 κ)
          have := (card_le_card hsub).trans card_le_two
          exact_mod_cast this
  have hR : W - 2 * w κ ≤ ∑ σ ∈ B, if ¬ SamePartition σ τ then w σ else 0 := by
    rw [hcompl (fun σ => SamePartition σ τ)]
    linarith
  have hFW : (∑ σ ∈ B, if MLFails p q σ G then w σ else 0) ≤ W :=
    sum_le_sum fun σ _ => by split_ifs <;> simp [hw0]
  by_cases hκ : MLFails p q κ G
  · -- another partition `ρ` has the weight of `κ`: the classes of `κ` and `ρ` weigh `4 w(κ)`
    obtain ⟨ρ, hρB, hκρ, hle⟩ := hκ
    have hρmax : w ρ = w κ := le_antisymm (hκmax ρ hρB) hle
    have h4 : 4 * w κ ≤ W := by
      have := hclass κ hκB
      have := hclass ρ hρB
      have hsum : (∑ σ ∈ B, if SamePartition κ σ then w σ else 0) +
          (∑ σ ∈ B, if SamePartition ρ σ then w σ else 0) ≤ W := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun σ _ => ?_
        by_cases h1 : SamePartition κ σ <;> by_cases h2 : SamePartition ρ σ
        · exfalso
          apply hκρ
          simp only [SamePartition] at h1 h2 ⊢
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · left; rw [← h2, h1]
          · right; rw [← h1, h2]; funext v; simp
          · right; rw [← h2, h1]
          · left; funext v; have := congrFun (h1.symm.trans h2) v; simpa using this.symm
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2, hw0]
      linarith
    linarith
  · -- maximum likelihood fails only off the class of `κ`
    have hF : (∑ σ ∈ B, if MLFails p q σ G then w σ else 0) ≤
        ∑ σ ∈ B, if ¬ SamePartition κ σ then w σ else 0 := by
      refine sum_le_sum fun σ _ => ?_
      by_cases h1 : MLFails p q σ G
      · have h2 : ¬ SamePartition κ σ := by
          rintro (h | h)
          · exact hκ (h ▸ h1)
          · rw [h] at h1; exact hκ ((dis_mlFails_compl p q κ G).1 h1)
        simp [h1, h2]
      · by_cases h2 : SamePartition κ σ <;> simp [h1, h2, hw0]
    rw [hcompl (fun σ => SamePartition κ σ), hclass κ hκB] at hF
    linarith

open Classical in
/-- The other half of `rt:map-optimal` for one graph `G`: a labelling `κ` of largest likelihood
among the balanced ones is the estimate of largest posterior weight. An estimate `τ` recovers the
partition for the labellings `τ` and `τ̄` only, of total weight at most `2 w(κ)`, and `κ` recovers
it on exactly that weight. -/
theorem dis_map_optimal_graph {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph (Fin n)) {κ : Fin n → Bool} (hκ : κ ∈ balancedLabellings n)
    (hmax : ∀ ρ ∈ balancedLabellings n, graphProb p q ρ G ≤ graphProb p q κ G)
    (τ : Fin n → Bool) :
    (∑ σ ∈ balancedLabellings n, if SamePartition σ τ then graphProb p q σ G else 0) ≤
      ∑ σ ∈ balancedLabellings n, if SamePartition σ κ then graphProb p q σ G else 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Subsingleton.elim τ κ]
  have hne : κ ≠ fun v => !κ v := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  have hκc : (fun v => !κ v) ∈ balancedLabellings n := dis_compl_mem_balanced hκ
  have hsub : (balancedLabellings n).filter (fun σ => SamePartition σ τ) ⊆ {τ, fun v => !τ v} := by
    intro σ hσ
    rw [mem_filter] at hσ
    simp only [SamePartition] at hσ
    simp only [mem_insert, mem_singleton]
    rcases hσ.2 with h | h
    · exact Or.inl h.symm
    · right; rw [h]; funext v; simp
  have hcard : (#((balancedLabellings n).filter (fun σ => SamePartition σ τ)) : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card hsub).trans card_le_two
  calc (∑ σ ∈ balancedLabellings n, if SamePartition σ τ then graphProb p q σ G else 0)
      = ∑ σ ∈ balancedLabellings n with SamePartition σ τ, graphProb p q σ G := by
        rw [sum_filter]
    _ ≤ ∑ σ ∈ balancedLabellings n with SamePartition σ τ, graphProb p q κ G :=
        sum_le_sum fun σ hσ => hmax σ (mem_filter.1 hσ).1
    _ ≤ 2 * graphProb p q κ G := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (graphProb_nonneg hp hq κ G)
    _ = ∑ σ ∈ {κ, fun v => !κ v}, graphProb p q σ G := by
        rw [sum_pair hne, graphProb_compl]; ring
    _ ≤ ∑ σ ∈ balancedLabellings n with SamePartition σ κ, graphProb p q σ G := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun σ _ _ => graphProb_nonneg hp hq σ G
        intro σ hσ
        simp only [mem_insert, mem_singleton] at hσ
        rw [mem_filter]
        rcases hσ with h | h
        · exact ⟨h ▸ hκ, Or.inl h.symm⟩
        · exact ⟨h ▸ hκc, Or.inr (by rw [h]; funext v; simp)⟩
    _ = _ := by rw [sum_filter]

end MAP

/-! ### Isolated vertices in both communities -/

section Failure

/-- From `μ (1 - p) ≤ (1 - p + μ) P`: `1 - P ≤ 1/μ + p`. -/
theorem dis_one_sub_le_of_bound {μ p P : ℝ} (hμ : 0 < μ) (hp0 : 0 ≤ p) (hP0 : 0 ≤ P)
    (hP1 : P ≤ 1) (h : μ * (1 - p) ≤ ((1 - p) + μ) * P) :
    1 - P ≤ 1 / μ + p := by
  have h1 : (1 - P) * μ ≤ 1 + p * μ := by nlinarith
  calc 1 - P ≤ (1 + p * μ) / μ := (le_div_iff₀ hμ).2 h1
    _ = 1 / μ + p := by field_simp

open Classical in
/-- With `μ = m (1 - p)^{m - 1} (1 - q)^m`, the expected number of isolated vertices in each
community, both communities have an isolated vertex with probability at least
`1 - 2 (1/μ + p)`. -/
theorem dis_isolated_both_ge {m : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp1 : p < 1)
    (hμ : 0 < (m : ℝ) * ((1 - p) ^ (m - 1) * (1 - q) ^ m)) :
    1 - 2 * (1 / ((m : ℝ) * ((1 - p) ^ (m - 1) * (1 - q) ^ m)) + p) ≤
      condProb p q (stdLabelling m) (fun G => (∃ i ∈ commA m, ∀ u, ¬ G.Adj i u) ∧
        (∃ j ∈ commB m, ∀ u, ¬ G.Adj j u)) := by
  classical
  have hA := condProb_exists_isolated_ge hp hq hp1 (stdLabelling m) (C := commA m)
    (D := commB m) (b := true) (fun u hu => mem_commA.1 hu)
    (fun u hu => by rw [mem_commB.1 hu]; simp)
  have hB := condProb_exists_isolated_ge hp hq hp1 (stdLabelling m) (C := commB m)
    (D := commA m) (b := false) (fun u hu => mem_commB.1 hu)
    (fun u hu => by rw [mem_commA.1 hu]; simp)
  rw [card_commA, card_commB] at hA hB
  have huniv : ∀ u : Fin (2 * m), u ∈ commA m ∪ commB m := fun u => by
    rw [commA_union_commB]; exact mem_univ u
  have huniv' : ∀ u : Fin (2 * m), u ∈ commB m ∪ commA m := fun u => by
    rw [union_comm, commA_union_commB]; exact mem_univ u
  have hA' := dis_one_sub_le_of_bound hμ hp.1 (condProb_nonneg hp hq (stdLabelling m) _)
    (condProb_le_one hp hq (stdLabelling m) _) hA
  have hB' := dis_one_sub_le_of_bound hμ hp.1 (condProb_nonneg hp hq (stdLabelling m) _)
    (condProb_le_one hp hq (stdLabelling m) _) hB
  have hA'' : condProb p q (stdLabelling m)
      (fun G => ∃ i ∈ commA m, ∀ u ∈ commA m ∪ commB m, ¬ G.Adj i u) ≤
      condProb p q (stdLabelling m) (fun G => ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u) :=
    condProb_mono hp hq (stdLabelling m) fun G ⟨i, hi, h⟩ => ⟨i, hi, fun u => h u (huniv u)⟩
  have hB'' : condProb p q (stdLabelling m)
      (fun G => ∃ i ∈ commB m, ∀ u ∈ commB m ∪ commA m, ¬ G.Adj i u) ≤
      condProb p q (stdLabelling m) (fun G => ∃ i ∈ commB m, ∀ u, ¬ G.Adj i u) :=
    condProb_mono hp hq (stdLabelling m) fun G ⟨i, hi, h⟩ => ⟨i, hi, fun u => h u (huniv' u)⟩
  have hand := condProb_and_ge hp hq (stdLabelling m) (fun G => ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u)
    (fun G => ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u)
  linarith

/-- If `p → 0` and the expected number `μ` of isolated vertices of a community tends to infinity,
both communities have an isolated vertex with high probability. -/
theorem dis_tendsto_isolated_both {p q : ℕ → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ m, q m ∈ Set.Icc (0 : ℝ) 1) (hp0 : Tendsto p atTop (𝓝 0))
    (hμ : Tendsto (fun m : ℕ => (m : ℝ) * ((1 - p m) ^ (m - 1) * (1 - q m) ^ m)) atTop atTop) :
    Tendsto (fun m => condProb (p m) (q m) (stdLabelling m) (fun G =>
      (∃ i ∈ commA m, ∀ u, ¬ G.Adj i u) ∧ (∃ j ∈ commB m, ∀ u, ¬ G.Adj j u))) atTop (𝓝 1) := by
  have hlow : Tendsto (fun m : ℕ =>
      1 - 2 * (1 / ((m : ℝ) * ((1 - p m) ^ (m - 1) * (1 - q m) ^ m)) + p m)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) * ((1 - p m) ^ (m - 1) * (1 - q m) ^ m)))
        atTop (𝓝 0) := by
      exact hμ.inv_tendsto_atTop.congr fun m => by simp only [Pi.inv_apply, one_div]
    simpa using tendsto_const_nhds.sub ((h1.add hp0).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun m => condProb_le_one (hp m) (hq m) _ _)
  filter_upwards [hp0.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
    hμ.eventually_gt_atTop 0] with m hp1 hμ0
  exact dis_isolated_both_ge (hp m) (hq m) hp1 hμ0

/-- If `p → 0` and `μ → ∞`, maximum likelihood fails with high probability: both communities have
an isolated vertex, and swapping them gives another partition with the same likelihood. -/
theorem dis_tendsto_mlFails {p q : ℕ → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ m, q m ∈ Set.Icc (0 : ℝ) 1) (hp0 : Tendsto p atTop (𝓝 0))
    (hμ : Tendsto (fun m : ℕ => (m : ℝ) * ((1 - p m) ^ (m - 1) * (1 - q m) ^ m)) atTop atTop) :
    Tendsto (fun m => sbmProb (2 * m) (p m) (q m) (MLFails (p m) (q m))) atTop (𝓝 1) := by
  simp_rw [dis_sbmProb_mlFails]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (dis_tendsto_isolated_both hp hq hp0 hμ)
    tendsto_const_nhds ?_ (Eventually.of_forall fun m => condProb_le_one (hp m) (hq m) _ _)
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact condProb_mono (hp m) (hq m) _ fun G ⟨⟨i, hi, hiG⟩, ⟨j, hj, hjG⟩⟩ =>
    dis_mlFails_of_isolated hm (p m) (q m) G hi hj hiG hjG

end Failure

/-! ### Asymptotics of the edge probabilities -/

section Asymptotics

/-- The lower bound `μ ≥ m exp(-m p - 2 m p²) exp(-m q - 2 m q²)` for `p, q ≤ 1/2`. -/
theorem dis_mu_ge (m : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hq : q ≤ 1 / 2) :
    (m : ℝ) * (exp (-(m * p) - 2 * m * p ^ 2) * exp (-(m * q) - 2 * m * q ^ 2)) ≤
      (m : ℝ) * ((1 - p) ^ (m - 1) * (1 - q) ^ m) := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have h1 : (1 - p) ^ m ≤ (1 - p) ^ (m - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le m 1)
  have h2 := exp_le_one_sub_pow hp m
  have h3 := exp_le_one_sub_pow hq m
  exact mul_le_mul (h2.trans h1) h3 (exp_pos _).le (pow_nonneg (by linarith) _)

/-- In the regime `p = α log n / n`, `q = β log n / n` with `α + β < 2`, the expected number of
isolated vertices of a community, `μ = m (1 - p)^{m - 1} (1 - q)^m`, is at least
`(1/2) (2m)^{1 - (α + β)/2 - o(1)}` and tends to infinity. -/
theorem dis_tendsto_mu_log {α β : ℝ} (hα : 0 ≤ α) (h : α + β < 2) :
    Tendsto (fun m : ℕ => (m : ℝ) * ((1 - edgeProb α (2 * m)) ^ (m - 1) *
      (1 - edgeProb β (2 * m)) ^ m)) atTop atTop := by
  set c₀ := 1 - (α + β) / 2 with hc₀def
  set K := (α ^ 2 + β ^ 2) / 2 with hK
  have hc₀ : 0 < c₀ := by linarith
  have hf : Tendsto (fun m : ℕ => 1 / 2 * exp (log (2 * m : ℝ) *
      (c₀ - K * (log (2 * m : ℝ) / m)))) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ => c₀ - K * (log (2 * m : ℝ) / m)) atTop (𝓝 c₀) := by
      simpa using tendsto_const_nhds.sub (tendsto_log_two_mul_div.const_mul K)
    exact (tendsto_exp_atTop.comp (tendsto_log_two_mul_atTop.atTop_mul_pos hc₀ h1)).const_mul_atTop
      (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hf
  filter_upwards [edgeProb_two_mul_eventually_eq α, edgeProb_two_mul_eventually_eq β,
    (tendsto_edgeProb_two_mul α).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_edgeProb_two_mul β).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop 1] with m hpα hpβ hpα2 hpβ2 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans ?_ (dis_mu_ge m (edgeProb_mem_Icc hα _).1 hpα2 hpβ2)
  rw [hpα, hpβ]
  set L := log (2 * m : ℝ) with hL
  have hexpL : exp L = 2 * m := exp_log (by positivity)
  have hexp : L * (c₀ - K * (L / m)) = L + ((-(m * (α * L / (2 * m))) -
      2 * m * (α * L / (2 * m)) ^ 2) + (-(m * (β * L / (2 * m))) -
      2 * m * (β * L / (2 * m)) ^ 2)) := by
    rw [hc₀def, hK]
    field_simp
    ring
  rw [hexp, exp_add, exp_add, hexpL]
  apply le_of_eq
  ring

/-- In the sparse regime `p = a/n`, `q = b/n`, the expected number of isolated vertices of a
community, `μ ≥ m e^{-(a + b)/2 - O(1/m)}`, tends to infinity. -/
theorem dis_tendsto_mu_sparse {a b : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ => (m : ℝ) * ((1 - min 1 (a / (2 * m))) ^ (m - 1) *
      (1 - min 1 (b / (2 * m))) ^ m)) atTop atTop := by
  have hf : Tendsto (fun m : ℕ => (m : ℝ) * (exp (-(a / 2) - a ^ 2 / 2) *
      exp (-(b / 2) - b ^ 2 / 2))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h0 : ∀ c : ℝ, Tendsto (fun m : ℕ => c / (2 * m)) atTop (𝓝 0) := by
    intro c
    have := tendsto_const_div_atTop_nhds_zero_nat (c / 2)
    refine this.congr fun m => ?_
    ring
  refine tendsto_atTop_mono' _ ?_ hf
  filter_upwards [eventually_ge_atTop 1,
    (h0 a).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (h0 b).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with m hm ha2 hb2
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  refine le_trans ?_ (dis_mu_ge m (by positivity) ha2 hb2)
  have key : ∀ c : ℝ, -(c / 2) - c ^ 2 / 2 ≤ -(m * (c / (2 * m))) - 2 * m * (c / (2 * m)) ^ 2 := by
    intro c
    have e1 : (m : ℝ) * (c / (2 * m)) = c / 2 := by field_simp
    have e2 : 2 * (m : ℝ) * (c / (2 * m)) ^ 2 = c ^ 2 / (2 * m) := by field_simp
    rw [e1, e2]
    have : c ^ 2 / (2 * m) ≤ c ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg c) (by norm_num) (by linarith)
    linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul (exp_le_exp.2 (key a)) (exp_le_exp.2 (key b))
    (exp_pos _).le (exp_pos _).le) (Nat.cast_nonneg _)

end Asymptotics

/-! ### Induced subgraphs and the Erdős–Rényi graph -/

section ErdosRenyi

variable {n : ℕ}

open Classical in
/-- The bridge to `G(k, r)`: if `f : Fin k → Fin n` is strictly monotone and every pair of its
image is an edge with probability `r`, the graph that `f` pulls back is the Erdős–Rényi graph
`G(k, r)`. -/
theorem dis_condProb_comap_eq_erProb {k : ℕ} {p q r : ℝ} (σ : Fin n → Bool) (f : Fin k → Fin n)
    (hf : StrictMono f) (hw : ∀ u v, u < v → pairWeight p q σ (f u, f v) = r)
    (E : SimpleGraph (Fin k) → Prop) :
    condProb p q σ (fun G => E (G.comap f)) = External.ErdosRenyi1959.erProb k r E := by
  classical
  set F : Fin k × Fin k → Fin n × Fin n := fun x => (f x.1, f x.2) with hF
  have hFinj : Function.Injective F := fun x y h => by
    simp only [hF, Prod.mk.injEq] at h
    exact Prod.ext (hf.injective h.1) (hf.injective h.2)
  have hP : (pairs k).image F ⊆ pairs n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_pairs.2 (hf (mem_pairs.1 hy))
  have hcomap : ∀ G G' : SimpleGraph (Fin n),
      (∀ x ∈ (pairs k).image F, (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) → G.comap f = G'.comap f := by
    intro G G' h
    ext u v
    simp only [SimpleGraph.comap_adj]
    rcases lt_trichotomy u v with huv | rfl | huv
    · exact h (f u, f v) (mem_image.2 ⟨(u, v), mem_pairs.2 huv, rfl⟩)
    · simp
    · rw [G.adj_comm, G'.adj_comm]
      exact h (f v, f u) (mem_image.2 ⟨(v, u), mem_pairs.2 huv, rfl⟩)
  rw [condProb_eq_sum_powerset p q σ hP _ (fun G G' h => by rw [hcomap G G' h])]
  unfold External.ErdosRenyi1959.erProb
  rw [sum_graphs, powerset_image, sum_image (fun a _ b _ h => image_injective hFinj h)]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_powerset] at hb
  have hg : (graphOfPairs (b.image F)).comap f = graphOfPairs b := by
    ext u v
    simp only [SimpleGraph.comap_adj, graphOfPairs, SimpleGraph.fromRel_adj, ne_eq,
      hf.injective.eq_iff]
    have h1 : (f u, f v) ∈ b.image F ↔ (u, v) ∈ b :=
      show F (u, v) ∈ b.image F ↔ _ from hFinj.mem_finset_image
    have h2 : (f v, f u) ∈ b.image F ↔ (v, u) ∈ b :=
      show F (v, u) ∈ b.image F ↔ _ from hFinj.mem_finset_image
    rw [h1, h2]
  have herg : ∀ H : SimpleGraph (Fin k),
      External.ErdosRenyi1959.erGraphProb r H = graphProb r r (fun _ => true) H := by
    intro H
    unfold External.ErdosRenyi1959.erGraphProb graphProb
    simp
  have hwt : subsetWeight (pairWeight p q σ) ((pairs k).image F) (b.image F) =
      External.ErdosRenyi1959.erGraphProb r (graphOfPairs b) := by
    rw [subsetWeight_const (r := r) ?_ (image_subset_image hb), card_image_of_injective _ hFinj,
      card_image_of_injective _ hFinj, herg, graphProb_graphOfPairs r r _ hb]
    · exact (subsetWeight_const (fun x _ => by simp [pairWeight]) hb).symm
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact hw y.1 y.2 (mem_pairs.1 hy)
  rw [hg, hwt]

/-- The subgraph induced on the image of an injective map is isomorphic to the graph it pulls
back, so one is connected exactly when the other is. -/
theorem dis_induce_connected_iff {k : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f : Fin k → Fin n) (hf : Function.Injective f) (hS : ∀ v, v ∈ S ↔ ∃ u, f u = v) :
    (G.induce (S : Set (Fin n))).Connected ↔ (G.comap f).Connected := by
  let e : Fin k ≃ (S : Set (Fin n)) := Equiv.ofBijective
    (fun u => ⟨f u, (hS _).2 ⟨u, rfl⟩⟩)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun w => by
      obtain ⟨u, hu⟩ := (hS w.1).1 w.2
      exact ⟨u, Subtype.ext hu⟩⟩
  let iso : G.comap f ≃g G.induce (S : Set (Fin n)) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; exact Iff.rfl }
  exact iso.connected_iff.symm

/-- The first half of `Fin (2 m)`, the community `A`. -/
def dis_embA (m : ℕ) : Fin m → Fin (2 * m) := fun v => ⟨v.val, by omega⟩

/-- The second half of `Fin (2 m)`, the community `B`. -/
def dis_embB (m : ℕ) : Fin m → Fin (2 * m) := fun v => ⟨m + v.val, by omega⟩

theorem dis_embA_strictMono (m : ℕ) : StrictMono (dis_embA m) :=
  fun a b h => by simp only [dis_embA, Fin.mk_lt_mk]; exact h

theorem dis_embB_strictMono (m : ℕ) : StrictMono (dis_embB m) :=
  fun a b h => by simp only [dis_embB, Fin.mk_lt_mk]; exact Nat.add_lt_add_left h m

theorem dis_mem_commA_iff (m : ℕ) (v : Fin (2 * m)) : v ∈ commA m ↔ ∃ u, dis_embA m u = v := by
  rw [mem_commA]
  simp only [stdLabelling, decide_eq_true_eq, dis_embA]
  constructor
  · intro h; exact ⟨⟨v.val, h⟩, rfl⟩
  · rintro ⟨u, rfl⟩; exact u.2

theorem dis_mem_commB_iff (m : ℕ) (v : Fin (2 * m)) : v ∈ commB m ↔ ∃ u, dis_embB m u = v := by
  rw [mem_commB]
  simp only [stdLabelling, decide_eq_false_iff_not, not_lt, dis_embB]
  constructor
  · intro h; exact ⟨⟨v.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
  · rintro ⟨u, rfl⟩; simp

/-- Given the standard labelling, the community `A` is the Erdős–Rényi graph `G(m, p)`. -/
theorem dis_condProb_induceA_connected (m : ℕ) (p q : ℝ) :
    condProb p q (stdLabelling m)
        (fun G => (G.induce (commA m : Set (Fin (2 * m)))).Connected) =
      External.ErdosRenyi1959.erProb m p fun H => H.Connected := by
  rw [← dis_condProb_comap_eq_erProb (p := p) (q := q) (stdLabelling m) (dis_embA m)
    (dis_embA_strictMono m) (fun u v _ => by
      simp [pairWeight, stdLabelling, dis_embA, u.2, v.2])]
  congr 1
  funext G
  exact propext (dis_induce_connected_iff G _ _ (dis_embA_strictMono m).injective
    (dis_mem_commA_iff m))

/-- Given the standard labelling, the community `B` is the Erdős–Rényi graph `G(m, p)`. -/
theorem dis_condProb_induceB_connected (m : ℕ) (p q : ℝ) :
    condProb p q (stdLabelling m)
        (fun G => (G.induce (commB m : Set (Fin (2 * m)))).Connected) =
      External.ErdosRenyi1959.erProb m p fun H => H.Connected := by
  rw [← dis_condProb_comap_eq_erProb (p := p) (q := q) (stdLabelling m) (dis_embB m)
    (dis_embB_strictMono m) (fun u v _ => by simp [pairWeight, stdLabelling, dis_embB])]
  congr 1
  funext G
  exact propext (dis_induce_connected_iff G _ _ (dis_embB_strictMono m).injective
    (dis_mem_commB_iff m))

end ErdosRenyi

/-! ### Connectivity: the union bound over the cuts -/

section Connectivity

variable {n : ℕ}

open Classical in
/-- A disconnected graph on `Fin (2 m)` has a set `T` of at most `m` vertices, not empty, with no
edge between `T` and its complement: the component of a vertex, or its complement. -/
theorem dis_exists_cut_of_not_connected {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (2 * m)))
    (h : ¬ G.Connected) :
    ∃ T ∈ (univ : Finset (Fin (2 * m))).powerset.filter (fun T => 1 ≤ #T ∧ #T ≤ m),
      ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v := by
  classical
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hpre : ¬ G.Preconnected := fun hp => h ⟨hp⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hpre
  obtain ⟨u, v, huv⟩ := hpre
  set S : Finset (Fin (2 * m)) := univ.filter fun w => G.Reachable u w with hS
  have huS : u ∈ S := by simp [hS]
  have hvS : v ∉ S := by simp [hS, huv]
  have hcut : ∀ w ∈ S, ∀ w' ∉ S, ¬ G.Adj w w' := by
    intro w hw w' hw' hadj
    simp only [hS, mem_filter, mem_univ, true_and] at hw hw'
    exact hw' (hw.trans hadj.reachable)
  have hcard : #Sᶜ = 2 * m - #S := by rw [card_compl, Fintype.card_fin]
  have hS2 : #S ≤ 2 * m := by
    have := card_le_univ S
    rwa [Fintype.card_fin] at this
  by_cases hsm : #S ≤ m
  · exact ⟨S, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), card_pos.2 ⟨u, huS⟩, hsm⟩,
      fun w hw w' hw' => hcut w hw w' (mem_compl.1 hw')⟩
  · have hpos : 1 ≤ #Sᶜ := card_pos.2 ⟨v, mem_compl.2 hvS⟩
    refine ⟨Sᶜ, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hpos, by omega⟩,
      fun w hw w' hw' => ?_⟩
    rw [compl_compl] at hw'
    exact fun hadj => hcut w' hw' w (mem_compl.1 hw) hadj.symm

open Classical in
/-- The probability that no edge joins `T` to its complement is
`∏_{u ∈ T, v ∉ T} (1 - w(u, v))`. -/
theorem dis_condProb_noCut (p q : ℝ) (σ : Fin n → Bool) (T : Finset (Fin n)) :
    condProb p q σ (fun G => ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v) =
      ∏ y ∈ T ×ˢ Tᶜ, (1 - pairWeight p q σ (y.1, y.2)) := by
  classical
  set g : Fin n × Fin n → Fin n × Fin n := fun y => sortPair y.1 y.2 with hg
  have hinj : Set.InjOn g (T ×ˢ Tᶜ : Finset (Fin n × Fin n)) := by
    intro y hy y' hy' h
    rw [mem_coe, mem_product, mem_compl] at hy hy'
    rcases sortPair_eq_sortPair h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hy.1) hy'.2
  have hne : ∀ y ∈ T ×ˢ Tᶜ, y.1 ≠ y.2 := fun y hy h => by
    rw [mem_product, mem_compl] at hy
    exact hy.2 (h ▸ hy.1)
  have hsub : (T ×ˢ Tᶜ).image g ⊆ pairs n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact sortPair_mem_pairs (hne y hy)
  have hev : (fun G : SimpleGraph (Fin n) => ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v) =
      fun G => ∀ x ∈ (T ×ˢ Tᶜ).image g, ¬ G.Adj x.1 x.2 := by
    funext G
    apply propext
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rw [hg, adj_sortPair]
      rw [mem_product] at hy
      exact h y.1 hy.1 y.2 hy.2
    · intro h u hu v hv
      have := h (sortPair u v) (mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, rfl⟩)
      rwa [adj_sortPair] at this
  rw [hev, condProb_noEdges p q σ hsub, prod_image hinj]
  refine prod_congr rfl fun y _ => ?_
  have hs := sortPair_symm (g := fun a b => pairWeight p q σ (a, b))
    (fun a b => by simp only [pairWeight, eq_comm]) y.1 y.2
  rw [Prod.mk.eta] at hs
  rw [hg]
  simp only
  rw [hs]

/-- `∏ (1 - w_i) ≤ exp(-∑ w_i)` for `w_i ≤ 1`. -/
theorem dis_prod_one_sub_le_exp {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw1 : ∀ i ∈ s, w i ≤ 1) : ∏ i ∈ s, (1 - w i) ≤ exp (-∑ i ∈ s, w i) := by
  rw [← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun i hi => by linarith [hw1 i hi])
    (fun i _ => by linarith [Real.add_one_le_exp (-w i)])

open Classical in
/-- A vertex set `T` and its complement split a set of the form `{v | P v}`. -/
theorem dis_card_filter_add_compl (T : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    #(T.filter P) + #(Tᶜ.filter P) = #(univ.filter P) := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_compl_right))]
  congr 1
  ext v
  simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
  tauto

open Classical in
/-- Given the standard labelling, each label is carried by `m` vertices. -/
theorem dis_card_label (m : ℕ) (c : Bool) :
    #(univ.filter fun v : Fin (2 * m) => stdLabelling m v = c) = m := by
  cases c
  · exact card_commB m
  · exact card_commA m

open Classical in
/-- The expected number of edges between `T` and its complement, `∑_{u ∈ T, v ∉ T} w(u, v)`,
is at least `(p + q) s (m - s)` and at least `q s m / 2`, for `|T| = s ≤ m`. -/
theorem dis_sum_cut_ge {m : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (T : Finset (Fin (2 * m)))
    (hT : #T ≤ m) :
    (p + q) * #T * (m - #T) ≤ ∑ u ∈ T, ∑ v ∈ Tᶜ, pairWeight p q (stdLabelling m) (u, v) ∧
      q * #T * m / 2 ≤ ∑ u ∈ T, ∑ v ∈ Tᶜ, pairWeight p q (stdLabelling m) (u, v) := by
  classical
  set σ := stdLabelling m with hσ
  -- the sum at one vertex
  have hrow : ∀ u, ∑ v ∈ Tᶜ, pairWeight p q σ (u, v) =
      p * #(Tᶜ.filter fun v => σ u = σ v) + q * #(Tᶜ.filter fun v => ¬ σ u = σ v) := by
    intro u
    simp only [pairWeight]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  -- the vertices outside `T` with a given label relative to `u`
  have hsame : ∀ u, (#(Tᶜ.filter fun v => σ u = σ v) : ℝ) =
      m - #(T.filter fun v => σ u = σ v) := by
    intro u
    have h := dis_card_filter_add_compl T (fun v => σ u = σ v)
    have h2 : #(univ.filter fun v => σ u = σ v) = m := by
      rw [show (univ.filter fun v => σ u = σ v) =
        univ.filter (fun v => stdLabelling m v = σ u) by ext v; simp [hσ, eq_comm]]
      exact dis_card_label m (σ u)
    rw [h2] at h
    have : (#(T.filter fun v => σ u = σ v) : ℝ) + #(Tᶜ.filter fun v => σ u = σ v) = m := by
      exact_mod_cast h
    linarith
  have hdiff : ∀ u, (#(Tᶜ.filter fun v => ¬ σ u = σ v) : ℝ) =
      m - #(T.filter fun v => ¬ σ u = σ v) := by
    intro u
    have h := dis_card_filter_add_compl T (fun v => ¬ σ u = σ v)
    have h2 : #(univ.filter fun v => ¬ σ u = σ v) = m := by
      rw [show (univ.filter fun v => ¬ σ u = σ v) =
        univ.filter (fun v => stdLabelling m v = !σ u) by
          ext v
          simp only [mem_filter, mem_univ, true_and, ← hσ]
          cases h1 : σ u <;> cases h2 : σ v <;> simp]
      exact dis_card_label m (!σ u)
    rw [h2] at h
    have : (#(T.filter fun v => ¬ σ u = σ v) : ℝ) + #(Tᶜ.filter fun v => ¬ σ u = σ v) = m := by
      exact_mod_cast h
    linarith
  have hT' : (#T : ℝ) ≤ m := by exact_mod_cast hT
  constructor
  · -- each vertex of `T` has at least `m - s` vertices of each label outside `T`
    have h1 : ∀ u ∈ T, (p + q) * (m - #T) ≤ ∑ v ∈ Tᶜ, pairWeight p q σ (u, v) := by
      intro u _
      rw [hrow, hsame, hdiff]
      have e1 : (#(T.filter fun v => σ u = σ v) : ℝ) ≤ #T := by
        exact_mod_cast card_filter_le _ _
      have e2 : (#(T.filter fun v => ¬ σ u = σ v) : ℝ) ≤ #T := by
        exact_mod_cast card_filter_le _ _
      nlinarith
    calc (p + q) * #T * (m - #T) = ∑ u ∈ T, (p + q) * (m - #T) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum h1
  · -- the pairs across the communities: `a (m - b) + b (m - a) ≥ s m / 2`
    set a := #(T.filter fun v => σ v = true) with ha
    set b := #(T.filter fun v => σ v = false) with hb
    have hab : a + b = #T := by
      rw [ha, hb]
      have := card_filter_add_card_filter_not (s := T) (fun v => σ v = true)
      simp only [Bool.not_eq_true] at this
      exact this
    have hother : ∀ u ∈ T, (#(T.filter fun v => ¬ σ u = σ v) : ℝ) =
        if σ u = true then (b : ℝ) else (a : ℝ) := by
      intro u _
      cases h1 : σ u
      · simp only [Bool.false_eq_true, ↓reduceIte, ha]
        congr 2
        ext v
        cases h2 : σ v <;> simp [h2]
      · simp only [↓reduceIte, hb]
        congr 2
        ext v
        cases h2 : σ v <;> simp [h2]
    have hsum : ∑ u ∈ T, (#(T.filter fun v => ¬ σ u = σ v) : ℝ) = 2 * a * b := by
      rw [sum_congr rfl hother, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have e1 : #(T.filter fun u => σ u = true) = a := rfl
      have e2 : #(T.filter fun u => ¬ σ u = true) = b := by
        rw [hb]; congr 1
      rw [e1, e2]
      ring
    have h1 : ∀ u ∈ T, q * (m - #(T.filter fun v => ¬ σ u = σ v)) ≤
        ∑ v ∈ Tᶜ, pairWeight p q σ (u, v) := by
      intro u _
      rw [hrow, ← hdiff]
      have : (0 : ℝ) ≤ p * #(Tᶜ.filter fun v => σ u = σ v) :=
        mul_nonneg hp (Nat.cast_nonneg _)
      linarith
    have h2 : q * #T * m / 2 ≤ ∑ u ∈ T, q * (m - #(T.filter fun v => ¬ σ u = σ v)) := by
      rw [← mul_sum, sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]
      have hab' : (a : ℝ) + b = #T := by exact_mod_cast hab
      have hm : (a : ℝ) + b ≤ m := by linarith
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      rw [← hab']
      nlinarith [sq_nonneg ((a : ℝ) - b), mul_nonneg hq (mul_nonneg (add_nonneg ha0 hb0)
        (sub_nonneg.2 hm))]
    exact h2.trans (sum_le_sum h1)

open Classical in
/-- **The union bound over the cuts**: if a cut of `s ≤ δ m` vertices has expected size at least
`(1 + κ) s L`, with `2m = e^L`, and a cut of more than `δ m` vertices has
`exp(-q s m / 2) ≤ ε`, then the graph is disconnected with probability at most
`r/(1 - r) + 4^m ε`, `r = e^{-κ L} < 1`: the cuts of `s` vertices number `C(2m, s) ≤ e^{s L}`, and
all of them number `4^m`. -/
theorem dis_not_connected_le {m : ℕ} (hm : 1 ≤ m) {p q L κ δ ε : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hL : exp L = 2 * m)
    (hr : exp (-(κ * L)) < 1) (hε : 0 ≤ ε)
    (h1 : ∀ s : ℕ, (s : ℝ) ≤ δ * m → (1 + κ) * s * L ≤ (p + q) * s * (m - s))
    (h2 : ∀ s : ℕ, δ * m < s → exp (-(q * s * m / 2)) ≤ ε) :
    condProb p q (stdLabelling m) (fun G => ¬ G.Connected) ≤
      exp (-(κ * L)) / (1 - exp (-(κ * L))) + ε * 4 ^ m := by
  classical
  set σ := stdLabelling m
  set r := exp (-(κ * L)) with hrdef
  have hr0 : 0 ≤ r := (exp_pos _).le
  set 𝒯 := (univ : Finset (Fin (2 * m))).powerset.filter (fun T => 1 ≤ #T ∧ #T ≤ m) with h𝒯
  set f : ℕ → ℝ := fun s => if 1 ≤ s then exp (-((1 + κ) * s * L)) + ε else 0 with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [hf]; split_ifs
    · exact add_nonneg (exp_pos _).le hε
    · exact le_rfl
  -- one cut
  have hcut : ∀ T ∈ 𝒯, condProb p q σ (fun G => ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v) ≤ f #T := by
    intro T hT
    rw [h𝒯, mem_filter] at hT
    obtain ⟨-, hT1, hTm⟩ := hT
    rw [dis_condProb_noCut]
    have hw1 : ∀ y ∈ T ×ˢ Tᶜ, pairWeight p q σ (y.1, y.2) ≤ 1 := fun y _ => by
      unfold pairWeight; split_ifs; exacts [hp.2, hq.2]
    refine (dis_prod_one_sub_le_exp _ _ hw1).trans ?_
    rw [sum_product]
    obtain ⟨hi, hii⟩ := dis_sum_cut_ge hp.1 hq.1 T hTm
    simp only [hf, hT1, ↓reduceIte]
    by_cases hs : (#T : ℝ) ≤ δ * m
    · have := h1 #T hs
      have : exp (-∑ u ∈ T, ∑ v ∈ Tᶜ, pairWeight p q σ (u, v)) ≤ exp (-((1 + κ) * #T * L)) :=
        exp_le_exp.2 (by linarith)
      linarith
    · push Not at hs
      have h3 := h2 #T hs
      have : exp (-∑ u ∈ T, ∑ v ∈ Tᶜ, pairWeight p q σ (u, v)) ≤ exp (-(q * #T * m / 2)) :=
        exp_le_exp.2 (by linarith)
      linarith [(exp_pos (-((1 + κ) * #T * L))).le]
  -- a disconnected graph has a cut with no edge
  have hmono : condProb p q σ (fun G => ¬ G.Connected) ≤
      condProb p q σ (fun G => ∃ T ∈ 𝒯, ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v) :=
    condProb_mono hp hq σ fun G hG => dis_exists_cut_of_not_connected hm G hG
  refine hmono.trans ((condProb_exists_le hp hq σ 𝒯 _).trans ?_)
  refine (sum_le_sum hcut).trans ?_
  -- count the cuts by their size
  have hsub : ∑ T ∈ 𝒯, f #T ≤ ∑ T ∈ (univ : Finset (Fin (2 * m))).powerset, f #T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => hf0 _
  refine hsub.trans ?_
  rw [sum_powerset_apply_card, card_univ, Fintype.card_fin]
  have hterm : ∀ s ∈ range (2 * m + 1), (2 * m).choose s • f s ≤
      (if 1 ≤ s then r ^ s else 0) + (2 * m).choose s * ε := by
    intro s _
    rw [nsmul_eq_mul]
    simp only [hf]
    split_ifs with hs
    · have hc : ((2 * m).choose s : ℝ) ≤ (2 * m : ℝ) ^ s := by
        exact_mod_cast Nat.choose_le_pow (2 * m) s
      have he : (2 * m : ℝ) ^ s * exp (-((1 + κ) * s * L)) = r ^ s := by
        rw [← hL, ← exp_natCast_mul, ← exp_add, hrdef, ← exp_natCast_mul]
        ring_nf
      have := mul_le_mul_of_nonneg_right hc (exp_pos (-((1 + κ) * s * L))).le
      nlinarith
    · simp only [mul_zero, zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) hε
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  have hchoose : ∑ s ∈ range (2 * m + 1), ((2 * m).choose s : ℝ) = 4 ^ m := by
    have := Nat.sum_range_choose (2 * m)
    rw [pow_mul] at this
    norm_num at this
    exact_mod_cast this
  rw [hchoose]
  have hgeom : ∑ s ∈ range (2 * m + 1), (if 1 ≤ s then r ^ s else 0) ≤ r / (1 - r) := by
    rw [sum_range_succ']
    simp only [Nat.le_add_left, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false,
      add_zero, pow_succ]
    rw [← sum_mul, range_eq_Ico]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := 2 * m) hr0 hr
    rw [pow_zero] at this
    calc (∑ i ∈ Ico 0 (2 * m), r ^ i) * r ≤ 1 / (1 - r) * r :=
          mul_le_mul_of_nonneg_right this hr0
      _ = r / (1 - r) := by ring
  linarith

open Classical in
/-- **Connectivity above the threshold** (the union bound over the cuts; the paper states it
without proof, from Erdős and Rényi): for `α ≥ 0`, `β > 0` and `(α + β)/2 > 1`, the graph is
connected with high probability, given the standard labelling. A cut of `s` vertices has expected
size at least `(p + q) s (m - s)`, which is `(1 + κ) s log n` for `s ≤ δ m`, and at least
`q s m / 2 ≥ β δ m log n / 4` for `s > δ m`. -/
theorem dis_tendsto_connected {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (h : 2 < α + β) :
    Tendsto (fun m : ℕ => condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => ¬ G.Connected)) atTop (𝓝 0) := by
  set κ := (α + β - 2) / 4 with hκ
  set δ := 1 / 2 - 1 / (α + β) with hδ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hab : 0 < α + β := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    have : 1 / (α + β) < 1 / 2 := by
      rw [div_lt_div_iff₀ hab (by norm_num)]; linarith
    linarith
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; have : 0 < 1 / (α + β) := by positivity
                             linarith
  have hc : (α + β) / 2 * (1 - δ) = 1 + κ := by
    rw [hδ, hκ]; field_simp; ring
  -- the bound and its limit
  set B : ℕ → ℝ := fun m => exp (-(κ * log (2 * m : ℝ))) / (1 - exp (-(κ * log (2 * m : ℝ)))) +
    exp (-(β * δ * m * log (2 * m : ℝ) / 4)) * 4 ^ m with hB
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have hr : Tendsto (fun m : ℕ => exp (-(κ * log (2 * m : ℝ)))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_log_two_mul_atTop.const_mul_atTop hκ0))
    have h1 : Tendsto (fun m : ℕ => exp (-(κ * log (2 * m : ℝ))) /
        (1 - exp (-(κ * log (2 * m : ℝ))))) atTop (𝓝 0) := by
      have h := hr.div (tendsto_const_nhds.sub hr) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [zero_div] at h
      exact h.congr fun m => rfl
    have h2 : Tendsto (fun m : ℕ => exp (-(β * δ * m * log (2 * m : ℝ) / 4)) * 4 ^ m) atTop
        (𝓝 0) := by
      have hexp : Tendsto (fun m : ℕ => exp (-(m : ℝ))) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (Eventually.of_forall fun m => by positivity) ?_
      have hL := tendsto_log_two_mul_atTop.eventually_ge_atTop ((log 4 + 1) * 4 / (β * δ))
      filter_upwards [hL] with m hm
      have hβδ : 0 < β * δ := mul_pos hβ hδ0
      have h4 : (4 : ℝ) ^ m = exp (m * log 4) := by
        rw [exp_natCast_mul, exp_log (by norm_num)]
      rw [h4, ← exp_add]
      apply exp_le_exp.2
      have : (log 4 + 1) ≤ β * δ * log (2 * m : ℝ) / 4 := by
        rw [div_le_iff₀ hβδ] at hm
        linarith
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBlim
    (Eventually.of_forall fun m => condProb_nonneg (edgeProb_mem_Icc hα _)
      (edgeProb_mem_Icc hβ.le _) _ _) ?_
  filter_upwards [edgeProb_two_mul_eventually_eq α, edgeProb_two_mul_eventually_eq β,
    eventually_ge_atTop 1] with m hpα hpβ hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set L := log (2 * m : ℝ) with hLdef
  have hL0 : 0 < L := log_pos (by linarith)
  have hexpL : exp L = 2 * m := exp_log (by positivity)
  show _ ≤ exp (-(κ * L)) / (1 - exp (-(κ * L))) + exp (-(β * δ * m * L / 4)) * 4 ^ m
  refine dis_not_connected_le (δ := δ) hm (edgeProb_mem_Icc hα _) (edgeProb_mem_Icc hβ.le _) hexpL
    (by rw [Real.exp_lt_one_iff]; nlinarith) (exp_pos _).le (fun s hs => ?_) (fun s hs => ?_)
  · -- small cuts
    rw [hpα, hpβ]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hpq : (α * L / (2 * m) + β * L / (2 * m)) * m = (α + β) / 2 * L := by
      field_simp
    have hms : (m : ℝ) * (1 - δ) ≤ m - s := by nlinarith
    have hpq0 : 0 ≤ α * L / (2 * m) + β * L / (2 * m) := by positivity
    calc (1 + κ) * s * L = (α + β) / 2 * (1 - δ) * s * L := by rw [hc]
      _ = (α * L / (2 * m) + β * L / (2 * m)) * s * (m * (1 - δ)) := by
          linear_combination ((1 - δ) * s) * hpq.symm
      _ ≤ (α * L / (2 * m) + β * L / (2 * m)) * s * (m - s) :=
          mul_le_mul_of_nonneg_left hms (mul_nonneg hpq0 hs0)
  · -- large cuts
    rw [hpβ]
    apply exp_le_exp.2
    have hq0 : 0 ≤ β * L / (2 * m) := by positivity
    have : β * L / (2 * m) * (δ * m) * m / 2 ≤ β * L / (2 * m) * s * m / 2 := by
      have := mul_le_mul_of_nonneg_left hs.le hq0
      nlinarith
    have e : β * L / (2 * m) * (δ * m) * m / 2 = β * δ * m * L / 4 := by
      field_simp; ring
    linarith

/-- Two labellings for which every edge of a connected graph crosses the communities describe the
same partition: along a walk, whether the two labellings agree does not change. -/
theorem dis_samePartition_of_connected {σ τ : Fin n → Bool} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hσ : ∀ u v, G.Adj u v → σ u ≠ σ v)
    (hτ : ∀ u v, G.Adj u v → τ u ≠ τ v) : SamePartition σ τ := by
  have step : ∀ a b, G.Adj a b → (σ a = τ a ↔ σ b = τ b) := by
    intro a b hab
    have h1 := hσ a b hab
    have h2 := hτ a b hab
    revert h1 h2
    cases σ a <;> cases σ b <;> cases τ a <;> cases τ b <;> simp
  have key : ∀ u v, G.Reachable u v → (σ u = τ u ↔ σ v = τ v) := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (step _ _ hadj).trans ih
  obtain ⟨v₀⟩ := hG.nonempty
  by_cases h0 : σ v₀ = τ v₀
  · left
    funext v
    exact ((key v₀ v (hG.preconnected v₀ v)).1 h0).symm
  · right
    funext v
    have : ¬ σ v = τ v := fun h => h0 ((key v₀ v (hG.preconnected v₀ v)).2 h)
    revert this
    cases σ v <;> cases τ v <;> simp

end Connectivity

/-- **Maximum a posteriori decoding is optimal** (`rt:map-optimal`, Section III): an estimator that
returns, for every graph, a balanced labelling of largest likelihood maximises the probability of
recovering the partition. The labelling being uniform among the balanced ones, the likelihood
`graphProb p q σ G` is proportional to the posterior probability of `σ` given `G`: maximum a
posteriori decoding is maximum likelihood decoding. -/
theorem sbmProb_samePartition_le_map (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ml : SimpleGraph (Fin n) → Fin n → Bool)
    (hml : ∀ G, ml G ∈ balancedLabellings n ∧
      ∀ τ ∈ balancedLabellings n, graphProb p q τ G ≤ graphProb p q (ml G) G)
    (est : SimpleGraph (Fin n) → Fin n → Bool) :
    sbmProb n p q (fun σ G => SamePartition σ (est G)) ≤
      sbmProb n p q (fun σ G => SamePartition σ (ml G)) := by
  classical
  unfold sbmProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_comm (s := balancedLabellings n), sum_comm (s := balancedLabellings n)]
  refine sum_le_sum fun G _ => ?_
  convert dis_map_optimal_graph hp hq G (hml G).1 (hml G).2 (est G)

/-- **No algorithm succeeds when maximum likelihood fails** (`rt:map-optimal`, Section III): every
estimator of the partition fails with probability at least half the probability that maximum
likelihood fails. The factor `1/2` comes from the ties, which `MLFails` counts as failures: an
estimator that breaks a tie between two partitions is right for one of them. -/
theorem sbmProb_not_samePartition_ge (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (est : SimpleGraph (Fin n) → Fin n → Bool) :
    sbmProb n p q (MLFails p q) / 2 ≤ sbmProb n p q (fun σ G => ¬ SamePartition σ (est G)) := by
  classical
  unfold sbmProb
  set B := balancedLabellings n
  have key : (∑ σ ∈ B, ∑ G : SimpleGraph (Fin n),
        if MLFails p q σ G then graphProb p q σ G else 0) / 2 ≤
      ∑ σ ∈ B, ∑ G : SimpleGraph (Fin n),
        if ¬ SamePartition σ (est G) then graphProb p q σ G else 0 := by
    rw [sum_comm (s := B), sum_comm (s := B), sum_div]
    exact sum_le_sum fun G _ => dis_map_graph hp hq G (est G)
  calc (∑ σ ∈ B, ∑ G : SimpleGraph (Fin n),
          if MLFails p q σ G then graphProb p q σ G else 0) / #B / 2
      = (∑ σ ∈ B, ∑ G : SimpleGraph (Fin n),
          if MLFails p q σ G then graphProb p q σ G else 0) / 2 / #B := by ring
    _ ≤ _ := by convert div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

/-- For `β = 0` and `α > 2`, each community is connected with high probability
(`rt:beta0-connected`, Section III, from Erdős and Rényi). -/
theorem beta_zero_connected {α : ℝ} (hα : 2 < α) :
    Tendsto (fun m => stdProb α 0 m fun G =>
        (G.induce (commA m : Set (Fin (2 * m)))).Connected ∧
          (G.induce (commB m : Set (Fin (2 * m)))).Connected) atTop (𝓝 1) := by
  have hα0 : 0 ≤ α := by linarith
  have hp := fun m : ℕ => edgeProb_mem_Icc hα0 (2 * m)
  have hq := fun m : ℕ => edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  -- each community is `G(m, α log(2m)/(2m))`, connected with high probability
  have hER : Tendsto (fun m : ℕ => External.ErdosRenyi1959.erProb m (edgeProb α (2 * m))
      fun H => H.Connected) atTop (𝓝 1) := by
    refine External.ErdosRenyi1959.tendsto_erProb_connected (c := α / 2) (by linarith)
      (fun N => (hp N).2) ?_
    filter_upwards [edgeProb_two_mul_eventually_eq α, eventually_ge_atTop 1] with N hN hN1
    rw [hN]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlog : log N ≤ log (2 * N) := log_le_log hN0 (by linarith)
    rw [show α * log (2 * N) / (2 * N) = α / 2 * log (2 * N) / N by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by linarith)) hN0.le
  have hA := fun m => dis_condProb_induceA_connected m (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
  have hB := fun m => dis_condProb_induceB_connected m (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
  have hlow : Tendsto (fun m : ℕ => External.ErdosRenyi1959.erProb m (edgeProb α (2 * m))
      (fun H => H.Connected) + External.ErdosRenyi1959.erProb m (edgeProb α (2 * m))
      (fun H => H.Connected) - 1) atTop (𝓝 1) := by
    simpa using (hER.add hER).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_)
    (fun m => condProb_le_one (hp m) (hq m) _ _)
  have := condProb_and_ge (hp m) (hq m) (stdLabelling m)
    (fun G => (G.induce (commA m : Set (Fin (2 * m)))).Connected)
    (fun G => (G.induce (commB m : Set (Fin (2 * m)))).Connected)
  rw [hA m, hB m] at this
  exact this

/-- For `β = 0` and `0 ≤ α < 2`, maximum likelihood fails with high probability
(`rt:zero-prohibits`, Section III). -/
theorem beta_zero_failure {α : ℝ} (hα : 0 ≤ α) (hα2 : α < 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb 0 (2 * m)))) atTop (𝓝 1) :=
  dis_tendsto_mlFails (p := fun m => edgeProb α (2 * m)) (q := fun m => edgeProb 0 (2 * m))
    (fun _ => edgeProb_mem_Icc hα _) (fun _ => edgeProb_mem_Icc le_rfl _)
    (tendsto_edgeProb_two_mul α) (dis_tendsto_mu_log hα (by linarith))

/-- For `α = 0` and `0 ≤ β < 2`, maximum likelihood fails with high probability
(`rt:zero-prohibits`, Section III). -/
theorem alpha_zero_failure {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β < 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb 0 (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb 0 (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 1) :=
  dis_tendsto_mlFails (p := fun m => edgeProb 0 (2 * m)) (q := fun m => edgeProb β (2 * m))
    (fun _ => edgeProb_mem_Icc le_rfl _) (fun _ => edgeProb_mem_Icc hβ _)
    (tendsto_edgeProb_two_mul 0) (dis_tendsto_mu_log le_rfl (by linarith))

/-- For `α = 0` and `β > 2`, the bipartite graph is connected and maximum likelihood recovers the
communities with high probability (`rt:alpha0-bipartite`, Section III, with `β > 2` for the
printed `β > 0`). -/
theorem alpha_zero_recovery {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb 0 (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb 0 (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 0) := by
  have hβ0 : 0 ≤ β := by linarith
  simp_rw [dis_sbmProb_mlFails]
  have hp := fun m : ℕ => edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  have hq := fun m : ℕ => edgeProb_mem_Icc hβ0 (2 * m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (dis_tendsto_connected (α := 0) le_rfl (by linarith) (by linarith))
    (Eventually.of_forall fun m => condProb_nonneg (hp m) (hq m) _ _) ?_
  filter_upwards [edgeProb_two_mul_eventually_eq β, eventually_ge_atTop 1] with m hqm hm
  have hp0 : edgeProb 0 (2 * m) = 0 := by simp [edgeProb]
  have hq0 : 0 < edgeProb β (2 * m) := by
    rw [hqm]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 0 < log (2 * m : ℝ) := log_pos (by linarith)
    positivity
  -- with `p = 0`, a graph of positive probability has its edges across the communities, for
  -- the true labelling and for every labelling at least as likely; a connected graph then
  -- determines the partition
  refine dis_condProb_mono_ae (hp m) (hq m) _ fun G hG ⟨τ, _, hne, hle⟩ hconn => hne ?_
  have hG' : graphProb (edgeProb 0 (2 * m)) (edgeProb β (2 * m)) τ G ≠ 0 := by
    have := graphProb_nonneg (hp m) (hq m) (stdLabelling m) G
    intro h0
    exact hG (le_antisymm (hle.trans_eq h0) this)
  have hcross : ∀ ρ : Fin (2 * m) → Bool,
      graphProb (edgeProb 0 (2 * m)) (edgeProb β (2 * m)) ρ G ≠ 0 →
        ∀ u v, G.Adj u v → ρ u ≠ ρ v := by
    intro ρ hρ u v huv hρuv
    have := dis_pairWeight_ne_zero_of_adj hρ huv
    simp [pairWeight, hρuv, hp0] at this
  exact dis_samePartition_of_connected hconn (hcross _ hG) (hcross _ hG')

/-- "For `α, β > 0`, recovery is still possible at the threshold" (`rt:threshold-possible`,
Section III, stated without proof): for `α > β > 0` with `f(α, β) = 1`, maximum likelihood
recovers the communities with high probability. -/
theorem recovery_at_threshold {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (h : thresholdF α β = 1) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 0) :=
  thr_recovery hβ hβα h

/-- "For `β = 0`, one needs `α > 2` in order to recover the clusters" (`rt:beta0-needs-2`,
Section III): at `α = 2` and `β = 0`, maximum likelihood fails with probability bounded away from
zero for `n` large. -/
theorem beta_zero_at_two :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      c ≤ sbmProb (2 * m) (edgeProb 2 (2 * m)) (edgeProb 0 (2 * m))
        (MLFails (edgeProb 2 (2 * m)) (edgeProb 0 (2 * m))) := by
  classical
  refine ⟨1 / 18 * (1 / 18), by norm_num, ?_⟩
  filter_upwards [isolated_mean_at_two, eventually_ge_atTop 2] with m ⟨hp2, hμ⟩ hm
  rw [dis_sbmProb_mlFails]
  set p := edgeProb 2 (2 * m) with hpdef
  have hq0 : edgeProb 0 (2 * m) = 0 := by simp [edgeProb]
  rw [hq0]
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc (by norm_num) _
  have hq : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set σ := stdLabelling m
  -- an isolated vertex inside each community (the events depend on disjoint sets of pairs)
  set EA : SimpleGraph (Fin (2 * m)) → Prop :=
    fun G => ∃ i ∈ commA m, ∀ u ∈ commA m ∪ ∅, ¬ G.Adj i u with hEA
  set EB : SimpleGraph (Fin (2 * m)) → Prop :=
    fun G => ∃ i ∈ commB m, ∀ u ∈ commB m ∪ ∅, ¬ G.Adj i u with hEB
  -- each has probability at least `1/18`
  have hbound : ∀ P : ℝ, 0 ≤ P → P ≤ 1 →
      (m : ℝ) * ((1 - p) ^ (m - 1) * (1 - 0) ^ 0) * (1 - p) ≤
        ((1 - p) + (m : ℝ) * ((1 - p) ^ (m - 1) * (1 - 0) ^ 0)) * P → 1 / 18 ≤ P := by
    intro P hP0 hP1 h
    simp only [sub_zero, one_pow, mul_one] at h
    set μ := (m : ℝ) * (1 - p) ^ (m - 1)
    have e1 : μ / 2 ≤ μ * (1 - p) := by nlinarith
    have e2 : (1 - p + μ) * P ≤ (1 + μ) * P := by nlinarith [hp.1]
    have h3 : μ / 2 ≤ (1 + μ) * P := by linarith
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (show 0 < 1 + μ by linarith) (show 0 < 1 / 18 - P by linarith)]
  have hA : 1 / 18 ≤ condProb p 0 σ EA := by
    have h := condProb_exists_isolated_ge hp hq (by linarith) σ (C := commA m) (D := ∅) (b := true)
      (fun u hu => mem_commA.1 hu) (fun u hu => absurd hu (notMem_empty u))
    rw [card_commA, card_empty] at h
    exact hbound _ (condProb_nonneg hp hq σ _) (condProb_le_one hp hq σ _) h
  have hB : 1 / 18 ≤ condProb p 0 σ EB := by
    have h := condProb_exists_isolated_ge hp hq (by linarith) σ (C := commB m) (D := ∅) (b := false)
      (fun u hu => mem_commB.1 hu) (fun u hu => absurd hu (notMem_empty u))
    rw [card_commB, card_empty] at h
    exact hbound _ (condProb_nonneg hp hq σ _) (condProb_le_one hp hq σ _) h
  have hdisj : Disjoint (pairsBetween (commA m) (commA m ∪ ∅))
      (pairsBetween (commB m) (commB m ∪ ∅)) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_pairsBetween, union_empty] at hx hx'
    have hAB := disjoint_left.1 (disjoint_commA_commB m)
    rcases hx.2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases hx'.2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      exact hAB h1 h2
  have hind : condProb p 0 σ (fun G => EA G ∧ EB G) = condProb p 0 σ EA * condProb p 0 σ EB :=
    condProb_and_of_disjoint p 0 σ (pairsBetween_subset _ _)
      (pairsBetween_subset _ _) hdisj EA EB
      (fun G G' h => by
        simp only [hEA]
        exact exists_congr fun i => and_congr_right fun hi => forall₂_congr fun u hu =>
          not_congr (adj_iff_of_agree h hi hu))
      (fun G G' h => by
        simp only [hEB]
        exact exists_congr fun i => and_congr_right fun hi => forall₂_congr fun u hu =>
          not_congr (adj_iff_of_agree h hi hu))
  -- with `q = 0` there is no edge across, so these vertices are isolated, and maximum
  -- likelihood fails
  have hmono : condProb p 0 σ (fun G => EA G ∧ EB G) ≤ condProb p 0 σ (MLFails p 0 σ) := by
    refine dis_condProb_mono_ae hp hq σ fun G hG ⟨⟨i, hi, hiG⟩, ⟨j, hj, hjG⟩⟩ => ?_
    have hiso : ∀ (k : Fin (2 * m)) (C : Finset (Fin (2 * m))),
        (∀ v, σ v = σ k → v ∈ C) → (∀ u ∈ C ∪ ∅, ¬ G.Adj k u) → ∀ u, ¬ G.Adj k u := by
      intro k C hC h u hu
      have hw := dis_pairWeight_ne_zero_of_adj hG hu
      simp only [pairWeight] at hw
      split_ifs at hw with hσ
      · exact h u (mem_union_left _ (hC u hσ.symm)) hu
      · exact hw rfl
    refine dis_mlFails_of_isolated hm p 0 G hi hj (hiso i _ (fun v hv => ?_) hiG)
      (hiso j _ (fun v hv => ?_) hjG)
    · have h1 : σ i = true := mem_commA.1 hi
      rw [h1] at hv; exact mem_commA.2 hv
    · have h1 : σ j = false := mem_commB.1 hj
      rw [h1] at hv; exact mem_commB.2 hv
  rw [hind] at hmono
  have := mul_le_mul hA hB (by norm_num) (le_trans (by norm_num) hA)
  linarith

/-! ### The connectivity threshold of the model -/

section ConnectivityThreshold

/-- The probability that the graph has an isolated vertex is its probability given the standard
labelling. -/
theorem dis_sbmProb_isolated (m : ℕ) (p q : ℝ) :
    sbmProb (2 * m) p q (fun _ G => ∃ v, ∀ u, ¬ G.Adj v u) =
      condProb p q (stdLabelling m) (fun G => ∃ v, ∀ u, ¬ G.Adj v u) := by
  refine sbmProb_eq_condProb_std m p q _ fun ς σ G => ?_
  have hadj : ∀ a b, (G.map ς.toEmbedding).Adj (ς a) (ς b) ↔ G.Adj a b :=
    fun a b => SimpleGraph.map_adj_apply
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨ς.symm v, fun u hu => hv (ς u) ?_⟩
    have := (hadj (ς.symm v) u).2 hu
    rwa [Equiv.apply_symm_apply] at this
  · rintro ⟨v, hv⟩
    refine ⟨ς v, fun u hu => hv (ς.symm u) ?_⟩
    rw [← hadj, Equiv.apply_symm_apply]
    exact hu

/-- The probability that the graph is connected is its probability given the standard
labelling. -/
theorem dis_sbmProb_connected (m : ℕ) (p q : ℝ) :
    sbmProb (2 * m) p q (fun _ G => G.Connected) =
      condProb p q (stdLabelling m) (fun G => G.Connected) :=
  sbmProb_eq_condProb_std m p q _ fun ς _ G => (SimpleGraph.Iso.map ς G).connected_iff.symm

/-- The connectivity threshold of the model for `β > 0`: below it an isolated vertex (second
moment), above it connectivity (union bound over the cuts). -/
theorem dis_connectivity_threshold_of_pos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    ((α + β) / 2 < 1 → Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m))
        (edgeProb β (2 * m)) fun _ G => ∃ v, ∀ u, ¬ G.Adj v u) atTop (𝓝 1)) ∧
      (1 < (α + β) / 2 → Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m))
        (edgeProb β (2 * m)) fun _ G => G.Connected) atTop (𝓝 1)) := by
  have hp := fun m : ℕ => edgeProb_mem_Icc hα (2 * m)
  have hq := fun m : ℕ => edgeProb_mem_Icc hβ.le (2 * m)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp_rw [dis_sbmProb_isolated]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (dis_tendsto_isolated_both (p := fun m => edgeProb α (2 * m))
        (q := fun m => edgeProb β (2 * m)) hp hq (tendsto_edgeProb_two_mul α)
        (dis_tendsto_mu_log hα (by linarith)))
      tendsto_const_nhds
      (fun m => condProb_mono (hp m) (hq m) _ fun G ⟨⟨i, _, hi⟩, _⟩ => ⟨i, hi⟩)
      (fun m => condProb_le_one (hp m) (hq m) _ _)
  · simp_rw [dis_sbmProb_connected]
    have h1 := dis_tendsto_connected hα hβ (by linarith)
    have h2 : ∀ m : ℕ, condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
        (fun G => G.Connected) = 1 - condProb (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (stdLabelling m) (fun G => ¬ G.Connected) := fun m => by
      have := condProb_add_condProb_not (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
        (fun G => G.Connected)
      linarith
    simp_rw [h2]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-- With `β = 0` (so `q = 0`) no edge joins the two communities, so for `m ≥ 1` the graph is
connected with probability `0`, whatever `α`. -/
theorem dis_sbmProb_connected_beta_zero {α : ℝ} (hα : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (fun _ G => G.Connected) = 0 := by
  classical
  rw [dis_sbmProb_connected]
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  have hq0 : edgeProb 0 (2 * m) = 0 := by simp [edgeProb]
  refine le_antisymm ?_ (condProb_nonneg hp hq _ _)
  have hF : condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (fun _ => False) = 0 := by
    unfold condProb
    exact sum_eq_zero fun G _ => ite_eq_right not_false
  refine le_trans (dis_condProb_mono_ae hp hq _ fun G hG hconn => ?_) hF.le
  -- every edge stays inside a community, so the label is constant along walks
  have hsame : ∀ u v, G.Adj u v → stdLabelling m u = stdLabelling m v := by
    intro u v huv
    by_contra hne
    have := dis_pairWeight_ne_zero_of_adj hG huv
    rw [pairWeight, ite_eq_right hne, hq0] at this
    exact this rfl
  have hreach : ∀ u v, G.Reachable u v → stdLabelling m u = stdLabelling m v := by
    intro u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hsame _ _ h).trans ih
  have := hreach ⟨0, by omega⟩ ⟨m, by omega⟩ (hconn.preconnected _ _)
  have h0 : stdLabelling m ⟨0, by omega⟩ = true := by
    simp only [stdLabelling, decide_eq_true_eq]; omega
  have h1 : stdLabelling m ⟨m, by omega⟩ = false := by
    simp only [stdLabelling, decide_eq_false_iff_not]; omega
  rw [h0, h1] at this
  exact Bool.noConfusion this

/-- The second half of `connectivity_threshold` fails at `β = 0`: at `α = 3`, `β = 0`, where
`(α + β)/2 > 1`, the graph is connected with probability `0` for every `m ≥ 1`. The paper's sentence
is about `α, β > 0`. -/
theorem dis_not_connected_alpha_three_beta_zero :
    ¬ Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb 3 (2 * m)) (edgeProb 0 (2 * m))
      fun _ G => G.Connected) atTop (𝓝 1) := by
  intro h
  have h0 : Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb 3 (2 * m)) (edgeProb 0 (2 * m))
      fun _ G => G.Connected) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (dis_sbmProb_connected_beta_zero (by norm_num) hm).symm
  exact one_ne_zero (tendsto_nhds_unique h h0)

end ConnectivityThreshold

/-- The connectivity threshold of the model (`rt:connectivity-threshold`, Section III, for
`α, β > 0`: "`(α + β)/2 > 1` is the requirement for the connectivity threshold (which is
necessary)"): below it the graph has an isolated vertex with high probability, above it the graph is
connected with high probability. For `β = 0` no edge joins the communities and the graph is never
connected (`dis_not_connected_alpha_three_beta_zero`). -/
theorem connectivity_threshold {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ((α + β) / 2 < 1 → Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m))
        (edgeProb β (2 * m)) fun _ G => ∃ v, ∀ u, ¬ G.Adj v u) atTop (𝓝 1)) ∧
      (1 < (α + β) / 2 → Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m))
        (edgeProb β (2 * m)) fun _ G => G.Connected) atTop (𝓝 1)) :=
  dis_connectivity_threshold_of_pos hα.le hβ

/-- "When `p = q`, it is clearly impossible to recover the communities" (`rt:p-eq-q`, Section I):
every estimator recovers the partition with probability at most `2 / C(n, n/2)`. -/
theorem p_eq_q_impossible (m : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (est : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool) :
    sbmProb (2 * m) p p (fun σ G => SamePartition σ (est G)) ≤
      2 / #(balancedLabellings (2 * m)) := by
  classical
  unfold sbmProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set B := balancedLabellings (2 * m)
  -- with `p = q` the probability of a graph does not depend on the labelling
  have hconst : ∀ σ G, graphProb p p σ G = graphProb p p (stdLabelling m) G := by
    intro σ G
    unfold graphProb
    simp only [ite_self]
  rw [sum_comm]
  calc ∑ G : SimpleGraph (Fin (2 * m)), ∑ σ ∈ B,
        (if SamePartition σ (est G) then graphProb p p σ G else 0)
      = ∑ G : SimpleGraph (Fin (2 * m)),
          #(B.filter fun σ => SamePartition σ (est G)) *
            graphProb p p (stdLabelling m) G := by
        refine sum_congr rfl fun G _ => ?_
        rw [← sum_filter, sum_congr rfl fun σ _ => hconst σ G, sum_const, nsmul_eq_mul]
    _ ≤ ∑ G : SimpleGraph (Fin (2 * m)), 2 * graphProb p p (stdLabelling m) G := by
        refine sum_le_sum fun G _ => mul_le_mul_of_nonneg_right ?_
          (graphProb_nonneg hp hp _ G)
        have hsub : B.filter (fun σ => SamePartition σ (est G)) ⊆
            {est G, fun v => !est G v} := by
          intro σ hσ
          rw [mem_filter] at hσ
          simp only [SamePartition] at hσ
          simp only [mem_insert, mem_singleton]
          rcases hσ.2 with h | h
          · exact Or.inl h.symm
          · right; rw [h]; funext v; simp
        exact_mod_cast (card_le_card hsub).trans card_le_two
    _ = 2 := by rw [← mul_sum, sum_graphProb, mul_one]

/-- "In this regime, exact recovery is not possible, since the graph is, with high probability, not
connected" (`rt:sparse-impossible`, Section I): for `p = a/n` and `q = b/n`, maximum likelihood
fails with high probability, so that every estimator fails with probability at least `1/2 - o(1)`
(`sbmProb_not_samePartition_ge`). -/
theorem sparse_impossible {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (min 1 (a / (2 * m))) (min 1 (b / (2 * m)))
        (MLFails (min 1 (a / (2 * m))) (min 1 (b / (2 * m))))) atTop (𝓝 1) := by
  have hI : ∀ c : ℝ, 0 ≤ c → ∀ m : ℕ, min 1 (c / (2 * m)) ∈ Set.Icc (0 : ℝ) 1 :=
    fun c hc m => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  exact dis_tendsto_mlFails (p := fun m : ℕ => min 1 (a / (2 * m)))
    (q := fun m : ℕ => min 1 (b / (2 * m))) (hI a ha) (hI b hb) (tendsto_min_one_div_two_mul a)
    (dis_tendsto_mu_sparse ha)

end Abbe2016
