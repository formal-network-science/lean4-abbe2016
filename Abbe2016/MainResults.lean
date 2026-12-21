module

public import Abbe2016.UpperBound.Theorem2
public import Abbe2016.SDP.Theorem3
public import Abbe2016.FullRecovery.PartialRecovery
public import Abbe2016.FullRecovery.Theorem4
public import Abbe2016.Discussion
public import Abbe2016.Thresholds

/-! # The main results, for the model with a uniform labelling

Theorems 1 to 4 for the model `𝒢(n, p, q)` of the paper, whose labelling is uniform among the
balanced ones (`sbmProb`), from their versions given the standard labelling of `Fin (2 m)`: the
events of the theorems do not depend on the names of the vertices, so that their probabilities are
the same given every balanced labelling (`sbmProb_eq_condProb_std`). Theorem 4 is proved here
directly for the uniform labelling, since the partial recovery procedure need not treat the vertices
alike. These are the statements of the Challenge, `palomar/Abbe2016/Challenge.lean`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Matrix Real

/-- Relabelling preserves balance. -/
theorem comp_symm_mem_balanced {n : ℕ} (ς : Equiv.Perm (Fin n)) {τ : Fin n → Bool} :
    τ ∘ ς.symm ∈ balancedLabellings n ↔ τ ∈ balancedLabellings n := by
  classical
  simp only [balancedLabellings, mem_filter, mem_univ, true_and, Function.comp_apply]
  have : #{v | τ (ς.symm v) = true} = #{v | τ v = true} := by
    refine Finset.card_bij' (fun v _ => ς.symm v) (fun v _ => ς v) ?_ ?_ ?_ ?_ <;> simp
  rw [this]

/-- Maximum likelihood fails on a relabelled graph exactly when it fails on the graph. -/
theorem mlFails_perm {n : ℕ} (p q : ℝ) (ς : Equiv.Perm (Fin n)) (σ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    MLFails p q (σ ∘ ς.symm) (G.map ς.toEmbedding) ↔ MLFails p q σ G := by
  constructor
  · rintro ⟨τ, hτ, hne, hle⟩
    refine ⟨τ ∘ ς, ?_, ?_, ?_⟩
    · rw [← comp_symm_mem_balanced ς]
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
    refine ⟨τ ∘ ς.symm, (comp_symm_mem_balanced ς).2 hτ, ?_, ?_⟩
    · rintro (h | h)
      · apply hne; left; funext v; have := congrFun h (ς v); simpa using this
      · apply hne; right; funext v; have := congrFun h (ς v); simpa using this
    · rw [graphProb_perm, graphProb_perm]; exact hle

/-- The probability that maximum likelihood fails is its probability given the standard
labelling. -/
theorem sbmProb_mlFails (α β : ℝ) (m : ℕ) :
    sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))) = stdProb α β m (EventF α β m) :=
  sbmProb_eq_condProb_std m _ _ _ fun ς σ G => mlFails_perm _ _ ς σ G

/-- **Theorem 1** (`theorem:mainlowerbound`): for `α > β ≥ 0` with `f(α, β) < 1`, maximum likelihood
fails with probability bounded away from zero. A tie counts as a failure (`MLFails`);
`theorem1_estimator` is the bound for every estimator, whatever it does with ties. -/
theorem theorem1 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : (α + β) / 2 - √(α * β) < 1) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      c ≤ sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))) := by
  refine ⟨1 / 3, by norm_num, ?_⟩
  filter_upwards [theorem1_std hβ hβα h] with m hm
  rw [sbmProb_mlFails]
  exact hm

/-- No estimator succeeds below the threshold (`rt:map-optimal` with Theorem 1). -/
theorem theorem1_estimator (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : (α + β) / 2 - √(α * β) < 1) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      ∀ est : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool,
        c ≤ sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (fun σ G => ¬ SamePartition σ (est G)) := by
  obtain ⟨c, hc, hev⟩ := theorem1 α β hβ hβα h
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hev] with m hm est
  have hmap := sbmProb_not_samePartition_ge (2 * m)
    (edgeProb_mem_Icc (c := α) (by linarith) (2 * m)) (edgeProb_mem_Icc hβ (2 * m)) est
  linarith

/-- **Theorem 2** (`theorem:main_upperbound_2`). -/
theorem theorem2 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β)) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 0) := by
  simp_rw [sbmProb_mlFails]
  exact theorem2_std hβ hβα h

/-- **Theorem 3** (`theorem:main_SDP_provenintheappendix`): under the condition
`(α - β)² > 8(α + β) + (8/3)(α - β)`, the unique solution of the SDP (17) is `g gᵀ` with high
probability, so that solving it recovers the communities. The statement is about the SDP's solution,
not about the time that computing it takes. -/
theorem theorem3 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (fun σ G => SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ))))
      atTop (𝓝 1) := by
  refine (theorem3_std hβ hβα h).congr fun m => ?_
  exact (sbmProb_eq_condProb_std m _ _
    (fun σ G => SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)))
    fun e σ G => sdp_sdpUnique_perm e σ G).symm

/-- **Theorem 4** (`thm:full-recovery`), for any partial recovery: for `α > β ≥ 0` with
`f(α, β) > 1` and a partial recovery procedure with the guarantee of Section VII-B, there is `C` such
that the algorithm of Section VII-B recovers the communities with high probability. The guarantee
asks for a balanced partition, which the paper does not say and the balance rule of the algorithm
needs. Here `C` may depend on the procedure; in `theorem4_spectralPartition` it depends only on
`α` and `β`, as in the paper. -/
theorem theorem4 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β))
    (PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool)
    (hPR : PartialRecoveryGuarantee α β PR) :
    ∃ C > 0, Tendsto (fun m : ℕ =>
        sbmERProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (min 1 (C / Real.log (2 * m)))
          (fun σ G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁)))
      atTop (𝓝 1) :=
  fr_theorem4 α β hβ hβα h PR hPR

/-- **Theorem 4** (`thm:full-recovery`): for `α > β ≥ 0` with `f(α, β) > 1` there is `C`, depending
only on `α` and `β`, such that the algorithm of Section VII-B, with the trimmed spectral partition
of the sparse graph `G₁` as its partial recovery (`partialRecovery_exists`), recovers the
communities with high probability. -/
theorem theorem4_spectralPartition (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : 1 < (α + β) / 2 - √(α * β)) :
    ∃ C > 0, Tendsto (fun m : ℕ =>
        sbmERProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (min 1 (C / Real.log (2 * m)))
          (fun σ G H₁ => SamePartition σ
            (twoStageAlgorithm (spectralPartition ⌊C * (α + β) / 2⌋₊ ⌈20 * C * α⌉₊ (2 * m)) G H₁)))
      atTop (𝓝 1) :=
  theorem4 α β hβ hβα h _ (spectralPartition_guarantee hβ hβα)

/-- The model is a probability distribution. -/
theorem sbmProb_true (m : ℕ) (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    sbmProb (2 * m) p q (fun _ _ => True) = 1 := by
  classical
  have hpos : (#(balancedLabellings (2 * m)) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨_, stdLabelling_mem m⟩).ne'
  rw [sbmProb_eq_sum_condProb]
  have h1 : ∀ σ ∈ balancedLabellings (2 * m), condProb p q σ (fun _ => True) = 1 := by
    intro σ _
    simp only [condProb, ite_true]
    exact sum_graphProb hp hq σ
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, div_self hpos]

open Classical in
/-- Maximum likelihood is the minimum bisection (`rt:ml-min-bisection`, Section III). -/
theorem mlFails_iff_cut {n : ℕ} (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n)) :
    MLFails p q σ G ↔ ∃ τ ∈ balancedLabellings n, ¬ SamePartition σ τ ∧
      #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ τ u ≠ τ v} ≤
        #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ σ u ≠ σ v} :=
  ub_mlFails_iff_cut p q hq hqp hp σ hσ G

end Abbe2016
