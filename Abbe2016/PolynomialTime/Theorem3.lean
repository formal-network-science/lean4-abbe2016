module

public import Abbe2016.PolynomialTime.Sdp
public import Abbe2016.FullRecovery.PartialRecovery
public import Abbe2016.SDP.Theorem3

/-! # Theorem 3: full recovery in polynomial time

The last sentence of Theorem 3: "Hence, if `(α - β)² > 8(α + β) + (8/3)(α - β)`, full recovery of the
communities is possible in polynomial time". The estimator `sdpEstimator` solves the semidefinite
program (17) by an interior point method and reads the communities off the solution. It is computed
in polynomial time (`sdpEstimator_polyTime`) and recovers the communities whenever the condition of
Lemma 6 holds (`samePartition_sdpEstimator`), which has a probability that tends to `1`
(`condition21_tendsto`). The estimator does not depend on `α` and `β`.

By the sharp certificate the same estimator succeeds down to the threshold `f(α, β) = 1` of
Theorem 2 (`sdpEstimator_recovery_of_threshold`), a result of Hajek, Wu and Xu and of Bandeira
that the paper's Section VIII expects from its simulations. -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Filter Topology

variable {n : ℕ}

/-- Relabelling the vertices permutes the rows and columns of the certificate matrix. -/
theorem certMatrix_perm (e : Equiv.Perm (Fin n)) (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    certMatrix (σ ∘ e.symm) (G.map e.toEmbedding) =
      (certMatrix σ G).submatrix e.symm e.symm := by
  classical
  have hadj : ∀ i j, (G.map e.toEmbedding).Adj i j ↔ G.Adj (e.symm i) (e.symm j) := by
    intro i j
    conv_lhs => rw [← e.apply_symm_apply i, ← e.apply_symm_apply j]
    exact SimpleGraph.map_adj_apply
  have hp : ∀ i, #{j | (G.map e.toEmbedding).Adj i j ∧ σ (e.symm i) = σ (e.symm j)} =
      #{j | G.Adj (e.symm i) j ∧ σ (e.symm i) = σ j} := fun i =>
    card_equiv e.symm fun j => by
      simp only [mem_filter, mem_univ, true_and, hadj]
  have hm : ∀ i, #{j | (G.map e.toEmbedding).Adj i j ∧ σ (e.symm i) ≠ σ (e.symm j)} =
      #{j | G.Adj (e.symm i) j ∧ σ (e.symm i) ≠ σ j} := fun i =>
    card_equiv e.symm fun j => by
      simp only [mem_filter, mem_univ, true_and, hadj]
  have hB : sdpMatrix (G.map e.toEmbedding) = (sdpMatrix G).submatrix e.symm e.symm := by
    ext i j
    simp only [sdpMatrix, submatrix_apply, hadj, e.symm.injective.eq_iff]
  have hD : dualCertificate (σ ∘ e.symm) (G.map e.toEmbedding) =
      (dualCertificate σ G).submatrix e.symm e.symm := by
    rw [sdp_dualCertificate_eq, sdp_dualCertificate_eq, submatrix_diagonal_equiv]
    congr 1
    funext i
    simp only [degPlus, degMinus, Matrix.diagonal_apply_eq, Function.comp_apply, hp, hm]
  rw [certMatrix_eq, certMatrix_eq, hB, hD, submatrix_sub]
  rfl

/-- Condition (21) does not depend on the edge probabilities, nor on the names of the vertices. -/
theorem condition21_perm (p q : ℝ) (e : Equiv.Perm (Fin n)) (σ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    Condition21 (σ ∘ e.symm) p q (G.map e.toEmbedding) ↔ Condition21 σ p q G := by
  classical
  unfold Condition21
  rw [show ∀ (τ : Fin n → Bool) (H : SimpleGraph (Fin n)),
      cMatrix τ p q - gammaMatrix τ p q H = certMatrix τ H from
    fun τ H => by rw [gammaMatrix, sub_sub_cancel]]
  rw [show cMatrix σ p q - gammaMatrix σ p q G = certMatrix σ G by
    rw [gammaMatrix, sub_sub_cancel], certMatrix_perm, posSemidef_submatrix_equiv]
  refine and_congr_right fun _ => ?_
  have hsign : ∀ x : Fin n → ℝ, signVector (σ ∘ e.symm) ⬝ᵥ x = signVector σ ⬝ᵥ (x ∘ e) := by
    intro x
    simp only [dotProduct]
    exact (Fintype.sum_equiv e _ _ fun i => by simp [signVector]).symm
  have hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ ((certMatrix σ G).submatrix e.symm e.symm *ᵥ x) =
      (x ∘ e) ⬝ᵥ (certMatrix σ G *ᵥ (x ∘ e)) := by
    intro x
    rw [submatrix_mulVec_equiv]
    simp only [dotProduct]
    exact (Fintype.sum_equiv e _ _ fun i => by simp).symm
  constructor
  · intro h x hx hgx
    have h1 := h (x ∘ e.symm) (fun h0 => hx (by
      funext i; have := congrFun h0 (e i); simpa using this))
      (by rw [hsign]; simpa [Function.comp_assoc] using hgx)
    rw [hquad] at h1
    simpa [Function.comp_assoc] using h1
  · intro h x hx hgx
    rw [hquad]
    exact h (x ∘ e) (fun h0 => hx (by
      funext i; have := congrFun h0 (e.symm i); simpa using this)) (by rwa [hsign] at hgx)

/-- If condition (21) holds with high probability given the standard labelling, the estimator
recovers the communities with high probability. -/
theorem sdpEstimator_recovery_of_condition21 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : Tendsto (fun m => stdProb α β m
        (Condition21 (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m)))) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (fun σ G => SamePartition σ (sdpEstimator (2 * m) G))) atTop (𝓝 1) := by
  classical
  have hp := fun m : ℕ => edgeProb_mem_Icc (hβ.trans hβα.le) (2 * m)
  have hq := fun m : ℕ => edgeProb_mem_Icc hβ (2 * m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun m => pr_sbmProb_le_one (hp m) (hq m) _)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h1 := sbmProb_eq_condProb_std m (edgeProb α (2 * m)) (edgeProb β (2 * m))
    (fun σ G => Condition21 σ (edgeProb α (2 * m)) (edgeProb β (2 * m)) G)
    fun e σ G => condition21_perm _ _ e σ G
  refine h1.symm.trans_le ?_
  unfold sbmProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun σ hσ => sum_le_sum fun G _ => ?_
  by_cases h21 : Condition21 σ (edgeProb α (2 * m)) (edgeProb β (2 * m)) G
  · obtain ⟨hpsd, hlam⟩ := (condition21_iff σ hσ (by omega) _ _ G).1 h21
    rw [ite_eq_left h21, ite_eq_left (samePartition_sdpEstimator (by omega) σ hσ G hpsd hlam)]
  · rw [ite_eq_right h21]
    split_ifs
    · exact graphProb_nonneg (hp m) (hq m) σ G
    · exact le_rfl

/-- **Theorem 3** (`theorem:main_SDP_provenintheappendix`), the recovery in polynomial time: there is
one estimator, computed in polynomial time from the adjacency matrix of the graph, that recovers the
communities with high probability whenever `(α - β)² > 8(α + β) + (8/3)(α - β)`. -/
theorem theorem3_polyTime :
    ∃ est : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool, PolyTimeEstimator est ∧
      ∀ α β : ℝ, 0 ≤ β → β < α → 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 →
        Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (fun σ G => SamePartition σ (est (2 * m) G))) atTop (𝓝 1) :=
  ⟨sdpEstimator, sdpEstimator_polyTime, fun _ _ hβ hβα h =>
    sdpEstimator_recovery_of_condition21 hβ hβα (condition21_tendsto hβ hβα h)⟩

/-- The same estimator recovers the communities with high probability down to the threshold of
Theorem 2: for `α > β ≥ 0` with `f(α, β) > 1`. The certificate is the one of Hajek, Wu and Xu
(2016) and Bandeira (2018) (`sharp_certificate`); the paper does not claim it. -/
theorem sdpEstimator_recovery_of_threshold {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : 1 < thresholdF α β) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
      (fun σ G => SamePartition σ (sdpEstimator (2 * m) G))) atTop (𝓝 1) :=
  sdpEstimator_recovery_of_condition21 hβ hβα (sharp_certificate hβ hβα h)

end Abbe2016
