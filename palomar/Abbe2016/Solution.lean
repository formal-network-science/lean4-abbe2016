module

public import Abbe2016.MainResults
public import Abbe2016.PolynomialTime.MaximumLikelihood
public import Abbe2016.PolynomialTime.Theorem3
public import Abbe2016.PolynomialTime.TwoStage

/-! # Abbe, Bandeira, Hall 2016: the proofs of the statements of record

Restates each theorem of `Abbe2016.Challenge` word for word, in the namespace
`Abbe2016Challenge`, and proves it from the library (`Abbe2016.MainResults`, and
`Abbe2016.PolynomialTime` for the running times). It is the entry point of the library. -/

@[expose] public section

namespace Abbe2016Challenge

open Abbe2016 Finset Filter Topology Matrix

/-- **Theorem 1** (`theorem:mainlowerbound`). Let `α > β ≥ 0`. If `(α + β)/2 - √(αβ) < 1`, then
for sufficiently large `n`, maximum likelihood fails in recovering the communities with
probability bounded away from zero. -/
theorem theorem1 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : (α + β) / 2 - √(α * β) < 1) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      c ≤ sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))) :=
  Abbe2016.theorem1 α β hβ hβα h

/-- **No estimator succeeds below the threshold** (`rt:map-optimal`, Section III: maximum a
posteriori decoding maximizes the probability of reconstructing the communities, and coincides
with maximum likelihood; hence if maximum likelihood fails, no algorithm succeeds). Under the
conditions of Theorem 1, every estimator of the partition fails with probability bounded away from
zero for sufficiently large `n`. -/
theorem theorem1_estimator (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : (α + β) / 2 - √(α * β) < 1) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      ∀ est : SimpleGraph (Fin (2 * m)) → Fin (2 * m) → Bool,
        c ≤ sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (fun σ G => ¬ SamePartition σ (est G)) :=
  Abbe2016.theorem1_estimator α β hβ hβα h

/-- **Theorem 2** (`theorem:main_upperbound_2`). Let `α > β ≥ 0`. If `(α + β)/2 - √(αβ) > 1`,
then the maximum likelihood estimator exactly recovers the communities (up to a global flip), with
high probability. -/
theorem theorem2 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β)) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 0) :=
  Abbe2016.theorem2 α β hβ hβα h

/-- **Theorem 3** (`theorem:main_SDP_provenintheappendix`). Let `α > β ≥ 0`. If
`(α - β)² > 8(α + β) + (8/3)(α - β)`, then with high probability the semidefinite program (17)
has a unique solution, the outer product `g gᵀ` of the vector `g ∈ {±1}ⁿ` that is `1` on one
community and `-1` on the other. -/
theorem theorem3 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (fun σ G => SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ))))
      atTop (𝓝 1) :=
  Abbe2016.theorem3 α β hβ hβα h

/-- **Theorem 3, in polynomial time** (its last sentence: "Hence, if
`(α - β)² > 8(α + β) + (8/3)(α - β)`, full recovery of the communities is possible in polynomial
time"). One estimator, computed in polynomial time from the adjacency matrix of the graph, recovers
the communities with high probability for all `α > β ≥ 0` that satisfy the condition. -/
theorem theorem3_polyTime :
    ∃ est : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool, PolyTimeEstimator est ∧
      ∀ α β : ℝ, 0 ≤ β → β < α → 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 →
        Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (fun σ G => SamePartition σ (est (2 * m) G))) atTop (𝓝 1) :=
  Abbe2016.theorem3_polyTime

/-- **Theorem 4** (`thm:full-recovery`, no label in the paper). Let `α > β ≥ 0`. If
`(α + β)/2 - √(αβ) > 1`, then for a partial recovery procedure with the guarantee of
Section VII-B there exists `C`, depending only on `α`, `β` and the procedure, such that, with high
probability, the algorithm of Section VII-B recovers the communities from the observed graph. -/
theorem theorem4 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β))
    (PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool)
    (hPR : PartialRecoveryGuarantee α β PR) :
    ∃ C > 0, Tendsto (fun m : ℕ =>
        sbmERProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (min 1 (C / Real.log (2 * m)))
          (fun σ G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁)))
      atTop (𝓝 1) :=
  Abbe2016.theorem4 α β hβ hβα h PR hPR

/-- **Partial recovery** (`rt:partial-recovery`, Section VII-B: the guarantee that the paper takes
from Massoulié's algorithm): for `α > β ≥ 0` there is a partial recovery procedure with the
guarantee of `PartialRecoveryGuarantee`, computed in polynomial time for every value of its
parameter `C`. With it, `theorem4` and `theorem4_polyTime` apply to all `α > β ≥ 0` with
`(α + β)/2 - √(αβ) > 1`. -/
theorem partialRecovery_exists (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool,
      (∀ C, PolyTimeEstimator (PR C)) ∧ PartialRecoveryGuarantee α β PR :=
  Abbe2016.partialRecovery_polyTime α β hβ hβα

/-- **Theorem 4, in polynomial time** (Section VII-B gives "an efficient algorithm ..., using an
efficient partial recovery algorithm, followed by a procedure of local improvements"). Let
`α > β ≥ 0`. If `(α + β)/2 - √(αβ) > 1`, then for a partial recovery procedure computed in
polynomial time, with the guarantee of Section VII-B, there exists `C` such that the algorithm of
Section VII-B is computed in polynomial time from the observed graph and the graph `H₁` that it
draws, and recovers the communities with high probability. -/
theorem theorem4_polyTime (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : 1 < (α + β) / 2 - √(α * β))
    (PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool)
    (hpoly : ∀ C, PolyTimeEstimator (PR C)) (hPR : PartialRecoveryGuarantee α β PR) :
    ∃ C > 0, PolyTimeEstimatorWith (fun n G H₁ => twoStageAlgorithm (PR C n) G H₁) ∧
      Tendsto (fun m : ℕ =>
        sbmERProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m)) (min 1 (C / Real.log (2 * m)))
          (fun σ G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁)))
        atTop (𝓝 1) :=
  Abbe2016.theorem4_polyTime α β hβ hβα h PR hpoly hPR

/-- The model is a probability distribution: the sure event has probability `1`. (This holds for all
real `p` and `q`; for `0 ≤ p, q ≤ 1` the probabilities of the graphs are nonnegative.) -/
theorem sbmProb_true (m : ℕ) (p q : ℝ) : sbmProb (2 * m) p q (fun _ _ => True) = 1 :=
  Abbe2016.sbmProb_true m p q

/-- The clamping of `edgeProb` changes nothing for `n` large. -/
theorem edgeProb_eventually_eq (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, edgeProb c n = c * Real.log n / n :=
  Abbe2016.edgeProb_eventually_eq c

open Classical in
/-- Maximum likelihood is the minimum bisection (Section III): for `0 < q < p < 1`, it fails
exactly when another balanced partition cuts at most as many edges as the true one. -/
theorem mlFails_iff_cut {n : ℕ} (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n)) :
    MLFails p q σ G ↔ ∃ τ ∈ balancedLabellings n, ¬ SamePartition σ τ ∧
      #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ τ u ≠ τ v} ≤
        #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ σ u ≠ σ v} :=
  Abbe2016.mlFails_iff_cut p q hq hqp hp σ hσ G

/-- The "i.e." of Theorem 2: `(α + β)/2 - √(αβ) > 1` exactly when `α + β > 2` and
`(α - β)² > 4(α + β) - 4`. -/
theorem threshold_iff (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    1 < (α + β) / 2 - √(α * β) ↔ 2 < α + β ∧ 4 * (α + β) - 4 < (α - β) ^ 2 :=
  Abbe2016.one_lt_thresholdF_iff hα hβ

end Abbe2016Challenge
