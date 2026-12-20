module

public import Abbe2016.Tail.Lemma9
public import Abbe2016.LowerBound.Events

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
differ, so that it returns the communities only from a balanced partition
(`localImprovement_eq_of_flipLabel_eq`): the guarantee asks for a balanced partition. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- The label of `v` after the flips of the local improvement, before the balance rule. -/
noncomputable def flipLabel {n : ℕ} (G₂ : SimpleGraph (Fin n)) (σ' : Fin n → Bool) (v : Fin n) :
    Bool :=
  open Classical in if v ∈ flippedVertices G₂ σ' then !σ' v else σ' v

/-- The balance rule: when every vertex ends in its community after the flips and the partial
recovery is balanced, the numbers of flips in the two communities agree, and the local
improvement returns the communities. -/
theorem localImprovement_eq_of_flipLabel_eq {n : ℕ} (σ σ' : Fin n → Bool)
    (hσ : σ ∈ balancedLabellings n) (hσ' : σ' ∈ balancedLabellings n)
    (G₂ : SimpleGraph (Fin n)) (h : ∀ v, flipLabel G₂ σ' v = σ v) :
    localImprovement G₂ σ' = σ := by
  sorry

open Classical in
/-- The degree of `v` in a graph on `Fin n`. -/
noncomputable def degreeIn {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  #{u | H.Adj v u}

/-- **Lemma 14** (`prop:degH1`): with high probability, every vertex has degree at most
`2 C n / log n` in `H₁`, an Erdős–Rényi graph on `n` vertices with edge probability `C / log n`. -/
theorem lemma14 {C : ℝ} (hC : 0 < C) :
    Tendsto (fun m : ℕ => condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m)))
        (stdLabelling m) fun H => ∀ v, (degreeIn H v : ℝ) ≤ 2 * C * (2 * m) / log (2 * m))
      atTop (𝓝 1) := by
  sorry

/-- `rt:degH2` (proof of Theorem 4): "the degree of any node in `H₂` is at least
`n(1 - 2C/log n)`" with high probability;
`H₂` is the complement of `H₁`. -/
theorem degree_compl_ge {C : ℝ} (hC : 0 < C) :
    Tendsto (fun m : ℕ => condProb (min 1 (C / log (2 * m))) (min 1 (C / log (2 * m)))
        (stdLabelling m)
        fun H => ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn Hᶜ v : ℝ))
      atTop (𝓝 1) := by
  sorry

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
  sorry

open Classical in
/-- **Eq. (23)** (`looseprobfail`): given a balanced labelling `σ`, a balanced partial recovery `σ'`
that agrees with `σ` except on at most `δ n/2` vertices of each community, and an `H₁` whose
complement `H₂` has minimum degree at least `n(1 - 2C/log n)` (`degree_compl_ge`), the probability
that a vertex `e` is mislabelled after the flips is at most the probability of Lemma 9. The paper's
Eq. (22) idealises the counts (exactly `δ n/2` misclassified vertices per community, and `e`
counted among its own community); the bound holds with the lengths of Lemma 9. -/
theorem eq23 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) {m : ℕ} {δ C : ℝ}
    (σ : Fin (2 * m) → Bool) (hσ : σ ∈ balancedLabellings (2 * m)) (σ' : Fin (2 * m) → Bool)
    (hσ' : σ' ∈ balancedLabellings (2 * m))
    (hagree : (#{v | σ' v ≠ σ v} : ℝ) ≤ δ * (2 * m))
    (H₁ : SimpleGraph (Fin (2 * m)))
    (hH : ∀ v, 2 * m * (1 - 2 * C / log (2 * m)) ≤ (degreeIn H₁ᶜ v : ℝ)) (e : Fin (2 * m)) :
    condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) σ
        (fun G => flipLabel (G \ H₁) σ' e ≠ σ e) ≤
      tail4 ⌈(1 - δ) * m⌉₊ ⌊δ * m⌋₊ ⌊(1 - δ) * m - 2 * C * (2 * m) / log (2 * m)⌋₊
        ⌊δ * m - 2 * C * (2 * m) / log (2 * m)⌋₊ (edgeProb α (2 * m)) (edgeProb β (2 * m)) := by
  sorry

/-- `rt:g-continuity` (proof of Theorem 4): "`g(α, β, δ')` converges continuously to `f(α, β)`
when `δ' → 0`", and
`γ δ(C) → 0` when `δ(C) → 0`. -/
theorem tendsto_gFun4 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun δ' => gFun4 α β δ') (𝓝 0) (𝓝 (thresholdF α β)) ∧
      Tendsto (fun δ => gammaC δ * δ) (𝓝[>] 0) (𝓝 0) := by
  sorry

open Classical in
/-- **Eq. (25)** (`fail:last`): under the conditions of Eq. (23), the union bound over the vertices:
the probability that some vertex is mislabelled after the flips is at most `n` times the
probability of Lemma 9. -/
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
  sorry

/-- The partial recovery that Section VII-B takes from Massoulié's algorithm
(`rt:partial-recovery`): for `α > β ≥ 0` there is a procedure with the guarantee of
`PartialRecoveryGuarantee`, a balanced partition correct on all but a fraction `δ(C) → 0` of the
vertices of the sparse model with parameters `(C α, C β)`. Massoulié's theorem gives only a
partition positively correlated with the communities. -/
theorem partialRecovery_exists {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool, PartialRecoveryGuarantee α β PR := by
  sorry

end Abbe2016
