module

public import Abbe2016.SDP.Lemma6
public import Abbe2016.LowerBound.Events
public import Abbe2016.External.Tropp2012.MatrixBernstein

/-! # Theorem 3: the SDP recovers the communities

The proof of Theorem 3 writes the certificate matrix `2 L_SBM + 11ᵀ` as a sum over the pairs of
deterministic matrices `Δ⁺_{ij} = (e_i - e_j)(e_i - e_j)ᵀ` and `Δ⁻_{ij} = -(e_i + e_j)(e_i + e_j)ᵀ`
with random signs `α⁺_{ij}`, `α⁻_{ij}` (`1` for an edge, `-1` otherwise), and splits it into its
expectation `C` and the centred part `Γ`: `2 L_SBM + 11ᵀ = C - Γ`. Lemma 11 reduces the condition
(21) to the largest eigenvalues of the projections `Γ^1` of `Γ` on `1` and `Γ^{⊥1}` on its
orthogonal complement, which Lemmas 12 and 13 bound with the matrix Bernstein inequality
(Theorem 5, `External.Tropp2012.matrixBernstein`).

All of it given the standard labelling of `Fin (2 m)`, with `p = α log n / n`, `q = β log n / n`;
`Abbe2016.MainResults` transfers Theorem 3 to the model with a uniform labelling.

The proof of Lemma 11 bounds the quadratic form of `C - Γ` on `1` and on the orthogonal complement
of `1` and `g` separately, and leaves out the cross terms `1ᵀ Γ v`: on six vertices there are
graphs where both bounds hold and `C - Γ` is not positive semidefinite on `g^⊥`. Lemma 11 is
stated as printed. -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Filter Topology Real

variable {n : ℕ}

open Classical in
/-- The sign `α⁺_{ij}` or `α⁻_{ij}` of the pair `{i, j}`: `1` for an edge, `-1` otherwise. -/
noncomputable def pairSign (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else -1

/-- `Δ⁺_{ij} = (e_i - e_j)(e_i - e_j)ᵀ`. -/
noncomputable def deltaPlus (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)

/-- `Δ⁻_{ij} = -(e_i + e_j)(e_i + e_j)ᵀ`. -/
noncomputable def deltaMinus (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  -vecMulVec (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)

/-- The decomposition of the proof of Theorem 3:
`2 L_SBM + 11ᵀ = ∑_{i<j, j ∈ S(i)} α⁺_{ij} Δ⁺_{ij} + ∑_{i<j, j ∉ S(i)} α⁻_{ij} Δ⁻_{ij}`
(printed with `+ I_n`, as in Lemma 6). -/
theorem certMatrix_eq_sum (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) :
    certMatrix σ G =
      ∑ i, ∑ j ∈ Ioi i, if σ i = σ j then pairSign G i j • deltaPlus i j
        else pairSign G i j • deltaMinus i j := by
  sorry

/-- The expectation
`C = ∑_{i<j, j ∈ S(i)} (2p - 1) Δ⁺_{ij} + ∑_{i<j, j ∉ S(i)} (2q - 1) Δ⁻_{ij}`. -/
noncomputable def cMatrix (σ : Fin n → Bool) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, ∑ j ∈ Ioi i, if σ i = σ j then (2 * p - 1) • deltaPlus i j else (2 * q - 1) • deltaMinus i j

/-- The centred part `Γ = C - (2 L_SBM + 11ᵀ)`. -/
noncomputable def gammaMatrix (σ : Fin n → Bool) (p q : ℝ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  cMatrix σ p q - certMatrix σ G

/-- `E[α⁺_{ij}] = 2p - 1` and `E[α⁻_{ij}] = 2q - 1` (proof of Theorem 3). -/
theorem expectation_pairSign {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (i j : Fin n) (hij : i < j) :
    ∑ G : SimpleGraph (Fin n), graphProb p q σ G * pairSign G i j =
      if σ i = σ j then 2 * p - 1 else 2 * q - 1 := by
  sorry

/-- `E[Γ] = 0` (proof of Theorem 3): `C` is the expectation of `2 L_SBM + 11ᵀ`. -/
theorem expectation_gammaMatrix {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) :
    ∑ G : SimpleGraph (Fin n), graphProb p q σ G • gammaMatrix σ p q G = 0 := by
  sorry

/-- The entries of `C` (proof of Lemma 11): `d = n(p - q) - 2p + 1` on the diagonal,
`a = -2p + 1` inside a community and `b = -2q + 1` across, for a balanced labelling. -/
theorem cMatrix_apply (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ) (i j : Fin n) :
    cMatrix σ p q i j =
      if i = j then n * (p - q) - 2 * p + 1 else if σ i = σ j then -2 * p + 1 else -2 * q + 1 := by
  sorry

/-- The eigenvalues of `C` (proof of Lemma 11), for a balanced labelling: `λ₁ = n - 2β log n` on
`1`, `λ₂ = 0` on `g`, and `λ₃ = (α - β) log n` on the orthogonal complement of `1` and `g`; here
`n - 2β log n = n(1 - 2q)` and `(α - β) log n = n(p - q)`. -/
theorem cMatrix_eigen (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ) :
    cMatrix σ p q *ᵥ (fun _ => 1) = (n * (1 - 2 * q)) • (fun _ => 1) ∧
      cMatrix σ p q *ᵥ signVector σ = 0 ∧
      ∀ v : Fin n → ℝ, (fun _ => (1 : ℝ)) ⬝ᵥ v = 0 → signVector σ ⬝ᵥ v = 0 →
        cMatrix σ p q *ᵥ v = (n * (p - q)) • v := by
  sorry

/-- "`g` is also an eigenvector for `Γ` corresponding to eigenvalue `0`" (proof of Lemma 11). -/
theorem gammaMatrix_signVector (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (G : SimpleGraph (Fin n)) : gammaMatrix σ p q G *ᵥ signVector σ = 0 := by
  sorry

/-- The projection `Q = 11ᵀ/n` onto the line of `1`. -/
noncomputable def projOne (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • onesMatrix n

/-- The projection `P = I_n - 11ᵀ/n` onto the orthogonal complement of `1`. -/
noncomputable def projPerpOne (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - projOne n

/-- Condition (21): `C - Γ ⪰ 0`, and `C - Γ` is positive definite on the orthogonal complement
of `g` (`λ_min(C^{⊥g} - Γ^{⊥g}) > 0`). -/
def Condition21 (σ : Fin n → Bool) (p q : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  (cMatrix σ p q - gammaMatrix σ p q G).PosSemidef ∧
    ∀ x : Fin n → ℝ, x ≠ 0 → signVector σ ⬝ᵥ x = 0 →
      0 < x ⬝ᵥ ((cMatrix σ p q - gammaMatrix σ p q G) *ᵥ x)

/-- "Condition (18) is then equivalent to (21)" (proof of Theorem 3), for a balanced labelling
with `n ≥ 2`. -/
theorem condition21_iff (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 2 ≤ n)
    (p q : ℝ) (G : SimpleGraph (Fin n)) :
    Condition21 σ p q G ↔ ∃ hpsd : (certMatrix σ G).PosSemidef,
      0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn := by
  sorry

/-- `Γ^1 = Q Γ Q`, the projection of `Γ` on the line of `1`, given the standard labelling. -/
noncomputable def gammaOne (α β : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  projOne (2 * m) * gammaMatrix (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m)) G *
    projOne (2 * m)

/-- `Γ^{⊥1} = P Γ P`, the projection of `Γ` on the orthogonal complement of `1`, given the
standard labelling. -/
noncomputable def gammaPerpOne (α β : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  projPerpOne (2 * m) * gammaMatrix (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m)) G *
    projPerpOne (2 * m)

open External.Tropp2012 in
/-- **Lemma 11** (`lemma:lemma2SDP`): if `P(λ_max(Γ^1) ≥ n - 2β log n) < n^{-ε}` and
`P(λ_max(Γ^{⊥1}) ≥ (α - β) log n) < n^{-ε}` for some `ε > 0` and `n` large, then condition (21)
holds with high probability. -/
theorem lemma11 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => 2 * m - 2 * β * log (2 * m) ≤ lambdaMax (gammaOne α β m G)) <
          (2 * m : ℝ) ^ (-ε) ∧
        stdProb α β m (fun G => (α - β) * log (2 * m) ≤ lambdaMax (gammaPerpOne α β m G)) <
          (2 * m : ℝ) ^ (-ε)) :
    Tendsto (fun m => stdProb α β m
        (Condition21 (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 1) := by
  sorry

open External.Tropp2012 in
/-- **Lemma 12** (`lemma:proj1`): for `n` big enough, `P(n - 2β log n ≤ λ_max(Γ^1)) < n^{-ε}`
for some `ε > 0`. -/
theorem lemma12 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      stdProb α β m (fun G => 2 * m - 2 * β * log (2 * m) ≤ lambdaMax (gammaOne α β m G)) <
        (2 * m : ℝ) ^ (-ε) := by
  sorry

open External.Tropp2012 in
/-- **Lemma 13** (`lemma:projorth1`): if `(α - β)² > 8(α + β) + (8/3)(α - β)`, then
`P(λ_max(Γ^{⊥1}) ≥ (α - β) log n) < n^{-ε}` for some `ε > 0`, for every `n` at which
`α log n / n ≤ 1`. -/
theorem lemma13 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, 0 < m → α * log (2 * m) ≤ 2 * m →
      stdProb α β m (fun G => (α - β) * log (2 * m) ≤ lambdaMax (gammaPerpOne α β m G)) <
        (2 * m : ℝ) ^ (-ε) := by
  sorry

/-- **Theorem 3** (`theorem:main_SDP_provenintheappendix`) given the standard labelling: if
`(α - β)² > 8(α + β) + (8/3)(α - β)`, the SDP (17) has the unique solution `g gᵀ` with high
probability. -/
theorem theorem3_std {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    Tendsto (fun m => stdProb α β m (fun G => SDPUniqueSolution (sdpMatrix G)
        (vecMulVec (signVector (stdLabelling m)) (signVector (stdLabelling m)))))
      atTop (𝓝 1) := by
  sorry

end Abbe2016
