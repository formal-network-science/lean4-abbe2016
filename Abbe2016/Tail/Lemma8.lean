module

public import Abbe2016.Tail.Lemma7

/-! # Eq. (27), Lemma 8 and Eq. (13): upper bounds on `T(m, p, q, 0)`

Lemma 8 bounds `T(m, p, q, 0)` for `m = 2k(n/2 - k)`, `1 ≤ k ≤ n/4`, by
`exp(-(2m/n)(f(α, β) + o(1)) log n)`. The proof of Theorem 2 sums this bound over `k`, so the
`o(1)` is uniform in `k`, as the proof of Lemma 8 gives it. Eq. (13), which the paper attributes
to Lemma 8, is the same bound without the `o(1)`.

Eq. (27) is the order of `T(n/2, p, q, 0)`, which the paper states without proof. The theorems take
`n = 2m`, so that `n/2 = m`.

The steps of the proof of Lemma 8 that a later proof uses are stated too: the dominant-term bound
of Eq. (48), and the Bernstein bound of Eq. (51), which the proof of Lemma 9 uses again. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- **Eq. (27)** (`behaviorT`): `T(n/2, α log n / n, β log n / n, 0) = exp(-(f(α, β) + o(1)) log n)`
("It can be shown that", without a proof in the paper). -/
theorem eq27 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      exp (-(thresholdF α β + η) * log (2 * m)) ≤
          tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ∧
        tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
          exp (-(thresholdF α β - η) * log (2 * m)) := by
  sorry

/-- **Eq. (48)** (`eq:48`): in the first case of the proof of Lemma 8, each term
`P(Z = k₂) P(W = k₁)`, `k₁ ≤ k₂`, of `T(m, p, q, 0)` is at most `T*(m, p, q, 0)`, so
`T(m, p, q, 0) ≤ m² T*(m, p, q, 0)` (for `m ≥ 3`, which the case `m ≥ n log log n` ensures),
when `0 ≤ q ≤ p ≤ 1`. -/
theorem eq48 {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) {m : ℕ} (hm : 3 ≤ m) :
    tailT m p q 0 ≤ (m : ℝ) ^ 2 * dominantT m p q 0 := by
  sorry

/-- **Eq. (51)** (`Bst1`): when `m < n log log n`,
`P(Z - W ≥ log² n) ≤ exp(-Ω(1) log² n / log log n)`, by Bernstein's inequality; `Ω(1)` is a
constant `κ > 0` that depends on `α` and `β` only. -/
theorem eq51 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) < n * log (log n) →
      tailT m (edgeProb α n) (edgeProb β n) (log n ^ 2) ≤ exp (-κ * log n ^ 2 / log (log n)) := by
  sorry

/-- **Lemma 8** (`lemma:pnk_fromCLT_ITub`): for `n` sufficiently large and `1 ≤ k ≤ n/4`,
`T(m, α log n / n, β log n / n, 0) ≤ exp(-(2m/n)(f(α, β) + o(1)) log n)` with `m = 2k(n/2 - k)`,
the `o(1)` uniform in `k`. -/
theorem lemma8 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 4 * k ≤ 2 * m →
      tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
        exp (-(2 * (2 * k * (m - k) : ℕ) / (2 * m : ℝ)) * (thresholdF α β - η) * log (2 * m)) := by
  sorry

/-- **Eq. (13)** (`eq:comesfromBernstein`): `P_n^{(k)} = T(2k(n/2 - k), p, q, 0) ≤
exp(-(log n / n) · 4k(n/2 - k) · f(α, β))`, for every `n = 2m` with `α log n / n ≤ 1` and every
`k ≤ n/2`. -/
theorem eq13 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (m k : ℕ) (hk : k ≤ m)
    (hp : α * log (2 * m) / (2 * m) ≤ 1) :
    tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
      exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ)) * thresholdF α β) := by
  sorry

/-- **Eq. (45)** (`start`): `T(m, p, q, δ) ≥ T*(m, p, q, δ)` for an integer `δ ≥ 0`: `T` is at
least each of its terms `P(W = k, Z = k + δ)`. -/
theorem eq45 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m δ : ℕ) :
    dominantT m p q δ ≤ tailT m p q δ := by
  sorry

/-- **Eq. (52)** (`smallsum`), with the factors that the paper's two steps give: for
`0 ≤ q ≤ p ≤ 1` and an integer `L`,
`P(0 ≤ Z - W ≤ L) ≤ (L + 1)² T*(m, p, q, 0) + (L + 1) P(Z ≥ L) P(W ≥ L)`. The paper writes
`log⁴ n T* + log² n P(Z ≥ log² n) P(W ≥ log² n)` with `L = log² n`, after replacing the term
`P(Z = k₁ + k₂)` of the first sum by `P(Z = k₂)`; the bound follows from the dominant-term argument
of Eq. (48) instead. -/
theorem eq52 {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (m L : ℕ) :
    tailT m p q 0 - tailT m p q (L + 1) ≤
      ((L : ℝ) + 1) ^ 2 * dominantT m p q 0 +
        ((L : ℝ) + 1) * ((∑ l ∈ Icc L m, binPMF m q l) * (∑ k ∈ Icc L m, binPMF m p k)) := by
  sorry

end Abbe2016
