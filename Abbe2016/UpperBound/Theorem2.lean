module

public import Abbe2016.LowerBound.Events
public import Abbe2016.Tail.Lemma8
public import Abbe2016.Basic.Binomial
public import Abbe2016.External.ErdosRenyi1959.Isolated

/-! # Section VI: the information-theoretic upper bound

Lemma 5, the union bound (12) over the probabilities `P_n^{(k)}` of Eq. (11), the bounds (14) and
(15), and Theorem 2 given the standard labelling of `Fin (2 m)`; `Abbe2016.MainResults`
transfers it to the model with a uniform labelling. Theorem 2's case `β = 0` follows from the
connectivity of `G(n/2, α log n / n)` (the paper's remark, from Erdős and Rényi).

Eq. (13) is in `Abbe2016.Tail.Lemma8`. The paper derives it from Lemma 8, whose exponent carries an
`o(1)` that (13) drops, so that Lemma 8 does not give it; (13) holds exactly, by the Chernoff bound
with the optimal parameter, and the proof of Theorem 2 follows the paper's chain (12)-(15).
The second line of the last display of the proof has `-2k(log 2k - (2k/n) log n + 1)` where the
next line uses `-1`: a misprint. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- **Lemma 5** (`lem:ml-swap`, no label in the paper): if maximum likelihood does not coincide
with the ground truth, that is, if another balanced partition cuts at most as many edges as the
true one, then there are `1 ≤ k ≤ n/4`, `A_w ⊆ A` and `B_w ⊆ B` with `|A_w| = |B_w| = k` and
`E(A_w, B \ B_w) + E(B_w, A \ A_w) ≥ E(A_w, A \ A_w) + E(B_w, B \ B_w)`. -/
theorem lemma5 {m : ℕ} (G : SimpleGraph (Fin (2 * m))) (τ : Fin (2 * m) → Bool)
    (hτ : τ ∈ balancedLabellings (2 * m)) (hne : ¬ SamePartition (stdLabelling m) τ)
    (hcut : cutSize G τ ≤ cutSize G (stdLabelling m)) :
    ∃ k : ℕ, 1 ≤ k ∧ 4 * k ≤ 2 * m ∧ ∃ Aw ⊆ commA m, ∃ Bw ⊆ commB m, #Aw = k ∧ #Bw = k ∧
      edgesBetween G Aw (commA m \ Aw) + edgesBetween G Bw (commB m \ Bw) ≤
        edgesBetween G Aw (commB m \ Bw) + edgesBetween G Bw (commA m \ Aw) := by
  sorry

/-- Maximum likelihood is the minimum bisection (Section III), given the standard labelling: for
`0 < q < p < 1`, maximum likelihood fails exactly when another balanced partition cuts at most as
many edges as the true one. -/
theorem mlFails_std_iff {m : ℕ} {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (G : SimpleGraph (Fin (2 * m))) :
    MLFails p q (stdLabelling m) G ↔ ∃ τ ∈ balancedLabellings (2 * m),
      ¬ SamePartition (stdLabelling m) τ ∧ cutSize G τ ≤ cutSize G (stdLabelling m) := by
  sorry

/-- The event of Eq. (11) for the sets `A_w ⊆ A` and `B_w ⊆ B`:
`E(A_w, B \ B_w) + E(B_w, A \ A_w) ≥ E(A_w, A \ A_w) + E(B_w, B \ B_w)`. -/
def EventSwap {m : ℕ} (Aw Bw : Finset (Fin (2 * m))) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  edgesBetween G Aw (commA m \ Aw) + edgesBetween G Bw (commB m \ Bw) ≤
    edgesBetween G Aw (commB m \ Bw) + edgesBetween G Bw (commA m \ Aw)

/-- **Eq. (11)** (`eq:def:Pnk_1`) and the identity after Eq. (12): for `A_w ⊆ A` and `B_w ⊆ B` of
size `k`, `P_n^{(k)} = T(2k(n/2 - k), p, q, 0)`. -/
theorem eq11 (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {m k : ℕ} (Aw Bw : Finset (Fin (2 * m)))
    (hA : Aw ⊆ commA m) (hB : Bw ⊆ commB m) (hAk : #Aw = k) (hBk : #Bw = k) :
    stdProb α β m (EventSwap Aw Bw) =
      tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 := by
  sorry

/-- **Eq. (12)** (`eq:pF_unionbound_ITub`): `P(F) ≤ ∑_{k=1}^{n/4} C(n/2, k)² P_n^{(k)}`, for
`0 < q < p < 1`. -/
theorem eq12 {α β : ℝ} (m : ℕ) (hq : 0 < edgeProb β (2 * m))
    (hqp : edgeProb β (2 * m) < edgeProb α (2 * m)) (hp : edgeProb α (2 * m) < 1) :
    stdProb α β m (EventF α β m) ≤
      ∑ k ∈ Icc 1 (2 * m / 4), (m.choose k : ℝ) ^ 2 *
        tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 := by
  sorry

/-- **Eq. (14)** (`eq:outsidelemmaboundpf5_IT_ub`): combining (12) and (13) with
`C(n, k) ≤ (ne/k)^k`, `P(F) ≤ ∑_{k=1}^{n/4} exp[2k(log n - log 2k + 1 - (1 - 2k/n) c_{α,β} log n)]`,
for `n = 2m` with `0 < q < p < 1`. -/
theorem eq14 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (m : ℕ) (hq : 0 < edgeProb β (2 * m))
    (hqp : edgeProb β (2 * m) < edgeProb α (2 * m)) (hp : edgeProb α (2 * m) < 1) :
    stdProb α β m (EventF α β m) ≤
      ∑ k ∈ Icc 1 (2 * m / 4), exp (2 * k * (log (2 * m) - log (2 * k) + 1 -
        (1 - 2 * k / (2 * m)) * thresholdF α β * log (2 * m))) := by
  sorry

/-- "For sufficiently large `n`, `1 ≤ k ≤ n/4`: `log 2k - (2k/n) log n ≥ (1/3) log(2k)`" (proof of
Theorem 2). -/
theorem log_two_mul_sub_ge :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 4 * k ≤ n →
      1 / 3 * log (2 * k) ≤ log (2 * k) - 2 * k / n * log n := by
  sorry

/-- "`∑_{k=1}^{n/4} exp[-(2/3) k (log 2k - 3)] = O(1)`" (proof of Theorem 2): the partial sums are
bounded. -/
theorem sum_exp_bounded :
    ∃ B : ℝ, ∀ K : ℕ, ∑ k ∈ Icc 1 K, exp (-(2 / 3) * k * (log (2 * k) - 3)) ≤ B := by
  sorry

/-- **Eq. (15)** (`eq:with14epsilon_14`): if `(α + β)/2 - √(αβ) ≥ 1 + ε`, there is `c > 0` with
`P(F) ≤ c n^{-ε/4}` for `n` sufficiently large. -/
theorem eq15 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {ε : ℝ} (hε : 0 < ε)
    (h : 1 + ε ≤ thresholdF α β) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      stdProb α β m (EventF α β m) ≤ c * (2 * m : ℝ) ^ (-(ε / 4)) := by
  sorry

/-- **Theorem 2** (`theorem:main_upperbound_2`) given the standard labelling: for `α > β ≥ 0`
with `f(α, β) > 1`, `P(F) → 0`. The case `β > 0` follows the paper's proof, the case `β = 0` its
remark on the connectivity of Erdős–Rényi graphs. -/
theorem theorem2_std {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < thresholdF α β) :
    Tendsto (fun m => stdProb α β m (EventF α β m)) atTop (𝓝 0) := by
  sorry

end Abbe2016
