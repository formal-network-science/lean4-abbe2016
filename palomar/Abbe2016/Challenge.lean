module

public import Mathlib
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-! # Abbe, Bandeira, Hall 2016: the statements of record

E. Abbe, A. S. Bandeira, G. Hall, *Exact Recovery in the Stochastic Block Model*, IEEE
Transactions on Information Theory 62(1), 471–487 (2016),
<https://doi.org/10.1109/TIT.2015.2490670>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Abbe2016Challenge`. This module imports only Lean, Mathlib and CSLib (the Turing machines and the
encodings, for polynomial time).

## The model

The vertices are `Fin n` with `n = 2 m`. A balanced labelling `σ : Fin n → Bool` is drawn
uniformly, and each pair of distinct vertices is an edge independently, with probability `p`
inside a community and `q` across (`sbmProb`, a finite sum). The regime is `p = α log n / n`,
`q = β log n / n` (`edgeProb`, clamped at `1`, which changes nothing for `n` large). Communities
are recovered up to a global flip (`SamePartition`). Maximum likelihood fails (`MLFails`) when a
balanced partition other than the true one has a likelihood at least as large; ties count as
failures. "With high probability" means with a probability that tends to `1` as `m → ∞`.

## The theorems

- `theorem1` (Theorem 1): if `α > β ≥ 0` and `(α + β)/2 - √(αβ) < 1`, then for `n` large maximum
  likelihood fails with a probability bounded below by a positive constant.
- `theorem1_estimator` (the paper's Section III: maximum a posteriori decoding is optimal): under
  the same conditions, every estimator of the partition fails with a probability bounded below by
  a positive constant.
- `theorem2` (Theorem 2): if `α > β ≥ 0` and `(α + β)/2 - √(αβ) > 1`, maximum likelihood recovers
  the partition with high probability.
- `theorem3` (Theorem 3): if `α > β ≥ 0` and `(α - β)² > 8(α + β) + (8/3)(α - β)`, then with high
  probability the semidefinite program (17), `max Tr(B X)` over positive semidefinite `X` with unit
  diagonal, has the unique solution `g gᵀ`, where `B` is `1` on edges, `-1` on non-edges and `0`
  on the diagonal, and `g` is `±1` by community.
- `theorem3_polyTime` (Theorem 3, its last sentence): one estimator, computed in polynomial time by
  a multitape Turing machine from the adjacency matrix, recovers the partition with high probability
  for all `α`, `β` under the same condition.
- `theorem4` (Theorem 4): if `α > β ≥ 0` and `(α + β)/2 - √(αβ) > 1`, then for every partial
  recovery procedure with the guarantee of Section VII-B (`PartialRecoveryGuarantee`: run with a
  parameter `C` on the model with edge probabilities `C α / n` and `C β / n`, it returns with high
  probability a balanced partition correct on `(1 - δ(C)) n` vertices, `δ(C) → 0`; the paper does
  not say that the partition is balanced, which the last rule of the algorithm needs), there is a
  `C` such that the algorithm of Section VII-B recovers the partition with high probability. The
  algorithm draws an Erdős–Rényi graph `H₁` with edge probability `C / log n`, runs the procedure
  on `G ∩ H₁`, and flips each vertex with more neighbours of `G \ H₁` in the opposite community
  than in its own, unless the numbers of flips in the two communities differ.
- `partialRecovery_exists`: such a partial recovery procedure, computed in polynomial time, exists
  for `α > β ≥ 0` (the paper takes it from Massoulié's algorithm, whose theorem gives less), so that
  `theorem4` and `theorem4_polyTime` apply.
- `theorem4_polyTime` (Theorem 4 with the efficiency of its algorithm): if the partial recovery is
  computed in polynomial time, so is the algorithm of Theorem 4, from the adjacency matrices of the
  observed graph and of `H₁`. The time to draw `H₁` is not counted.

The abstract also says that maximum likelihood is NP-hard in the worst case. This known fact, about
minimum bisection, is not among the statements here.

## Compared theorems

- `sbmProb_true`: the model is a probability distribution (`sbmProb` of the sure event is `1`).
- `edgeProb_eventually_eq`: `edgeProb c n = c log n / n` for `n` large.
- `mlFails_iff_cut`: for `0 < q < p < 1`, `MLFails` holds exactly when some other balanced
  partition cuts at most as many edges as the true one (maximum likelihood is the minimum
  bisection, Section III).
- `threshold_iff`: `(α + β)/2 - √(αβ) > 1` holds exactly when `α + β > 2` and
  `(α - β)² > 4(α + β) - 4` (the "i.e." of Theorem 2). -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Abbe2016

open Finset Filter Topology Matrix

/-- The edge probability `c log n / n` of the regime of the paper, clamped at `1`. -/
noncomputable def edgeProb (c : ℝ) (n : ℕ) : ℝ :=
  min 1 (c * Real.log n / n)

/-- The balanced labellings of `Fin n`: those with exactly `n / 2` vertices labelled `true`. -/
def balancedLabellings (n : ℕ) : Finset (Fin n → Bool) :=
  {σ | 2 * #{v | σ v = true} = n}

/-- Two labellings describe the same partition: they are equal, or complementary. -/
def SamePartition {n : ℕ} (σ τ : Fin n → Bool) : Prop :=
  τ = σ ∨ τ = fun v => !σ v

open Classical in
/-- The probability of the graph `G` in the model with labelling `σ`, edge probability `p` inside
a community and `q` across: the product, over the pairs `u < v`, of the probability of the pair's
state. It is also the likelihood of the labelling `σ` given the graph `G`. -/
noncomputable def graphProb {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) : ℝ :=
  ∏ u : Fin n, ∏ v ∈ Ioi u,
    if σ u = σ v then (if G.Adj u v then p else 1 - p) else (if G.Adj u v then q else 1 - q)

open Classical in
/-- The probability of the event `E` in the model `𝒢(n, p, q)`, whose labelling is uniform among
the balanced labellings. -/
noncomputable def sbmProb (n : ℕ) (p q : ℝ)
    (E : (Fin n → Bool) → SimpleGraph (Fin n) → Prop) : ℝ :=
  (∑ σ ∈ balancedLabellings n, ∑ G : SimpleGraph (Fin n), if E σ G then graphProb p q σ G else 0)
    / #(balancedLabellings n)

/-- Maximum likelihood fails on the graph `G` with true labelling `σ`: some balanced labelling of
another partition has a likelihood at least that of `σ`. -/
def MLFails {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ τ ∈ balancedLabellings n, ¬ SamePartition σ τ ∧ graphProb p q σ G ≤ graphProb p q τ G

open Classical in
/-- The matrix `B` of Eq. (16): zero on the diagonal, `1` for an edge, `-1` for a non-edge. -/
noncomputable def sdpMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else if G.Adj i j then 1 else -1

/-- The vector `g ∈ {±1}^n` of a labelling: `1` on the community `true`, `-1` on the other. -/
def signVector {n : ℕ} (σ : Fin n → Bool) : Fin n → ℝ :=
  fun i => if σ i then 1 else -1

/-- The feasible set of the SDP (17): positive semidefinite matrices with unit diagonal. -/
def SDPFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i, X i i = 1

/-- `X₀` is the unique solution of the SDP (17) `max Tr(B X)` over `SDPFeasible`. -/
def SDPUniqueSolution {n : ℕ} (B X₀ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SDPFeasible X₀ ∧ ∀ X, SDPFeasible X → X ≠ X₀ → (B * X).trace < (B * X₀).trace

open Classical in
/-- The probability of the event `E` of the model `𝒢(n, p, q)` together with a graph `H` drawn
independently, each pair an edge with probability `r` (an Erdős–Rényi graph). -/
noncomputable def sbmERProb (n : ℕ) (p q r : ℝ)
    (E : (Fin n → Bool) → SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) : ℝ :=
  (∑ σ ∈ balancedLabellings n, ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
      if E σ G H then graphProb p q σ G * graphProb r r σ H else 0)
    / #(balancedLabellings n)

open Classical in
/-- The vertices that the local improvement of Section VII-B flips: those with more neighbours in
`G₂` in the opposite community of the labelling `σ'` than in their own. -/
noncomputable def flippedVertices {n : ℕ} (G₂ : SimpleGraph (Fin n)) (σ' : Fin n → Bool) :
    Finset (Fin n) :=
  {v | #{u | G₂.Adj v u ∧ σ' u = σ' v} < #{u | G₂.Adj v u ∧ σ' u ≠ σ' v}}

open Classical in
/-- The local improvement of Section VII-B: flip the vertices of `flippedVertices`, unless the
numbers of flips in the two communities differ, in which case keep `σ'`. -/
noncomputable def localImprovement {n : ℕ} (G₂ : SimpleGraph (Fin n)) (σ' : Fin n → Bool) :
    Fin n → Bool :=
  if #{v ∈ flippedVertices G₂ σ' | σ' v = true} = #{v ∈ flippedVertices G₂ σ' | σ' v = false}
  then fun v => if v ∈ flippedVertices G₂ σ' then !σ' v else σ' v
  else σ'

/-- The algorithm of Section VII-B: split the observed graph `G` by the graph `H₁` into
`G₁ = H₁ ∩ G` and `G₂ = H₂ ∩ G`, where `H₂` is the complement of `H₁`, run the partial recovery
procedure `PR` on `G₁`, and improve its output locally with `G₂`. -/
noncomputable def twoStageAlgorithm {n : ℕ} (PR : SimpleGraph (Fin n) → Fin n → Bool)
    (G H₁ : SimpleGraph (Fin n)) : Fin n → Bool :=
  localImprovement (G \ H₁) (PR (G ⊓ H₁))

open Classical in
/-- The number of vertices that a labelling `τ` puts in the right community, up to a global flip:
the larger of the numbers of vertices where `τ` agrees with `σ` and where it disagrees. -/
noncomputable def agreement {n : ℕ} (σ τ : Fin n → Bool) : ℕ :=
  max #{v | τ v = σ v} #{v | τ v ≠ σ v}

/-- The guarantee that Section VII-B takes from partial recovery: for every large `C`, the
procedure `PR C`, run on a graph of the model with edge probabilities `C α / n` and `C β / n`,
returns with high probability a balanced partition correct on at least `(1 - δ(C)) n` vertices,
where `δ(C) → 0` as `C → ∞`. The paper does not say that the partition is balanced; the rule of
`localImprovement` on the numbers of flips needs it. -/
def PartialRecoveryGuarantee (α β : ℝ) (PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool) :
    Prop :=
  ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ C in atTop,
    Tendsto (fun m : ℕ => sbmProb (2 * m) (min 1 (C * α / (2 * m))) (min 1 (C * β / (2 * m)))
        (fun σ G => PR C (2 * m) G ∈ balancedLabellings (2 * m) ∧
          (1 - δ C) * (2 * m : ℝ) ≤ agreement σ (PR C (2 * m) G)))
      atTop (𝓝 1)

section PolynomialTime

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `f` is computed in polynomial time: a multitape Turing machine with a binary alphabet and
finitely many states computes `encOut (f a)` from `encIn a` within time and space bounded by
polynomially bounded functions of the length of `encIn a`. -/
def PolyTime {X Y : Type} (f : X → Y) (encIn : X ↪ List Bool) (encOut : Y ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

open Classical in
/-- The rows of the adjacency matrix of a graph on `Fin n`. -/
noncomputable def graphRows {n : ℕ} (G : SimpleGraph (Fin n)) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)

/-- The encoding of a labelling by the list of its values. -/
abbrev encLabels : List Bool ↪ List Bool := encList encBool

/-- The encoding of a matrix of truth values by the list of its rows. -/
abbrev encRows : List (List Bool) ↪ List Bool := encList (encList encBool)

/-- The estimator `est` is computed in polynomial time: some function on lists, computed in
polynomial time by a multitape Turing machine, takes the adjacency matrix of every graph `G` to the
values of `est n G`. -/
def PolyTimeEstimator (est : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool) : Prop :=
  ∃ f : List (List Bool) → List Bool, PolyTime f encRows encLabels ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), f (graphRows G) = List.ofFn (est n G)

/-- The estimator `est`, which reads the observed graph `G` and a graph `H` that it has drawn, is
computed in polynomial time from the two adjacency matrices. The time to draw `H` is not
counted. -/
def PolyTimeEstimatorWith
    (est : (n : ℕ) → SimpleGraph (Fin n) → SimpleGraph (Fin n) → Fin n → Bool) : Prop :=
  ∃ f : List (List Bool) × List (List Bool) → List Bool,
    PolyTime f (encProd encRows encRows) encLabels ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), f (graphRows G, graphRows H) = List.ofFn (est n G H)

end PolynomialTime

end Abbe2016

-- END SHARED DEFINITIONS

namespace Abbe2016Challenge

open Abbe2016 Finset Filter Topology Matrix

/-- **Theorem 1** (`theorem:mainlowerbound`). Let `α > β ≥ 0`. If `(α + β)/2 - √(αβ) < 1`, then
for sufficiently large `n`, maximum likelihood fails in recovering the communities with
probability bounded away from zero. -/
theorem theorem1 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : (α + β) / 2 - √(α * β) < 1) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      c ≤ sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))) := by
  sorry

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
          (fun σ G => ¬ SamePartition σ (est G)) := by
  sorry

/-- **Theorem 2** (`theorem:main_upperbound_2`). Let `α > β ≥ 0`. If `(α + β)/2 - √(αβ) > 1`,
then the maximum likelihood estimator exactly recovers the communities (up to a global flip), with
high probability. -/
theorem theorem2 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β)) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m))))
      atTop (𝓝 0) := by
  sorry

/-- **Theorem 3** (`theorem:main_SDP_provenintheappendix`). Let `α > β ≥ 0`. If
`(α - β)² > 8(α + β) + (8/3)(α - β)`, then with high probability the semidefinite program (17)
has a unique solution, the outer product `g gᵀ` of the vector `g ∈ {±1}ⁿ` that is `1` on one
community and `-1` on the other. -/
theorem theorem3 (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α)
    (h : 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2) :
    Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (fun σ G => SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ))))
      atTop (𝓝 1) := by
  sorry

/-- **Theorem 3, in polynomial time** (its last sentence: "Hence, if
`(α - β)² > 8(α + β) + (8/3)(α - β)`, full recovery of the communities is possible in polynomial
time"). One estimator, computed in polynomial time from the adjacency matrix of the graph, recovers
the communities with high probability for all `α > β ≥ 0` that satisfy the condition. -/
theorem theorem3_polyTime :
    ∃ est : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool, PolyTimeEstimator est ∧
      ∀ α β : ℝ, 0 ≤ β → β < α → 8 * (α + β) + 8 / 3 * (α - β) < (α - β) ^ 2 →
        Tendsto (fun m : ℕ => sbmProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m))
          (fun σ G => SamePartition σ (est (2 * m) G))) atTop (𝓝 1) := by
  sorry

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
      atTop (𝓝 1) := by
  sorry

/-- **Partial recovery** (`rt:partial-recovery`, Section VII-B: the guarantee that the paper takes
from Massoulié's algorithm): for `α > β ≥ 0` there is a partial recovery procedure with the
guarantee of `PartialRecoveryGuarantee`, computed in polynomial time for every value of its
parameter `C`. With it, `theorem4` and `theorem4_polyTime` apply to all `α > β ≥ 0` with
`(α + β)/2 - √(αβ) > 1`. -/
theorem partialRecovery_exists (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool,
      (∀ C, PolyTimeEstimator (PR C)) ∧ PartialRecoveryGuarantee α β PR := by
  sorry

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
        atTop (𝓝 1) := by
  sorry

/-- The model is a probability distribution: the sure event has probability `1`. (This holds for all
real `p` and `q`; for `0 ≤ p, q ≤ 1` the probabilities of the graphs are nonnegative.) -/
theorem sbmProb_true (m : ℕ) (p q : ℝ) : sbmProb (2 * m) p q (fun _ _ => True) = 1 := by
  sorry

/-- The clamping of `edgeProb` changes nothing for `n` large. -/
theorem edgeProb_eventually_eq (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, edgeProb c n = c * Real.log n / n := by
  sorry

open Classical in
/-- Maximum likelihood is the minimum bisection (Section III): for `0 < q < p < 1`, it fails
exactly when another balanced partition cuts at most as many edges as the true one. -/
theorem mlFails_iff_cut {n : ℕ} (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n)) :
    MLFails p q σ G ↔ ∃ τ ∈ balancedLabellings n, ¬ SamePartition σ τ ∧
      #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ τ u ≠ τ v} ≤
        #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ σ u ≠ σ v} := by
  sorry

/-- The "i.e." of Theorem 2: `(α + β)/2 - √(αβ) > 1` exactly when `α + β > 2` and
`(α - β)² > 4(α + β) - 4`. -/
theorem threshold_iff (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    1 < (α + β) / 2 - √(α * β) ↔ 2 < α + β ∧ 4 * (α + β) - 4 < (α - β) ^ 2 := by
  sorry

end Abbe2016Challenge
