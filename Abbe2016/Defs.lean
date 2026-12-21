module

public import Mathlib
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Abbe2016/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib and CSLib (the Turing machines
and the encodings, for the polynomial-time statements), and nothing from this project, from
`NetworkScience` or from any other repository of the collection. The library proves that these
definitions agree with those of `NetworkScience` that it uses.

## Conventions

The vertices are `Fin n`. A labelling `σ : Fin n → Bool` puts vertex `v` in the community
`σ v`; it is balanced when exactly half of the vertices have the label `true` (the paper's
`|{v ∈ [n] : X_v = 1}| = n/2`), so `n` is even, and the theorems take `n = 2 * m`. A labelling
and its complement describe the same partition (`SamePartition`): the communities can only be
recovered up to a global flip.

The model `𝒢(n, p, q)` draws the labelling uniformly among the balanced ones, and then each pair
of distinct vertices independently: an edge with probability `p` inside a community and `q`
across. A probability of this model is a finite sum (`sbmProb`): the average over the balanced
labellings of the sum, over the simple graphs on `Fin n`, of the product over the pairs `u < v`
of the probability of each pair's state. The paper's `p = α log n / n` and `q = β log n / n` are
`edgeProb α n` and `edgeProb β n`, clamped at `1`, which changes nothing for `n` large. Logarithms
are natural, and `x / 0 = 0`.

Maximum likelihood fails (`MLFails`) when some balanced partition other than the true one has a
likelihood at least as large as the true one's: a tie counts as a failure, since a maximiser that
breaks it may then return the wrong partition.

An estimator is computed in polynomial time (`PolyTimeEstimator`) when a multitape Turing machine
computes its values from the adjacency matrix of the graph, in time and space polynomial in the
length of its input. An algorithm that draws a graph `H₁` reads its adjacency matrix too
(`PolyTimeEstimatorWith`): the time to draw it is not counted. -/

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
