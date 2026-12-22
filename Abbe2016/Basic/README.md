# General mathematics

The lemmas that the proofs of the paper's claims use and that say nothing about the paper or about
network science. They are kept apart from the paper's library so that it holds only the paper's
mathematics, and so that they can be contributed to Mathlib: their declarations are in Mathlib's
namespaces (`Nat`, `Matrix`, `SimpleGraph`, `Finset`) and named as Mathlib would name them. They
import only Mathlib.

- [`Binomial.lean`](Binomial.lean): binomial coefficients and factorials. `C(n, k) ≤ (n e/k)^k`
  ([`Nat.choose_le_mul_exp_div_pow`](Binomial.lean#L24)), `log C(N, k) ≥ k log N - log k! - log 4` for `k ≤ √N`
  ([`Nat.log_choose_ge`](Binomial.lean#L143)), `log k! ≤ (k + 1) log(k + 1) - k` ([`Nat.log_factorial_le`](Binomial.lean#L175)), and the sharper
  `log k! ≤ (k + 1) log((k + 1)/e)` for `k ≥ 6` ([`Nat.log_factorial_le_of_six_le`](Binomial.lean#L183)), which fails at
  `k = 1` ([`Nat.not_log_factorial_le_one`](Binomial.lean#L194)).
- [`GraphPairs.lean`](GraphPairs.lean): a simple graph on `Fin n` as the set of its pairs `u < v`,
  sums over the graphs as sums over the sets of pairs ([`SimpleGraph.sum_graphs`](GraphPairs.lean#L171)), and the
  probability of a subset of a finite set whose elements are taken independently
  ([`Finset.subsetWeight`](GraphPairs.lean#L62)).
- [`Matrix.lean`](Matrix.lean): real symmetric matrices. The quadratic form of a conjugate, the trace
  of a product of positive semidefinite matrices, the quadratic form bounded by the largest
  eigenvalue, the quadratic form of `a I + b u uᵀ + c v vᵀ`, and bounds on the spectrum and on the
  operator norm from the quadratic form.

Before adding a lemma, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`). A lemma that
a second repository of the collection needs moves to `NetworkScience/ForMathlib/` (lean4-netsci,
docs/CONVENTIONS.md, Section 4).
