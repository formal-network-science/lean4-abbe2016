# Tropp (2012): the Bernstein inequality, for matrices and for scalars

J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
Computational Mathematics 12(4), 389–434 (2012), <https://doi.org/10.1007/s10208-011-9099-z>,
Theorem 1.4: the paper's Theorem 5 and its reference [36].

## Statements

- [`MatrixBernstein.lean`](MatrixBernstein.lean), [`External.Tropp2012.matrixBernstein`](MatrixBernstein.lean#L39): for
  independent random real symmetric matrices `X_k` of dimension `d` with integrable entries,
  `E X_k = 0` and `λ_max(X_k) ≤ R` almost surely, and every `t ≥ 0`,
  `P(λ_max(∑ X_k) ≥ t) ≤ d exp(-(t²/2)/(σ² + R t/3))`, `σ² = ‖∑ E X_k²‖`. Tropp states it for
  self-adjoint matrices; the paper applies it to real symmetric ones.
- [`Bernstein.lean`](Bernstein.lean), [`External.Tropp2012.bernstein`](Bernstein.lean#L139): the case of dimension `1`. For
  independent centred real random variables `X_1, …, X_N` with `X_i ≤ b` almost surely and
  `∑ E X_i² ≤ v`, and every `t ≥ 0`, `P(∑ X_i ≥ t) ≤ exp(-(t²/2)/(v + b t/3))`.

## How the paper uses them

- Lemmas 12 and 13 apply the matrix inequality to the projections `Γ^1` and `Γ^{⊥1}` of the centred
  certificate matrix, written as sums over the pairs of vertices of independent mean-zero matrices.
- Eqs. (50)-(51), (53) and (54) of the proof of Lemma 8, and Eq. (59) of the proof of Lemma 9, apply
  "Bernstein's inequality", without a reference, to sums of centred Bernoulli variables.

## Proofs

- The matrix inequality is proved from [`MatrixConcentration.bernstein_tail_real`](https://github.com/vltanh/lean4-matrix-concentration/blob/326ccec7e22c8b278f4eaee97e312186c46898fb/MatrixConcentration/Bernstein/Hermitian.lean#L149) of
  [lean4-matrix-concentration](https://github.com/vltanh/lean4-matrix-concentration), by Tropp's
  argument: Lieb's concavity theorem, the subadditivity of matrix cumulant generating functions, the
  master tail bound, and the Bernstein bound on the matrix moment generating function. The package
  follows the account of J. A. Tropp, *An introduction to matrix concentration inequalities*,
  Foundations and Trends in Machine Learning 8(1–2), 1–230 (2015),
  [arXiv:1501.01571](https://arxiv.org/abs/1501.01571).
- The scalar inequality is proved by Chernoff's method, not through matrices: Bernstein's bound on
  the moment generating function of a centred variable bounded above by `b`,
  `E e^{s X} ≤ exp(s² E X² / (2(1 - s b/3)))` for `0 ≤ s < 3/b` (from
  `(1 - x/3) e^x ≤ 1 + 2x/3 + x²/6`), the product of the moment generating functions of independent
  variables, and Markov's inequality, at `s = t/(v + b t/3)` (at `s = 3/(2b)` when `v = 0`).
