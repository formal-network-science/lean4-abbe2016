# Tropp (2012): the matrix Bernstein inequality

J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
Computational Mathematics 12(4), 389–434 (2012), <https://doi.org/10.1007/s10208-011-9099-z>,
Theorem 1.4: the paper's Theorem 5 and its reference [36].

## Statement

[`MatrixBernstein.lean`](MatrixBernstein.lean), `External.Tropp2012.matrixBernstein`: for
independent random real symmetric matrices `X_k` of dimension `d` with integrable entries,
`E X_k = 0` and `λ_max(X_k) ≤ R` almost surely, and every `t ≥ 0`,
`P(λ_max(∑ X_k) ≥ t) ≤ d exp(-(t²/2)/(σ² + R t/3))`, `σ² = ‖∑ E X_k²‖`. Tropp states it for
self-adjoint matrices; the paper applies it to real symmetric ones.

## How the paper uses it

Lemmas 12 and 13 apply it to the projections `Γ^1` and `Γ^{⊥1}` of the centred certificate
matrix, written as sums over the pairs of vertices of independent mean-zero matrices.

## Proof

From `MatrixConcentration.bernstein_tail_real` of
[lean4-matrix-concentration](https://github.com/vltanh/lean4-matrix-concentration), by Tropp's
argument: Lieb's concavity theorem, the subadditivity of matrix cumulant generating functions, the
master tail bound, and the Bernstein bound on the matrix moment generating function. The package
follows the account of J. A. Tropp, *An introduction to matrix concentration inequalities*,
Foundations and Trends in Machine Learning 8(1–2), 1–230 (2015),
[arXiv:1501.01571](https://arxiv.org/abs/1501.01571).
