# Erdős and Rényi (1959, 1960): the connectivity threshold of `G(N, p)`

P. Erdős, A. Rényi, *On random graphs I*, Publicationes Mathematicae Debrecen 6, 290–297 (1959),
and *On the evolution of random graphs*, Publications of the Mathematical Institute of the
Hungarian Academy of Sciences 5, 17–61 (1960): the paper's references [17] and [18].

## Statements

[`Isolated.lean`](Isolated.lean), for `G(N, p)` with each pair an edge independently with
probability `p`:

| Lean | Statement |
| --- | --- |
| [`External.ErdosRenyi1959.tendsto_erProb_exists_isolated`](Isolated.lean#L581) | if `0 ≤ p_N ≤ c log N / N` for `N` large, with `c < 1`, then `G(N, p_N)` has an isolated vertex with high probability |
| [`External.ErdosRenyi1959.tendsto_erProb_connected`](Isolated.lean#L688) | if `c log N / N ≤ p_N ≤ 1` for `N` large, with `c > 1`, then `G(N, p_N)` is connected with high probability |

## How the paper uses them

For `β = 0` each community is a graph `G(n/2, α log n / n)`, whose threshold is `α = 2`: the remark
after Theorem 1 ("if `β = 0`, recovery is possible if and only if there are no isolated nodes,
which is known to have a sharp threshold at `α = 2`"), the case `β = 0` of Theorem 2 ("follows
directly from the connectivity threshold phenomenon on Erdős–Rényi graphs"), and the cases `α = 0`
and `β = 0` of Section III.

## Proof

Erdős and Rényi state the threshold for the graph with a given number of edges. The forms here
are for `G(N, p)`, and are proved by the standard arguments, not by theirs:

- below the threshold, the second moment method for the number `X` of isolated vertices:
  `E X = N(1 - p)^{N-1} → ∞`, `E X² = E X + N(N - 1)(1 - p)^{2N-3}`, and
  `P(X > 0) ≥ (E X)² / E X²` (Cauchy-Schwarz);
- above it, the union bound over the sets `T` with `1 ≤ |T| ≤ N/2` and no edge to their
  complement, `P(disconnected) ≤ ∑_{k ≤ N/2} C(N, k)(1 - p)^{k(N - k)}`, each term at most `r^k`
  with `r → 0`.
