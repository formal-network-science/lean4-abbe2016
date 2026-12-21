# The multiplicative Chernoff bound

The proofs of Lemmas 9, 10 and 14 apply "the multiplicative Chernoff bound" without a reference.

## Statement

[`Chernoff.lean`](Chernoff.lean), [`External.MitzenmacherUpfal2005.chernoff_binomial`](Chernoff.lean#L28): for the
binomial distribution `Bin(N, p)`, of mean `μ = N p`, and every `t > 1`,
`P(X ≥ t μ) ≤ (e^{t-1}/t^t)^μ`: the form of M. Mitzenmacher, E. Upfal, *Probability and
Computing*, Cambridge University Press (2005), Theorem 4.4 (1), with `t = 1 + δ`, for sums of
identically distributed Bernoulli variables, which is how the paper uses it.

## How the paper uses it

Lemma 10 (degrees inside `H`), Lemma 9 (the second sum of Eq. (56)) and Lemma 14 (degrees in
`H₁`, in the weaker form `exp(-μ/4)` at `t = 2`).

## Proof

By the moment generating function of the binomial distribution, `(1 - p + p e^s)^N ≤
exp(N p (e^s - 1))`, and Markov's inequality on `e^{s X}`, with the optimal parameter `s = log t`:
the argument of Mitzenmacher and Upfal.
