# Bernstein's inequality

The proofs of Lemmas 8 and 9 apply "Bernstein's inequality" without a reference.

## Statement

[`Bernstein.lean`](Bernstein.lean), `External.BoucheronLugosiMassart2013.bernstein`: for
independent centred real random variables `X_1, …, X_N` with `X_i ≤ b` almost surely and
`∑ E X_i² ≤ v`, and every `t ≥ 0`, `P(∑ X_i ≥ t) ≤ exp(-(t²/2)/(v + b t/3))`: the form of
S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
Independence*, Oxford University Press (2013), Corollary 2.11.

## How the paper uses it

Eqs. (50)-(51), (53) and (54) of the proof of Lemma 8, and Eq. (59) of the proof of Lemma 9,
for sums of centred Bernoulli variables, bounded by `1 + O(log n / n)`.

## Proof

By Chernoff's method: Bernstein's bound on the moment generating function of a centred variable
bounded above by `b`, `E e^{s X} ≤ exp(s² E X² / (2(1 - s b/3)))` for `0 ≤ s < 3/b` (from
`(1 - x/3) e^x ≤ 1 + 2x/3 + x²/6`), the product of the moment generating functions of independent
variables, and Markov's inequality, at `s = t/(v + b t/3)` (at `s = 3/(2b)` when `v = 0`).
