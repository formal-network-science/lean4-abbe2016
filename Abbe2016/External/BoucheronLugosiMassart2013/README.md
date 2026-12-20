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

By the moment generating function: Bernstein's bound on the moment generating function of a
centred variable bounded above, and Markov's inequality. Not proved yet.
