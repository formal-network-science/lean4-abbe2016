# Feige and Ofek (2005): the spectral norm of a sparse random graph

**Source.** U. Feige, E. Ofek, *Spectral techniques applied to sparse random graphs*, Random
Structures & Algorithms 27(2), 251–275 (2005), [doi:10.1002/rsa.20089](https://doi.org/10.1002/rsa.20089),
in the form, for edges of different probabilities and vertices of bounded degree, of P. Chin, A.
Rao, V. Vu, *Stochastic block model and community detection in sparse graphs: a spectral algorithm
with optimal rate of recovery*, COLT 2015, [arXiv:1501.05021](https://arxiv.org/abs/1501.05021).

**Statement.** [`External.FeigeOfek2005.opNorm_restrict_sub_le`](SpectralNorm.lean).

**Use.** The paper does not cite it. It bounds the spectral norm `‖A - E A‖` of the centred
adjacency matrix in the sharp dual certificate ([`Abbe2016.sharp_certificate`](../../SDP/SharpCertificate.lean#L534)), which proves Lemma 11
when `f(α, β) > 1`, and the partial recovery algorithm of Section VII-B uses it for the spectral
partition of the first graph.

**Proof.** From [`MatrixConcentration.feigeOfek`](https://github.com/vltanh/lean4-matrix-concentration/blob/326ccec7e22c8b278f4eaee97e312186c46898fb/MatrixConcentration/FeigeOfek/Theorem.lean#L163) of
[lean4-matrix-concentration](https://github.com/vltanh/lean4-matrix-concentration), by the argument
of Feige and Ofek as Chin, Rao and Vu give it (their Appendices A and D): the spectral norm is
bounded on a net of the unit ball, the light couples by an exponential moment, and the heavy couples
by the discrepancy property.
