# The results the paper cites

One directory per source, `Abbe2016/External/<Source>/`, with its declarations in the namespace
`External.<Source>` and a [`README.md`](README.md) that gives the source, the statement, how the paper uses it,
and the argument that proves it. Each result is stated in its source's terms and proved. These
modules import Mathlib, [`Abbe2016/Basic/`](../Basic) and the libraries that this repository requires, never the
paper's library.

| Directory | Result |
| --- | --- |
| [`ErdosRenyi1959/`](ErdosRenyi1959) | the connectivity threshold of `G(N, p)`, and its isolated vertices |
| [`FeigeOfek2005/`](FeigeOfek2005) | the spectral norm of the centred adjacency matrix of a sparse random graph |
| [`MitzenmacherUpfal2005/`](MitzenmacherUpfal2005) | the multiplicative Chernoff bound for binomial variables |
| [`Tropp2012/`](Tropp2012) | the Bernstein inequality, for matrices (the paper's Theorem 5) and for scalars |

A source that another repository of the collection formalizes (lean4-netsci, a hub's library, or the
repository of a paper) is not formalized again: its statement here is proved from that repository's
theorem (lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6).
