# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and decided:
  - to prove the matrix Bernstein inequality that the paper cites, with Lieb's concavity theorem, in
    a package of its own, by Tropp's argument;
  - to prove Theorem 4 with no assumption, including a partial recovery with the guarantee that the
    paper takes from the literature;
  - to state the claims on running times in a model of computation, and to prove them;
  - to formalize the comparison of Section III with the constant `32/3`, since `31/3` is false;
  - to keep the statements as close as possible to the printed ones: Lemma 11 with no margin, though
    its printed proof has a gap, and the bound on `log k!` in its printed form, for `k ≥ 6`.
- Formalization: Claude Code 2.1.353 and 2.1.354, in the VS Code extension, in one session, with
  Claude Opus 5.5 (`claude-opus-5-5`) for the main session and the sub-agents on 2026-12-19, and
  Claude Opus 5.6 (`claude-opus-5-6`) for both on 2026-12-21. Sub-agents with Claude Haiku 5.5
  (`claude-haiku-5-5`) read web pages on 2026-12-19, in the search for earlier formalizations and
  for the sources of Bernstein's inequality.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers checked the
  statements against the TeX source before the proofs (Claude Opus 5.5), and then the proofs against
  the paper's, the packages against their sources, and the report's findings and its account of the
  literature against the TeX source and the works cited (Claude Opus 5.6).

## First formalization (2026-12-19 and 2026-12-21)

How it was made:

- The main session read the TeX source (arXiv 1405.3267v4) and the published article, wrote the
  inventory of the claims and of the results they cite, checked the suspected errors numerically,
  and asked the maintainer the questions above. It wrote the statements of the whole library and the
  Challenge; an independent sub-agent checked them, and its findings were applied before the
  baseline.
- Sub-agents proved the library in parallel, by sections: the tail estimates, the lower bound, the
  upper bound, the semidefinite program, the two-stage algorithm, the claims of Section III, and
  the cited results.
- After a pause of a day and a half, sub-agents proved what was left: Lemma 9, Lemmas 12 and 13,
  Theorem 4, recovery at the threshold, Lemma 11 as printed through the sharp certificate, the
  spectral partition that Theorem 4 needs, and the running times.
- Other sub-agents built the packages. In lean4-matrix-concentration: Lieb's concavity theorem, the
  matrix Laplace transform method with the matrix Bernstein inequality, and the spectral norm of
  sparse random graphs, each by a sub-agent of its own. In lean4-complexity: the NP-completeness of
  minimum bisection and the semidefinite program over the elliptope.
- Independent sub-agents compared the proofs with the paper's and the packages with their sources.
  Their findings were applied: Theorem 2 through Lemma 8, and Theorem 3 through Lemmas 11 to 13 in a
  form with a margin, as in the paper; Eq. (14) as printed; the existence of an efficient partial
  recovery; NP-hardness as a reduction.
- The main session integrated the results, moved the shared lemmas, removed the hypotheses that no
  proof uses, ran the audit of the axioms, the route check and Comparator, and wrote the report and
  the README. Sub-agents searched the literature and checked the report.

Figures, from 2026-12-19 19:27 PST to 2026-12-21 14:57 PST, the commit that completes [`REPORT.md`](REPORT.md). The
work stopped, at the maintainer's request, from 2026-12-19 21:22 PST to 2026-12-21 13:07 PST:

| | 2026-12-19 | 2026-12-21 | Total |
| --- | --- | --- | --- |
| Elapsed time | 1.9 h | 1.9 h | 43.5 h, of which 3.8 h of work |
| Sub-agents launched | 13 | 25 | 38 |
| Most sub-agents at once | 10 | 9 | 10 |
| Working time of the sub-agents, summed | 4.6 h | 5.6 h | 10.2 h |
| Tool calls, sub-agents | 747 | 1,629 | 2,376 |
| Tool calls, main session | 319 | 431 | 750 |
| Tokens, sub-agents | 1.84M output, 3.77M input, 148M cache reads | 1.96M output, 10.00M input, 152M cache reads | 3.80M output, 13.77M input, 300M cache reads |
| Tokens, main session | 0.55M output, 0.92M input, 179M cache reads | 0.48M output, 3.48M input, 69M cache reads | 1.03M output, 4.40M input, 248M cache reads |
| Model calls | Claude Opus 5.5: 986; Claude Haiku 5.5: 17 | Claude Opus 5.6: 1,157 | 2,160 |

The figures include the work on the two packages, the search of the literature and the checks of the
report. They leave out the commits after the one that completes [`REPORT.md`](REPORT.md), which add this file and
the metadata, and the runs of the final checks.

## Merging of repeated code (2026-12-21)

The maintainer asked for the code that the library repeats to be merged, with no change to a statement
of the paper, to `Defs.lean` or to the Challenge.

How it was made:

- The main session searched the library for repeated proofs and for declarations that no result uses,
  and gave one module to each piece of mathematics that several proofs had developed separately: the
  graphs as sets of pairs of vertices (`Basic/GraphPairs`), the binomial variables with their Chernoff
  bound (`Model/Binomial`), the likelihood as a function of the cut (`Model/Likelihood`) and the
  communities as Erdős–Rényi graphs (`Model/Communities`). It merged smaller repeats in the lower
  bound, the semidefinite program, the discussion and the polynomial-time algorithms. The change
  removes 1,251 lines, net.
- A search by type for lemmas that repeat Mathlib or the required libraries stopped at its time limit;
  it found none in the part that it covered.
- The main session ran the build, the audit of the axioms, the route check, the comparison of the
  statements with those before the round, the checks of the documents and Comparator. Another session
  of Claude Code reviewed the result and ran the checks again.

Figures, from 2026-12-21 15:57 PST to 2026-12-21 16:28 PST, when Comparator accepted the result:

| | 2026-12-21 |
| --- | --- |
| Elapsed time | 0.5 h |
| Sub-agents launched | 0 |
| Tool calls, main session | 98 |
| Tokens, main session | 0.12M output, 0.74M input, 11M cache reads |
| Model calls | Claude Opus 5.6: 60 |

The figures leave out the review by the other session and the commit that adds this section.
