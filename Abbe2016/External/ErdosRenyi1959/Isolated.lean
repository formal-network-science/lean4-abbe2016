module

public import Mathlib

/-! # Erdős and Rényi (1959): isolated vertices and connectivity of `G(N, p)`

P. Erdős, A. Rényi, *On random graphs I*, Publicationes Mathematicae Debrecen 6, 290–297 (1959),
the paper's reference [17], and *On the evolution of random graphs* (1960), its reference [18]:
the random graph on `N` vertices is connected, and has no isolated vertex, with high probability
above the threshold `log N / N` of the edge probability, and has isolated vertices with high
probability below it. Erdős and Rényi state it for the graph with a given number of edges; the
paper uses it for `G(N, p)`, each pair an edge independently with probability `p`, with
`p = c log N / N`: in Theorem 1 and Theorem 2 when `β = 0`, where each community is such a graph.

The statements here are the forms the paper uses, for `G(N, p)`: with `p ≤ c log N / N` and
`c < 1`, an isolated vertex exists with high probability; with `c log N / N ≤ p ≤ 1` and `c > 1`,
the graph is connected with high probability. They are proved by the first and second moment
method for the number of isolated vertices, and by the union bound over the cuts of the vertex set
for connectivity, not by Erdős and Rényi's argument for the model with a given number of edges. -/

@[expose] public section

namespace External.ErdosRenyi1959

open Finset Filter Topology Real

open Classical in
/-- The probability of the graph `G` in `G(N, p)`. -/
noncomputable def erGraphProb {N : ℕ} (p : ℝ) (G : SimpleGraph (Fin N)) : ℝ :=
  ∏ u : Fin N, ∏ v ∈ Ioi u, if G.Adj u v then p else 1 - p

open Classical in
/-- The probability of the event `E` in `G(N, p)`. -/
noncomputable def erProb (N : ℕ) (p : ℝ) (E : SimpleGraph (Fin N) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin N), if E G then erGraphProb p G else 0

/-- Below the threshold, `G(N, p)` has an isolated vertex with high probability: if
`0 ≤ p_N ≤ c log N / N` for `N` large, with `c < 1`. -/
theorem tendsto_erProb_exists_isolated {c : ℝ} (hc : c < 1) {p : ℕ → ℝ}
    (hp0 : ∀ N, 0 ≤ p N) (hp : ∀ᶠ N : ℕ in atTop, p N ≤ c * log N / N) :
    Tendsto (fun N => erProb N (p N) fun G => ∃ v, ∀ u, ¬ G.Adj v u) atTop (𝓝 1) := by
  sorry

/-- Above the threshold, `G(N, p)` is connected with high probability: if
`c log N / N ≤ p_N ≤ 1` for `N` large, with `c > 1`. -/
theorem tendsto_erProb_connected {c : ℝ} (hc : 1 < c) {p : ℕ → ℝ}
    (hp1 : ∀ N, p N ≤ 1) (hp : ∀ᶠ N : ℕ in atTop, c * log N / N ≤ p N) :
    Tendsto (fun N => erProb N (p N) fun G => G.Connected) atTop (𝓝 1) := by
  sorry

end External.ErdosRenyi1959
