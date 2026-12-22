module

public import Abbe2016.Basic.GraphPairs
public import Abbe2016.Defs

/-! # The edges of the model are independent

The probability of a graph in the model is the product, over the pairs `u < v` of vertices, of the
probability of the pair's state (`graphProb_eq_prod_pairs`): the edges are independent. A graph is
the set of its pairs (`SimpleGraph.edgePairs`, `SimpleGraph.graphOfPairs`), and the probability of
the graph of a set of pairs is the weight of that set (`graphProb_graphOfPairs`). This is the
infrastructure of every probability computation of the library. -/

@[expose] public section

namespace Abbe2016

open Finset

export SimpleGraph (pairs mem_pairs edgePairs mem_edgePairs edgePairs_subset graphOfPairs
  graphOfPairs_edgePairs edgePairs_graphOfPairs graphOfPairs_adj_iff_mem sum_graphs
  prod_Ioi_eq_prod_pairs pairsBetween pairsBetween_subset mem_pairsBetween adj_iff_of_agree)

variable {n : ℕ}

/-- The probability that a pair is an edge: `p` inside a community of `σ`, `q` across. -/
def pairWeight (p q : ℝ) (σ : Fin n → Bool) (x : Fin n × Fin n) : ℝ :=
  if σ x.1 = σ x.2 then p else q

/-- The probability of a graph is the product over the pairs of the probability of each pair's
state: the edges are independent. -/
theorem graphProb_eq_prod_pairs (p q : ℝ) (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    graphProb p q σ G =
      ∏ x ∈ pairs n, if x ∈ edgePairs G then pairWeight p q σ x else 1 - pairWeight p q σ x := by
  classical
  rw [graphProb, ← prod_Ioi_eq_prod_pairs]
  refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v hv => ?_
  have huv : u < v := mem_Ioi.1 hv
  simp only [mem_edgePairs, huv, true_and, pairWeight]
  split_ifs <;> rfl

/-- The probability of the graph with edge set `s ⊆ pairs n`. -/
theorem graphProb_graphOfPairs (p q : ℝ) (σ : Fin n → Bool) {s : Finset (Fin n × Fin n)}
    (hs : s ⊆ pairs n) :
    graphProb p q σ (graphOfPairs s) =
      (∏ x ∈ s, pairWeight p q σ x) * ∏ x ∈ pairs n \ s, (1 - pairWeight p q σ x) := by
  classical
  rw [graphProb_eq_prod_pairs, edgePairs_graphOfPairs hs, prod_ite]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext x
    simp [mem_sdiff]

end Abbe2016
