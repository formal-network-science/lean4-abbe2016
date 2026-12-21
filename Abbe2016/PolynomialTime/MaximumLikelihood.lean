module

public import Abbe2016.UpperBound.Theorem2
public import Abbe2016.PolynomialTime.Defs
public import Complexity.MinBisection.NPComplete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Maximum likelihood is NP-hard in the worst case

The abstract says that maximum likelihood "is in the worst-case NP-hard", and Section III that it
"amounts to finding a balanced cut (a bisection) of the graph which minimizes the number of edges
across the cut (in the case `a > b`), i.e., the min-bisection problem, which is well-known to be
NP-hard". Minimum bisection is NP-complete by the reduction of Garey, Johnson and Stockmeyer (1976),
proved in the package Complexity (`MinBisection_npComplete`). Here every problem of
NP is reduced to maximum likelihood (`maximumLikelihood_npHard`), so that an estimator that returns
a labelling of largest likelihood for every graph cannot be computed in polynomial time unless every
problem of NP is in P (`NP_subset_P_of_maximumLikelihood`). -/

@[expose] public section

namespace Abbe2016

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM

variable {n : ℕ}

/-- The rows of the adjacency matrix of an instance of minimum bisection whose vertices are
`0, …, n - 1`. -/
def instanceRows (x : MinBisectionInstance) : List (List Bool) :=
  (List.range x.graph.vertices.length).map fun i =>
    (List.range x.graph.vertices.length).map fun j => x.graph.adjBool i j

/-- The edges of an instance that the labelling given by the list `l` cuts, each listed once, from
its vertex labelled `true` to its vertex labelled `false`. -/
def instanceCut (x : MinBisectionInstance) (l : List Bool) : List (ℕ × ℕ) :=
  ((List.range x.graph.vertices.length).flatMap fun i =>
    (List.range x.graph.vertices.length).map fun j => (i, j)).filter fun e =>
      x.graph.adjBool e.1 e.2 && (l.getD e.1 false && !l.getD e.2 false)

theorem computableInPolyTime_instanceRows :
    ComputableInPolyTime instanceRows encMinBisection encRows := by
  unfold instanceRows
  fun_prop

theorem computableInPolyTime_instanceCut_le :
    ComputableInPolyTime (fun e : MinBisectionInstance × List Bool =>
      decide ((instanceCut e.1 e.2).length ≤ e.1.bound)) (encProd encMinBisection encLabels)
      encBool := by
  unfold instanceCut
  fun_prop

/-- For the instance of a graph on `Fin n`, the rows are those of the graph. -/
theorem instanceRows_ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : ℕ) :
    instanceRows (MinBisection.ofSimpleGraph G K) = graphRows G := by
  have hn : (MinBisection.ofSimpleGraph G K).graph.vertices.length = n := by
    simp [MinBisection.ofSimpleGraph]
  unfold instanceRows graphRows
  rw [hn, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, Bool.eq_iff_iff, Graph.adjBool_eq_true_iff,
    MinBisection.ofSimpleGraph_adj_iff]
  simp

/-- For the instance of a graph on `Fin n`, the list of the edges cut by a labelling has the size of
its cut. -/
theorem length_instanceCut_ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : ℕ)
    (τ : Fin n → Bool) :
    (instanceCut (MinBisection.ofSimpleGraph G K) (List.ofFn τ)).length = cutSize G τ := by
  classical
  have hn : (MinBisection.ofSimpleGraph G K).graph.vertices.length = n := by
    simp [MinBisection.ofSimpleGraph]
  have hget : ∀ i : Fin n, (List.ofFn τ).getD i.val false = τ i := by
    intro i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hnd : (instanceCut (MinBisection.ofSimpleGraph G K) (List.ofFn τ)).Nodup :=
    (List.nodup_range.product List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd, cutSize, edgesBetween]
  symm
  refine card_bij (fun x _ => (x.1.val, x.2.val)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product, mem_univ, true_and] at hx
    simp only [instanceCut, hn, List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range, Bool.and_eq_true, Bool.not_eq_true', hget, Graph.adjBool_eq_true_iff,
      MinBisection.ofSimpleGraph_adj_iff]
    exact ⟨⟨x.1, x.1.2, x.2, x.2.2, rfl⟩, hx.2, hx.1.1, hx.1.2⟩
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro e he
    simp only [instanceCut, hn, List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at he
    obtain ⟨⟨i, hi, j, hj, rfl⟩, hadj, h1, h2⟩ := he
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, rfl⟩
    have h1' := hget ⟨i, hi⟩
    have h2' := hget ⟨j, hj⟩
    simp only at h1' h2'
    simp only [mem_filter, mem_product, mem_univ, true_and]
    refine ⟨⟨by rw [← h1', h1], by rw [← h2', h2]⟩, ?_⟩
    exact (MinBisection.ofSimpleGraph_adj_iff K ⟨i, hi⟩ ⟨j, hj⟩).1
      ((Graph.adjBool_eq_true_iff _ _ _).1 hadj)

/-- **Maximum likelihood is NP-hard in the worst case** (`rt:ml-np-hard`, the abstract and
Section III), for all constants `0 < q < p < 1`: every problem `A` of NP reduces to it in polynomial
time. The function `g` takes an instance `a` of `A` to the adjacency matrix of a graph on an even
number of vertices, and `h` decides whether `a ∈ A` from `a` and any balanced labelling of largest
likelihood given that graph, whichever it is. The labellings of largest likelihood are the minimum
bisections, whatever `p` and `q` are. -/
theorem maximumLikelihood_npHard {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ NP enc) :
    ∃ (g : α → List (List Bool)) (h : α × List Bool → Bool),
      ComputableInPolyTime g enc encRows ∧
      ComputableInPolyTime h (encProd enc encLabels) encBool ∧
      ∀ a, ∃ (m : ℕ) (G : SimpleGraph (Fin (2 * m))), g a = graphRows G ∧
        ∀ τ ∈ balancedLabellings (2 * m),
          (∀ τ' ∈ balancedLabellings (2 * m), graphProb p q τ' G ≤ graphProb p q τ G) →
            (a ∈ A ↔ h (a, List.ofFn τ) = true) := by
  classical
  obtain ⟨g, hg, h⟩ := MinBisection_npHard_simpleGraph hA
  refine ⟨fun a => instanceRows (g a), fun e =>
    decide ((instanceCut (g e.1) e.2).length ≤ (g e.1).bound),
    computableInPolyTime_instanceRows.comp hg,
    computableInPolyTime_instanceCut_le.comp
      ((hg.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)),
    fun a => ?_⟩
  obtain ⟨m, G, hG, K, hga, hiff⟩ := h a
  refine ⟨m, G, by simp only [hga, instanceRows_ofSimpleGraph], fun τ hbal hmax => ?_⟩
  have hbound : (g a).bound = K := by rw [hga]; rfl
  rw [hiff, decide_eq_true_eq]
  simp only [hbound]
  rw [hga, length_instanceCut_ofSimpleGraph]
  -- the cut of a labelling is the number of edges between a side and its complement
  have hcut : ∀ S : Finset (Fin (2 * m)),
      #(G.interedges S Sᶜ) = cutSize G fun v => decide (v ∈ S) := by
    intro S
    rw [cutSize, edgesBetween, SimpleGraph.interedges, Rel.interedges]
    congr 1
    ext x
    simp
  constructor
  · rintro ⟨S, hS, hK⟩
    have hSb : (fun v => decide (v ∈ S)) ∈ balancedLabellings (2 * m) := by
      simp [balancedLabellings, hS]
    refine le_trans ?_ ((hcut S).symm.trans_le hK)
    rw [ub_cutSize_eq_edgesIn, ub_cutSize_eq_edgesIn]
    by_contra hlt
    exact absurd (hmax _ hSb)
      (not_le.2 (ub_graphProb_lt_of_cut_lt hq hqp hp hbal hSb G (not_le.1 hlt)))
  · intro hK
    refine ⟨univ.filter fun v => τ v = true, ?_, ?_⟩
    · have := hbal
      simp only [balancedLabellings, mem_filter, mem_univ, true_and] at this
      omega
    · rw [hcut]
      simpa using hK

/-- If an estimator that returns, for every graph with an even number of vertices, a balanced
labelling of largest likelihood is computed in polynomial time, then every problem of NP is
in P. -/
theorem NP_subset_P_of_maximumLikelihood {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (ml : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool)
    (hml : ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))),
      ml (2 * m) G ∈ balancedLabellings (2 * m) ∧
        ∀ τ ∈ balancedLabellings (2 * m), graphProb p q τ G ≤ graphProb p q (ml (2 * m) G) G)
    (hpoly : PolyTimeEstimator ml) {α : Type} (enc : α ↪ List Bool) : NP enc ⊆ P enc := by
  intro A hA
  obtain ⟨f, hf, hfml⟩ := hpoly
  obtain ⟨g, h, hg, hh, hgh⟩ := maximumLikelihood_npHard hq hqp hp hA
  refine mem_P.2 ⟨fun a => h (a, f (g a)),
    hh.comp (ComputableInPolyTime.id'.prod ((polyTime_iff.1 hf).comp hg)), fun a => ?_⟩
  obtain ⟨m, G, hga, hiff⟩ := hgh a
  obtain ⟨hbal, hmax⟩ := hml m G
  simp only [hga, hfml]
  exact hiff _ hbal hmax

end Abbe2016
