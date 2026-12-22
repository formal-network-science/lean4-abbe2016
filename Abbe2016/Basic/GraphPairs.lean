module

public import Mathlib

/-! # Graphs on `Fin n` as sets of pairs

A simple graph on `Fin n` is the set of its edges, written as the pairs `(u, v)` with `u < v`
(`SimpleGraph.edgePairs`), and every set of such pairs is the edge set of one graph
(`SimpleGraph.graphOfPairs`). Sums over the graphs are sums over the subsets of
`SimpleGraph.pairs n` (`SimpleGraph.sum_graphs`). When each element `x` of a finite set `A` is
taken independently with probability `w x`, `Finset.subsetWeight w A s` is the probability of the
subset `s`: the weights sum to `1` and factorize over disjoint sets. -/

@[expose] public section

namespace Finset

/-- For disjoint `A` and `B`, the subsets of `A ∪ B` are the unions of a subset of `A` and a
subset of `B`. -/
theorem sum_powerset_union {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {A B : Finset α} (h : Disjoint A B) (f : Finset α → M) :
    ∑ s ∈ (A ∪ B).powerset, f s = ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, f (a ∪ b) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun s => (s ∩ A, s ∩ B)) (fun ab => ab.1 ∪ ab.2) ?_ ?_ ?_ ?_ ?_
  · intro s _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · intro ab hab
    simp only [mem_product, mem_powerset] at hab
    exact mem_powerset.2 (union_subset_union hab.1 hab.2)
  · intro s hs
    rw [mem_powerset] at hs
    change s ∩ A ∪ s ∩ B = s
    rw [← inter_union_distrib_left, inter_eq_left.2 hs]
  · intro ab hab
    simp only [mem_product, mem_powerset] at hab
    obtain ⟨ha, hb⟩ := hab
    refine Prod.ext ?_ ?_
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxA⟩
        · exact hx
        · exact absurd hxA (disjoint_right.1 h (hb hx))
      · intro hx
        exact ⟨Or.inl hx, ha hx⟩
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (disjoint_left.1 h (ha hx))
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hb hx⟩
  · intro s hs
    rw [mem_powerset] at hs
    change f s = f (s ∩ A ∪ s ∩ B)
    rw [← inter_union_distrib_left, inter_eq_left.2 hs]

/-- The weight `∏_{x ∈ s} w x · ∏_{x ∈ A \ s} (1 - w x)` of the subset `s` of `A`: the probability
of `s` when each `x ∈ A` is taken independently with probability `w x`. -/
def subsetWeight {α : Type*} [DecidableEq α] (w : α → ℝ) (A s : Finset α) : ℝ :=
  (∏ x ∈ s, w x) * ∏ x ∈ A \ s, (1 - w x)

/-- The weight depends only on the weights of the elements of the set. -/
theorem subsetWeight_congr {α : Type*} [DecidableEq α] {w w' : α → ℝ} {A s : Finset α}
    (h : ∀ x ∈ A, w x = w' x) (hs : s ⊆ A) : subsetWeight w A s = subsetWeight w' A s := by
  unfold subsetWeight
  congr 1
  · exact prod_congr rfl fun x hx => h x (hs hx)
  · exact prod_congr rfl fun x hx => by rw [h x (mem_sdiff.1 hx).1]

/-- The weights of the subsets of `A` sum to `1`. -/
theorem sum_subsetWeight {α : Type*} [DecidableEq α] (w : α → ℝ) (A : Finset α) :
    ∑ s ∈ A.powerset, subsetWeight w A s = 1 := by
  simp only [subsetWeight]
  rw [← prod_add]
  simp

/-- The weight of a union of subsets of disjoint sets is the product of the weights. -/
theorem subsetWeight_union {α : Type*} [DecidableEq α] (w : α → ℝ) {A B a b : Finset α}
    (h : Disjoint A B) (ha : a ⊆ A) (hb : b ⊆ B) :
    subsetWeight w (A ∪ B) (a ∪ b) = subsetWeight w A a * subsetWeight w B b := by
  simp only [subsetWeight]
  have hab : Disjoint a b := disjoint_of_subset_left ha (disjoint_of_subset_right hb h)
  have hsd : (A ∪ B) \ (a ∪ b) = (A \ a) ∪ (B \ b) := by
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact Or.inl ⟨hx, fun h' => hn (Or.inl h')⟩
      · exact Or.inr ⟨hx, fun h' => hn (Or.inr h')⟩
    · rintro (⟨hx, hn⟩ | ⟨hx, hn⟩)
      · exact ⟨Or.inl hx, fun h' => h'.elim hn fun h'' => disjoint_left.1 h hx (hb h'')⟩
      · exact ⟨Or.inr hx, fun h' => h'.elim (fun h'' => disjoint_left.1 h (ha h'') hx) hn⟩
  have hd : Disjoint (A \ a) (B \ b) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset h)
  rw [prod_union hab, hsd, prod_union hd]
  ring

/-- With a constant weight `r`, the weight of `s ⊆ A` is `r^{|s|} (1 - r)^{|A| - |s|}`. -/
theorem subsetWeight_const {α : Type*} [DecidableEq α] {w : α → ℝ} {r : ℝ} {A s : Finset α}
    (hw : ∀ x ∈ A, w x = r) (hs : s ⊆ A) :
    subsetWeight w A s = r ^ #s * (1 - r) ^ (#A - #s) := by
  simp only [subsetWeight]
  have h1 : ∏ x ∈ s, w x = ∏ _x ∈ s, r := prod_congr rfl fun x hx => hw x (hs hx)
  have h2 : ∏ x ∈ A \ s, (1 - w x) = ∏ _x ∈ A \ s, (1 - r) :=
    prod_congr rfl fun x hx => by rw [hw x (mem_sdiff.1 hx).1]
  rw [h1, h2, prod_const, prod_const, card_sdiff_of_subset hs]

end Finset

namespace SimpleGraph

open Finset

variable {n : ℕ}

/-- The pairs `(u, v)` of vertices with `u < v`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := {x | x.1 < x.2}

@[simp] theorem mem_pairs {x : Fin n × Fin n} : x ∈ pairs n ↔ x.1 < x.2 := by
  simp [pairs]

open Classical in
/-- The edges of `G`, as the pairs `(u, v)` with `u < v`. -/
noncomputable def edgePairs (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  {x ∈ pairs n | G.Adj x.1 x.2}

/-- The graph whose edges are the pairs of `s`. -/
def graphOfPairs (s : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ s

theorem mem_edgePairs {G : SimpleGraph (Fin n)} {x : Fin n × Fin n} :
    x ∈ edgePairs G ↔ x.1 < x.2 ∧ G.Adj x.1 x.2 := by
  classical
  simp [edgePairs]

theorem edgePairs_subset (G : SimpleGraph (Fin n)) : edgePairs G ⊆ pairs n := by
  intro x hx
  rw [mem_edgePairs] at hx
  simpa using hx.1

theorem graphOfPairs_edgePairs (G : SimpleGraph (Fin n)) : graphOfPairs (edgePairs G) = G := by
  ext u v
  simp only [graphOfPairs, SimpleGraph.fromRel_adj, mem_edgePairs]
  constructor
  · rintro ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨G.ne_of_adj h, ?_⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hlt, h.symm⟩

theorem edgePairs_graphOfPairs {s : Finset (Fin n × Fin n)} (hs : s ⊆ pairs n) :
    edgePairs (graphOfPairs s) = s := by
  ext ⟨u, v⟩
  simp only [mem_edgePairs, graphOfPairs, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, -, (h | h)⟩
    · exact h
    · have := mem_pairs.1 (hs h)
      exact absurd (lt_trans huv this) (lt_irrefl _)
  · intro h
    have huv : u < v := mem_pairs.1 (hs h)
    exact ⟨huv, huv.ne, Or.inl h⟩

/-- Sums over the graphs on `Fin n` are sums over the subsets of `pairs n`. -/
theorem sum_graphs {M : Type*} [AddCommMonoid M] (F : SimpleGraph (Fin n) → M) :
    ∑ G, F G = ∑ s ∈ (pairs n).powerset, F (graphOfPairs s) := by
  refine Finset.sum_nbij' (fun G => edgePairs G) graphOfPairs ?_ ?_ ?_ ?_ ?_
  · intro G _
    simpa using edgePairs_subset G
  · intro s _
    simp
  · intro G _
    exact graphOfPairs_edgePairs G
  · intro s hs
    exact edgePairs_graphOfPairs (mem_powerset.1 hs)
  · intro G _
    rw [graphOfPairs_edgePairs]

/-- A product over `u < v` is a product over `pairs n`. -/
theorem prod_Ioi_eq_prod_pairs {M : Type*} [CommMonoid M] (g : Fin n × Fin n → M) :
    ∏ u : Fin n, ∏ v ∈ Ioi u, g (u, v) = ∏ x ∈ pairs n, g x := by
  classical
  rw [pairs, prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← filter_lt_eq_Ioi, prod_filter]

/-- In the graph of a set `s` of pairs, the pair `x` is an edge exactly when `x ∈ s`. -/
theorem graphOfPairs_adj_iff_mem {s : Finset (Fin n × Fin n)} (hs : s ⊆ pairs n)
    {x : Fin n × Fin n} (hx : x ∈ pairs n) : (graphOfPairs s).Adj x.1 x.2 ↔ x ∈ s := by
  have := congrArg (x ∈ ·) (edgePairs_graphOfPairs hs)
  simp only [mem_edgePairs, eq_iff_iff] at this
  rw [← this]
  exact ⟨fun h => ⟨mem_pairs.1 hx, h⟩, fun h => h.2⟩

open Classical in
/-- The pairs `u < v` with one vertex in `U` and the other in `V`. -/
noncomputable def pairsBetween (U V : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairs n).filter fun x => (x.1 ∈ U ∧ x.2 ∈ V) ∨ (x.1 ∈ V ∧ x.2 ∈ U)

theorem pairsBetween_subset (U V : Finset (Fin n)) : pairsBetween U V ⊆ pairs n := by
  classical
  exact filter_subset _ _

theorem mem_pairsBetween {U V : Finset (Fin n)} {x : Fin n × Fin n} :
    x ∈ pairsBetween U V ↔ x.1 < x.2 ∧ ((x.1 ∈ U ∧ x.2 ∈ V) ∨ (x.1 ∈ V ∧ x.2 ∈ U)) := by
  classical
  simp [pairsBetween]

/-- Two graphs that agree on the pairs between `U` and `V` have the same edges between `U` and
`V`. -/
theorem adj_iff_of_agree {U V : Finset (Fin n)} {G G' : SimpleGraph (Fin n)}
    (h : ∀ x ∈ pairsBetween U V, (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) {u v : Fin n}
    (hu : u ∈ U) (hv : v ∈ V) : G.Adj u v ↔ G'.Adj u v := by
  classical
  rcases lt_trichotomy u v with huv | rfl | huv
  · exact h (u, v) (mem_filter.2 ⟨mem_pairs.2 huv, Or.inl ⟨hu, hv⟩⟩)
  · simp
  · rw [G.adj_comm, G'.adj_comm]
    exact h (v, u) (mem_filter.2 ⟨mem_pairs.2 huv, Or.inr ⟨hv, hu⟩⟩)

end SimpleGraph
