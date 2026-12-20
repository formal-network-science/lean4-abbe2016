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

/-! ### Graphs on `Fin N` as sets of pairs

A graph on `Fin N` is the set of its edges, written as the pairs `(u, v)` with `u < v`, and every
set of such pairs is the edge set of one graph. The probability of a graph is the product over the
pairs of the probability of each pair's state, so that a sum over the graphs of a product over the
pairs factorizes (`sum_prod_pairs`). -/

variable {N : ℕ}

/-- The pairs `(u, v)` of vertices with `u < v`. -/
private def pairs (N : ℕ) : Finset (Fin N × Fin N) := {x | x.1 < x.2}

private theorem mem_pairs {x : Fin N × Fin N} : x ∈ pairs N ↔ x.1 < x.2 := by
  simp [pairs]

open Classical in
/-- The edges of `G`, as the pairs `(u, v)` with `u < v`. -/
private noncomputable def edgePairs (G : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  {x ∈ pairs N | G.Adj x.1 x.2}

/-- The graph whose edges are the pairs of `s`. -/
private def graphOfPairs (s : Finset (Fin N × Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ s

private theorem mem_edgePairs {G : SimpleGraph (Fin N)} {x : Fin N × Fin N} :
    x ∈ edgePairs G ↔ x.1 < x.2 ∧ G.Adj x.1 x.2 := by
  classical
  simp [edgePairs, mem_pairs]

private theorem graphOfPairs_edgePairs (G : SimpleGraph (Fin N)) :
    graphOfPairs (edgePairs G) = G := by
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

private theorem edgePairs_graphOfPairs {s : Finset (Fin N × Fin N)} (hs : s ⊆ pairs N) :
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

/-- Sums over the graphs on `Fin N` are sums over the subsets of `pairs N`. -/
private theorem sum_graphs {M : Type*} [AddCommMonoid M] (F : SimpleGraph (Fin N) → M) :
    ∑ G, F G = ∑ s ∈ (pairs N).powerset, F (graphOfPairs s) := by
  refine Finset.sum_nbij' (fun G => edgePairs G) graphOfPairs ?_ ?_ ?_ ?_ ?_
  · intro G _
    rw [mem_powerset]
    intro x hx
    rw [mem_edgePairs] at hx
    exact mem_pairs.2 hx.1
  · intro s _
    simp
  · intro G _
    exact graphOfPairs_edgePairs G
  · intro s hs
    exact edgePairs_graphOfPairs (mem_powerset.1 hs)
  · intro G _
    rw [graphOfPairs_edgePairs]

/-- A product over `u < v` is a product over `pairs N`. -/
private theorem prod_Ioi_eq_prod_pairs {M : Type*} [CommMonoid M] (g : Fin N × Fin N → M) :
    ∏ u : Fin N, ∏ v ∈ Ioi u, g (u, v) = ∏ x ∈ pairs N, g x := by
  classical
  rw [pairs, prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← filter_lt_eq_Ioi, prod_filter]

open Classical in
/-- A sum over the graphs of a product over the pairs of a factor that depends on the pair and on
its state factorizes: the edges of `G(N, p)` are independent. -/
private theorem sum_prod_pairs (a b : Fin N × Fin N → ℝ) :
    ∑ G : SimpleGraph (Fin N), ∏ x ∈ pairs N, (if G.Adj x.1 x.2 then a x else b x) =
      ∏ x ∈ pairs N, (a x + b x) := by
  rw [sum_graphs, prod_add]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_powerset] at hs
  have hadj : ∀ x ∈ pairs N, ((graphOfPairs s).Adj x.1 x.2 ↔ x ∈ s) := by
    intro x hx
    rw [← mem_edgePairs.trans (and_iff_right (mem_pairs.1 hx)), edgePairs_graphOfPairs hs]
  rw [prod_congr rfl fun x hx => if_congr (hadj x hx) rfl rfl, prod_ite, filter_mem_eq_inter,
    filter_notMem_eq_sdiff, inter_eq_right.2 hs]

open Classical in
private theorem erGraphProb_eq_prod_pairs (p : ℝ) (G : SimpleGraph (Fin N)) :
    erGraphProb p G = ∏ x ∈ pairs N, if G.Adj x.1 x.2 then p else 1 - p := by
  rw [erGraphProb, ← prod_Ioi_eq_prod_pairs (fun x => if G.Adj x.1 x.2 then p else 1 - p)]

private theorem erGraphProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : SimpleGraph (Fin N)) :
    0 ≤ erGraphProb p G := by
  rw [erGraphProb_eq_prod_pairs]
  refine prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

/-- The probabilities of the graphs sum to `1`. -/
private theorem sum_erGraphProb (p : ℝ) : ∑ G : SimpleGraph (Fin N), erGraphProb p G = 1 := by
  simp_rw [erGraphProb_eq_prod_pairs]
  rw [sum_prod_pairs]
  simp

/-- The probability of an event `E` is the sum of `f` over the graphs, for `f` that is the
probability of the graph on `E` and `0` off `E`. -/
private theorem erProb_eq_sum_of {p : ℝ} {E : SimpleGraph (Fin N) → Prop}
    (f : SimpleGraph (Fin N) → ℝ) (h1 : ∀ G, E G → f G = erGraphProb p G)
    (h0 : ∀ G, ¬ E G → f G = 0) :
    erProb N p E = ∑ G, f G := by
  rw [erProb]
  refine sum_congr rfl fun G _ => ?_
  split_ifs with h
  · exact (h1 G h).symm
  · exact (h0 G h).symm

open Classical in
/-- The probability that no pair of `S ⊆ pairs N` is an edge is `(1 - p)^{|S|}`. -/
private theorem erProb_forall_not_adj (p : ℝ) {S : Finset (Fin N × Fin N)} (hS : S ⊆ pairs N) :
    erProb N p (fun G => ∀ x ∈ S, ¬ G.Adj x.1 x.2) = (1 - p) ^ #S := by
  rw [erProb_eq_sum_of
    (fun G => ∏ x ∈ pairs N, if G.Adj x.1 x.2 then (if x ∈ S then 0 else p) else 1 - p)
    (fun G h => ?_) (fun G h => ?_), sum_prod_pairs]
  rotate_left
  · rw [erGraphProb_eq_prod_pairs]
    refine prod_congr rfl fun x _ => ?_
    by_cases hadj : G.Adj x.1 x.2
    · have hxS : x ∉ S := fun hxS => h x hxS hadj
      simp [hadj, hxS]
    · simp [hadj]
  · push Not at h
    obtain ⟨x, hxS, hadj⟩ := h
    exact prod_eq_zero (hS hxS) (by simp [hadj, hxS])
  have e : ∀ x ∈ pairs N, ((if x ∈ S then 0 else p) + (1 - p)) = if x ∈ S then 1 - p else 1 := by
    intro x _
    split_ifs <;> ring
  rw [prod_congr rfl e, prod_ite_mem, inter_eq_right.2 hS, prod_const]

/-! ### Probabilities of events -/

private theorem erProb_congr (N : ℕ) (p : ℝ) {E F : SimpleGraph (Fin N) → Prop}
    (h : ∀ G, E G ↔ F G) : erProb N p E = erProb N p F := by
  have : E = F := funext fun G => propext (h G)
  rw [this]

private theorem erProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : SimpleGraph (Fin N) → Prop) :
    0 ≤ erProb N p E := by
  rw [erProb]
  refine sum_nonneg fun G _ => ?_
  split_ifs
  · exact erGraphProb_nonneg hp0 hp1 G
  · exact le_rfl

/-- The probabilities of an event and of its complement sum to `1`. -/
private theorem erProb_add_erProb_not (p : ℝ) (E : SimpleGraph (Fin N) → Prop) :
    erProb N p E + erProb N p (fun G => ¬ E G) = 1 := by
  rw [erProb, erProb, ← sum_add_distrib, ← sum_erGraphProb p]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : E G
  · rw [ite_eq_left h, ite_eq_right (not_not_intro h), add_zero]
  · rw [ite_eq_right h, ite_eq_left h, zero_add]

private theorem erProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : SimpleGraph (Fin N) → Prop) : erProb N p E ≤ 1 := by
  have := erProb_add_erProb_not (N := N) p E
  have := erProb_nonneg hp0 hp1 fun G => ¬ E G
  linarith

/-- The union bound. -/
private theorem erProb_exists_le {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset ι)
    (E : ι → SimpleGraph (Fin N) → Prop) :
    erProb N p (fun G => ∃ i ∈ s, E i G) ≤ ∑ i ∈ s, erProb N p (E i) := by
  classical
  simp only [erProb]
  rw [sum_comm]
  refine sum_le_sum fun G _ => ?_
  split_ifs with h
  · obtain ⟨i, hi, hE⟩ := h
    calc erGraphProb p G = if E i G then erGraphProb p G else 0 := by rw [ite_eq_left hE]
      _ ≤ ∑ j ∈ s, if E j G then erGraphProb p G else 0 :=
        single_le_sum (f := fun j => if E j G then erGraphProb p G else 0)
          (fun j _ => by split_ifs; exacts [erGraphProb_nonneg hp0 hp1 G, le_rfl]) hi
  · exact sum_nonneg fun j _ => by split_ifs; exacts [erGraphProb_nonneg hp0 hp1 G, le_rfl]

open Classical in
/-- The indicator of a proposition. -/
private noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

private theorem erProb_eq_sum_mul_ind (p : ℝ) (E : SimpleGraph (Fin N) → Prop) :
    erProb N p E = ∑ G, erGraphProb p G * ind (E G) :=
  erProb_eq_sum_of _ (fun G h => by rw [ind, ite_eq_left h, mul_one])
    (fun G h => by rw [ind, ite_eq_right h, mul_zero])

/-! ### Isolated vertices -/

/-- The pairs that contain the vertex `v`. -/
private def star (v : Fin N) : Finset (Fin N × Fin N) := {x ∈ pairs N | x.1 = v ∨ x.2 = v}

private theorem star_subset (v : Fin N) : star v ⊆ pairs N := filter_subset _ _

/-- The vertex `v` is isolated if and only if no pair that contains it is an edge. -/
private theorem isolated_iff (G : SimpleGraph (Fin N)) (v : Fin N) :
    (∀ u, ¬ G.Adj v u) ↔ ∀ x ∈ star v, ¬ G.Adj x.1 x.2 := by
  constructor
  · intro h x hx
    rcases (mem_filter.1 hx).2 with h1 | h2
    · rw [h1]; exact h x.2
    · rw [h2]; exact fun hadj => h x.1 hadj.symm
  · intro h u hadj
    rcases lt_trichotomy v u with hvu | rfl | huv
    · exact h (v, u) (mem_filter.2 ⟨mem_pairs.2 hvu, Or.inl rfl⟩) hadj
    · exact G.loopless.irrefl _ hadj
    · exact h (u, v) (mem_filter.2 ⟨mem_pairs.2 huv, Or.inr rfl⟩) hadj.symm

/-- `N - 1` pairs contain a given vertex. -/
private theorem card_star (v : Fin N) : #(star v) = N - 1 := by
  have h : #(univ.erase v) = N - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [← h]
  refine card_nbij' (fun x => if x.1 = v then x.2 else x.1)
    (fun w => if v < w then (v, w) else (w, v)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    simp only [star, coe_filter, Set.mem_ofPred_eq, mem_pairs] at hx
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    split_ifs with h1
    · rintro rfl; exact absurd (h1 ▸ hx.1) (lt_irrefl _)
    · rcases hx.2 with h2 | h2
      · exact absurd h2 h1
      · rintro rfl; exact absurd (h2 ▸ hx.1) (lt_irrefl _)
  · intro w hw
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hw
    simp only [star, coe_filter, Set.mem_ofPred_eq, mem_pairs]
    split_ifs with h1
    · exact ⟨h1, Or.inl rfl⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 h1) hw, Or.inr rfl⟩
  · rintro ⟨a, b⟩ hx
    simp only [star, coe_filter, Set.mem_ofPred_eq, mem_pairs] at hx
    simp only
    by_cases h1 : a = v
    · subst h1
      simp [hx.1]
    · have h2 : b = v := hx.2.resolve_left h1
      subst h2
      simp [h1, not_lt.2 hx.1.le]
  · intro w hw
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hw
    simp only
    by_cases h1 : v < w
    · simp [h1]
    · simp [h1, hw]

/-- Two distinct vertices `u`, `v` share one pair, `(min u v, max u v)`, so that `2N - 3` pairs
contain one of them. -/
private theorem card_star_union {u v : Fin N} (huv : u ≠ v) : #(star u ∪ star v) = 2 * N - 3 := by
  have hinter : #(star u ∩ star v) = 1 := by
    rw [card_eq_one]
    refine ⟨if u < v then (u, v) else (v, u), ?_⟩
    ext ⟨a, b⟩
    simp only [star, mem_inter, mem_filter, mem_pairs, mem_singleton]
    have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    split_ifs with h
    · simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, h1⟩, -, h2⟩
        rw [Fin.lt_def] at h hab
        rw [Fin.ext_iff, Fin.ext_iff] at h1 h2 ⊢
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨h, Or.inl rfl⟩, h, Or.inr rfl⟩
    · simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, h1⟩, -, h2⟩
        rw [Fin.lt_def] at h hab
        rw [Fin.ext_iff, Fin.ext_iff] at h1 h2 ⊢
        omega
      · rintro ⟨rfl, rfl⟩
        have hvu : a < b := lt_of_le_of_ne (not_lt.1 h) (Ne.symm huv)
        exact ⟨⟨hvu, Or.inr rfl⟩, hvu, Or.inl rfl⟩
  have h := card_union_add_card_inter (star u) (star v)
  rw [hinter, card_star, card_star] at h
  have hN : 2 ≤ N := by
    have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have := u.isLt
    have := v.isLt
    omega
  omega

/-- A vertex is isolated with probability `(1 - p)^{N - 1}`. -/
private theorem erProb_isolated (p : ℝ) (v : Fin N) :
    erProb N p (fun G => ∀ u, ¬ G.Adj v u) = (1 - p) ^ (N - 1) := by
  rw [erProb_congr N p (fun G => isolated_iff G v), erProb_forall_not_adj p (star_subset v),
    card_star]

/-- Two distinct vertices are both isolated with probability `(1 - p)^{2N - 3}`. -/
private theorem erProb_isolated_two (p : ℝ) {u v : Fin N} (huv : u ≠ v) :
    erProb N p (fun G => (∀ w, ¬ G.Adj u w) ∧ ∀ w, ¬ G.Adj v w) = (1 - p) ^ (2 * N - 3) := by
  have h : ∀ G : SimpleGraph (Fin N), ((∀ w, ¬ G.Adj u w) ∧ ∀ w, ¬ G.Adj v w) ↔
      ∀ x ∈ star u ∪ star v, ¬ G.Adj x.1 x.2 := by
    intro G
    rw [forall_mem_union, isolated_iff, isolated_iff]
  rw [erProb_congr N p h, erProb_forall_not_adj p (union_subset (star_subset u) (star_subset v)),
    card_star_union huv]

/-- The second moment method for the number `X` of isolated vertices: `E X = N (1 - p)^{N - 1}`,
`E X² = E X + N (N - 1) (1 - p)^{2N - 3}`, and `(E X)² ≤ E X² P(X > 0)` by the Cauchy-Schwarz
inequality. -/
private theorem sq_le_mul_erProb_exists_isolated {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((N : ℝ) * (1 - p) ^ (N - 1)) ^ 2 ≤
      ((N : ℝ) * (1 - p) ^ (N - 1) + N * (N - 1 : ℕ) * (1 - p) ^ (2 * N - 3)) *
        erProb N p (fun G => ∃ v, ∀ u, ¬ G.Adj v u) := by
  set w := fun G : SimpleGraph (Fin N) => erGraphProb p G with hw
  set X := fun G : SimpleGraph (Fin N) => ∑ v, ind (∀ u, ¬ G.Adj v u) with hX
  -- the first moment
  have hEX : ∑ G, w G * X G = N * (1 - p) ^ (N - 1) := by
    simp only [hw, hX, mul_sum]
    rw [sum_comm]
    simp_rw [← erProb_eq_sum_mul_ind, erProb_isolated]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the second moment
  have hEX2 : ∑ G, w G * X G ^ 2 =
      N * (1 - p) ^ (N - 1) + N * (N - 1 : ℕ) * (1 - p) ^ (2 * N - 3) := by
    have e : ∀ G, w G * X G ^ 2 =
        ∑ u, ∑ v, erGraphProb p G * ind ((∀ x, ¬ G.Adj u x) ∧ ∀ x, ¬ G.Adj v x) := by
      intro G
      simp only [hw, hX]
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      simp only [ind]
      split_ifs <;> simp_all
    simp_rw [e]
    rw [sum_comm]
    have e2 : ∀ u : Fin N, ∑ G, ∑ v, erGraphProb p G *
        ind ((∀ x, ¬ G.Adj u x) ∧ ∀ x, ¬ G.Adj v x) =
          (1 - p) ^ (N - 1) + (N - 1 : ℕ) * (1 - p) ^ (2 * N - 3) := by
      intro u
      rw [sum_comm]
      simp_rw [← erProb_eq_sum_mul_ind]
      rw [← add_sum_erase _ _ (mem_univ u)]
      have h1 : erProb N p (fun G => (∀ x, ¬ G.Adj u x) ∧ ∀ x, ¬ G.Adj u x) =
          (1 - p) ^ (N - 1) := by
        rw [erProb_congr N p (fun G => and_self_iff), erProb_isolated]
      rw [h1, sum_congr rfl fun v hv => erProb_isolated_two p (Ne.symm (ne_of_mem_erase hv)),
        sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_congr rfl fun u _ => e2 u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the Cauchy-Schwarz inequality
  have hCS : (∑ G, w G * X G) ^ 2 ≤
      (∑ G, w G * X G ^ 2) *
        ∑ G : SimpleGraph (Fin N), erGraphProb p G * ind (∃ v, ∀ u, ¬ G.Adj v u) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun G _ => ?_) (fun G _ => ?_)
      (fun G _ => le_of_eq ?_)
    · exact mul_nonneg (erGraphProb_nonneg hp0 hp1 G) (sq_nonneg _)
    · refine mul_nonneg (erGraphProb_nonneg hp0 hp1 G) ?_
      unfold ind
      split_ifs <;> norm_num
    · by_cases h : ∃ v, ∀ u, ¬ G.Adj v u
      · rw [ind, ite_eq_left h]
        ring
      · have hX0 : X G = 0 := by
          refine sum_eq_zero fun v _ => ?_
          rw [ind, ite_eq_right]
          intro hv
          exact h ⟨v, hv⟩
        rw [hX0]
        ring
  rw [← erProb_eq_sum_mul_ind, hEX, hEX2] at hCS
  exact hCS

/-- The lower bound `P(X > 0) ≥ (E X)² / E X² ≥ 1 / (1 / E X + 1 / (1 - p))` of the second moment
method, for `N ≥ 2` and `0 ≤ p < 1`. -/
private theorem erProb_exists_isolated_ge {p : ℝ} (hN : 2 ≤ N) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 / (1 / ((N : ℝ) * (1 - p) ^ (N - 1)) + 1 / (1 - p)) ≤
      erProb N p (fun G => ∃ v, ∀ u, ¬ G.Adj v u) := by
  have h := sq_le_mul_erProb_exists_isolated (N := N) hp0 hp1.le
  set a := (N : ℝ) * (1 - p) ^ (N - 1) with ha_def
  set B := (N : ℝ) * (N - 1 : ℕ) * (1 - p) ^ (2 * N - 3) with hB_def
  set P := erProb N p (fun G => ∃ v, ∀ u, ¬ G.Adj v u)
  have hq : 0 < 1 - p := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha : 0 < a := by positivity
  have hB0 : 0 ≤ B := by positivity
  -- `B ≤ a² / (1 - p)`
  have hB : B * (1 - p) ≤ a ^ 2 := by
    have e1 : (1 - p) ^ (2 * N - 3) * (1 - p) = ((1 - p) ^ (N - 1)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]
      congr 1
      omega
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    calc B * (1 - p) = N * (N - 1 : ℕ) * ((1 - p) ^ (N - 1)) ^ 2 := by
          rw [hB_def, ← e1]; ring
      _ ≤ N * N * ((1 - p) ^ (N - 1)) ^ 2 := by gcongr
      _ = a ^ 2 := by rw [ha_def]; ring
  have hB' : B ≤ a ^ 2 / (1 - p) := by
    rw [le_div_iff₀ hq]
    exact hB
  have hP : a ^ 2 / (a + B) ≤ P := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc 1 / (1 / a + 1 / (1 - p)) = a ^ 2 / (a + a ^ 2 / (1 - p)) := by
        field_simp
    _ ≤ a ^ 2 / (a + B) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
    _ ≤ P := hP

/-! ### Connectivity -/

private theorem erProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E F : SimpleGraph (Fin N) → Prop} (h : ∀ G, E G → F G) : erProb N p E ≤ erProb N p F := by
  rw [erProb, erProb]
  refine sum_le_sum fun G _ => ?_
  by_cases hE : E G
  · rw [ite_eq_left hE, ite_eq_left (h G hE)]
  · rw [ite_eq_right hE]
    split_ifs
    · exact erGraphProb_nonneg hp0 hp1 G
    · exact le_rfl

/-- The pairs with one end in `T` and the other outside `T`. -/
private def cut (T : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  {x ∈ pairs N | ¬ (x.1 ∈ T ↔ x.2 ∈ T)}

private theorem cut_subset (T : Finset (Fin N)) : cut T ⊆ pairs N := filter_subset _ _

/-- At least `|T| (N - |T|)` pairs have one end in `T` and the other outside: `(a, b) ↦` the pair
`{a, b}` is injective on `T × Tᶜ`. -/
private theorem card_cut_ge (T : Finset (Fin N)) : #T * (N - #T) ≤ #(cut T) := by
  have hc : #(T ×ˢ Tᶜ) = #T * (N - #T) := by
    rw [card_product, card_compl, Fintype.card_fin]
  rw [← hc]
  refine card_le_card_of_injOn (fun y => if y.1 < y.2 then y else y.swap) ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at h
    have hab : a ≠ b := fun e => h.2 (e ▸ h.1)
    simp only [mem_coe, cut, mem_filter, mem_pairs]
    split_ifs with hlt
    · exact ⟨hlt, by simp [h.1, h.2]⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab), by simp [h.1, h.2]⟩
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at h h'
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact e
    · simp only [Prod.swap, Prod.mk.injEq] at e
      exact absurd (e.1 ▸ h.1) h'.2
    · simp only [Prod.swap, Prod.mk.injEq] at e
      exact absurd (e.1 ▸ h'.1) h.2
    · simp only [Prod.swap, Prod.mk.injEq] at e
      rw [e.1, e.2]

/-- A graph on `N ≥ 1` vertices that is not connected has a set `T` of vertices with
`1 ≤ |T| ≤ N/2` and no edge between `T` and its complement: the component of a vertex, or its
complement. -/
private theorem exists_cut_of_not_connected (hN : 1 ≤ N) {G : SimpleGraph (Fin N)}
    (h : ¬ G.Connected) :
    ∃ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => 1 ≤ #T ∧ 2 * #T ≤ N),
      ∀ x ∈ cut T, ¬ G.Adj x.1 x.2 := by
  classical
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpre : ¬ G.Preconnected := fun hp => h ⟨hp⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hpre
  obtain ⟨u, v, huv⟩ := hpre
  set S : Finset (Fin N) := univ.filter (fun w => G.Reachable u w) with hS
  have hu : u ∈ S := by simp [hS]
  have hv : v ∉ S := by simp [hS, huv]
  have hclosed : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    simp only [hS, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
  have hnoedge : ∀ T : Finset (Fin N), (∀ a b, G.Adj a b → (a ∈ T ↔ b ∈ T)) →
      ∀ x ∈ cut T, ¬ G.Adj x.1 x.2 := by
    intro T hT x hx hadj
    exact (mem_filter.1 hx).2 (hT _ _ hadj)
  have hSN : #S ≤ N := by
    have := card_le_univ S
    rwa [Fintype.card_fin] at this
  by_cases h2 : 2 * #S ≤ N
  · refine ⟨S, ?_, hnoedge S hclosed⟩
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨card_pos.2 ⟨u, hu⟩, h2⟩
  · refine ⟨Sᶜ, ?_, hnoedge Sᶜ fun a b hab => ?_⟩
    · simp only [mem_filter, mem_powerset, subset_univ, true_and]
      refine ⟨card_pos.2 ⟨v, mem_compl.2 hv⟩, ?_⟩
      rw [card_compl, Fintype.card_fin]
      omega
    · simp only [mem_compl]
      exact not_congr (hclosed a b hab)

/-- The union bound over the sets `T` of vertices with `1 ≤ |T| ≤ N/2` and no edge to their
complement: `P(G(N, p) is not connected) ≤ ∑_{k = 1}^{N/2} C(N, k) (1 - p)^{k (N - k)}`. -/
private theorem erProb_not_connected_le (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erProb N p (fun G => ¬ G.Connected) ≤
      ∑ k ∈ range (N + 1), (N.choose k : ℝ) *
        (if 1 ≤ k ∧ 2 * k ≤ N then (1 - p) ^ (k * (N - k)) else 0) := by
  set F := (univ : Finset (Fin N)).powerset.filter (fun T => 1 ≤ #T ∧ 2 * #T ≤ N) with hF
  calc erProb N p (fun G => ¬ G.Connected)
      ≤ erProb N p (fun G => ∃ T ∈ F, ∀ x ∈ cut T, ¬ G.Adj x.1 x.2) :=
        erProb_mono hp0 hp1 fun G h => exists_cut_of_not_connected hN h
    _ ≤ ∑ T ∈ F, erProb N p (fun G => ∀ x ∈ cut T, ¬ G.Adj x.1 x.2) :=
        erProb_exists_le hp0 hp1 F _
    _ = ∑ T ∈ F, (1 - p) ^ #(cut T) :=
        sum_congr rfl fun T _ => erProb_forall_not_adj p (cut_subset T)
    _ ≤ ∑ T ∈ F, (1 - p) ^ (#T * (N - #T)) :=
        sum_le_sum fun T _ => pow_le_pow_of_le_one (by linarith) (by linarith) (card_cut_ge T)
    _ = ∑ T ∈ (univ : Finset (Fin N)).powerset,
          (if 1 ≤ #T ∧ 2 * #T ≤ N then (1 - p) ^ (#T * (N - #T)) else 0) := by
        rw [hF, sum_filter]
    _ = ∑ k ∈ range (N + 1), (N.choose k : ℝ) *
          (if 1 ≤ k ∧ 2 * k ≤ N then (1 - p) ^ (k * (N - k)) else 0) := by
        rw [sum_powerset_apply_card
          (fun k => if 1 ≤ k ∧ 2 * k ≤ N then (1 - p) ^ (k * (N - k)) else 0)]
        simp [card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The term of the union bound: for `1 ≤ k ≤ N/2` and `c log N / N ≤ p ≤ 1` with `c > 1`,
`C(N, k) (1 - p)^{k (N - k)} ≤ r^k` with `r = e N^{-(c - 1)/2} + (e/δ) N^{-c/2}` and
`δ = (c - 1)/(2c)`. From `C(N, k) ≤ (e N / k)^k` and `1 - p ≤ e^{-p}`, the term is at most
`((e N / k) e^{-p (N - k)})^k`, and the base is at most `e N^{-(c - 1)/2}` for `k ≤ δ N`, where
`N - k ≥ (1 - δ) N`, and at most `(e/δ) N^{-c/2}` for `k > δ N`, where `N - k ≥ N/2`. -/
private theorem choose_mul_pow_le {N k : ℕ} {c p : ℝ} (hc : 1 < c) (hN : 1 ≤ N) (hk1 : 1 ≤ k)
    (hk2 : 2 * k ≤ N) (hp : c * log N / N ≤ p) (hp1 : p ≤ 1) :
    (N.choose k : ℝ) * (1 - p) ^ (k * (N - k)) ≤
      (exp 1 * exp (-((c - 1) / 2 * log N)) +
        exp 1 / ((c - 1) / (2 * c)) * exp (-(c / 2 * log N))) ^ k := by
  set δ := (c - 1) / (2 * c) with hδ
  have hc0 : 0 < c := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlog : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have hkN : k ≤ N := by omega
  have hNk : ((N - k : ℕ) : ℝ) = N - k := Nat.cast_sub hkN
  have hk2' : 2 * (k : ℝ) ≤ N := by exact_mod_cast hk2
  have hL0 : 0 ≤ c * log N / N := div_nonneg (mul_nonneg hc0.le hlog) hNpos.le
  have hp0 : 0 ≤ p := hL0.trans hp
  have hLN : c * log N / N * N = c * log N := div_mul_cancel₀ _ hNpos.ne'
  -- the term is at most `b^k`, `b = (e N / k) e^{-p (N - k)}`
  set b := N * exp 1 / k * exp (-(p * (N - k))) with hb
  have hstep : (N.choose k : ℝ) * (1 - p) ^ (k * (N - k)) ≤ b ^ k := by
    have hchoose : (N.choose k : ℝ) ≤ (N * exp 1 / k) ^ k := by
      have h1 : (N.choose k : ℝ) ≤ ∑ i ∈ range (k + 1), (N.choose i : ℝ) :=
        single_le_sum (f := fun i => (N.choose i : ℝ)) (fun i _ => Nat.cast_nonneg _)
          (self_mem_range_succ k)
      have h2 := sum_choose_le_exp_pow hkN
      have e : exp 1 / k * N = N * exp 1 / k := by ring
      rw [e] at h2
      exact h1.trans h2
    have h1 : (1 - p) ^ (N - k) ≤ exp (-(p * (N - k))) := by
      calc (1 - p) ^ (N - k) ≤ exp (-p) ^ (N - k) :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) _
        _ = exp (-(p * (N - k))) := by
            rw [← exp_natCast_mul, hNk]
            ring_nf
    calc (N.choose k : ℝ) * (1 - p) ^ (k * (N - k))
        = (N.choose k : ℝ) * ((1 - p) ^ (N - k)) ^ k := by rw [← pow_mul, mul_comm k]
      _ ≤ (N * exp 1 / k) ^ k * (exp (-(p * (N - k)))) ^ k := by
          gcongr
      _ = b ^ k := by rw [hb, mul_pow]
  refine hstep.trans (pow_le_pow_left₀ (by positivity) ?_ k)
  have hpNk : c * log N / N * (N - k) ≤ p * (N - k) :=
    mul_le_mul_of_nonneg_right hp (by linarith)
  have hA : 0 ≤ exp 1 * exp (-((c - 1) / 2 * log N)) := by positivity
  have hB : 0 ≤ exp 1 / δ * exp (-(c / 2 * log N)) := by positivity
  by_cases hkδ : (k : ℝ) ≤ δ * N
  · -- `k ≤ δ N`: `p (N - k) ≥ c (1 - δ) log N = (c + 1)/2 log N` and `e N / k ≤ e N`
    have h1 : (c + 1) / 2 * log N ≤ p * (N - k) := by
      have hcδ : c * (1 - δ) = (c + 1) / 2 := by rw [hδ]; field_simp; ring
      have h2 : (1 - δ) * N ≤ N - k := by linarith
      calc (c + 1) / 2 * log N = c * log N / N * ((1 - δ) * N) := by
            rw [← hcδ]; field_simp
        _ ≤ c * log N / N * (N - k) := mul_le_mul_of_nonneg_left h2 hL0
        _ ≤ p * (N - k) := hpNk
    have h3 : N * exp 1 / k ≤ N * exp 1 := div_le_self (by positivity) hk1'
    have h4 : b ≤ exp 1 * exp (-((c - 1) / 2 * log N)) := by
      calc b ≤ N * exp 1 * exp (-((c + 1) / 2 * log N)) := by
            rw [hb]
            gcongr
        _ = exp 1 * exp (-((c - 1) / 2 * log N)) := by
            nth_rewrite 1 [← exp_log hNpos]
            rw [mul_comm (exp (log N)), mul_assoc, ← exp_add]
            congr 2
            ring
    linarith
  · -- `k > δ N`: `p (N - k) ≥ c/2 log N` and `e N / k ≤ e / δ`
    push Not at hkδ
    have h1 : c / 2 * log N ≤ p * (N - k) := by
      have h2 : N / 2 ≤ (N : ℝ) - k := by linarith
      calc c / 2 * log N = c * log N / N * (N / 2) := by field_simp
        _ ≤ c * log N / N * (N - k) := mul_le_mul_of_nonneg_left h2 hL0
        _ ≤ p * (N - k) := hpNk
    have h3 : N * exp 1 / k ≤ exp 1 / δ := by
      rw [div_le_div_iff₀ hkpos hδ0]
      nlinarith [exp_pos 1]
    have h4 : b ≤ exp 1 / δ * exp (-(c / 2 * log N)) := by
      rw [hb]
      gcongr
    linarith

/-- Below the threshold, `G(N, p)` has an isolated vertex with high probability: if
`0 ≤ p_N ≤ c log N / N` for `N` large, with `c < 1`.

Proof: the second moment method. The number `X` of isolated vertices has `E X = N (1 - p)^{N - 1}`,
which tends to infinity since `(1 - p)^N ≥ exp(-N p / (1 - p)) ≥ N^{-c₁}` for any `c₁ ∈ (c, 1)`
and `N` large, and `E X² = E X + N (N - 1) (1 - p)^{2N - 3}`; then
`P(X > 0) ≥ (E X)² / E X² ≥ 1 / (1 / E X + 1 / (1 - p)) → 1`. -/
theorem tendsto_erProb_exists_isolated {c : ℝ} (hc : c < 1) {p : ℕ → ℝ}
    (hp0 : ∀ N, 0 ≤ p N) (hp : ∀ᶠ N : ℕ in atTop, p N ≤ c * log N / N) :
    Tendsto (fun N => erProb N (p N) fun G => ∃ v, ∀ u, ¬ G.Adj v u) atTop (𝓝 1) := by
  -- replace `c` by `c' = max c 0` and fix `c₁ ∈ (c', 1)`
  set c' := max c 0 with hc'
  have hc'1 : c' < 1 := max_lt hc one_pos
  have hc'0 : 0 ≤ c' := le_max_right _ _
  set c₁ := (1 + c') / 2 with hc₁
  have hc₁0 : 0 < c₁ := by rw [hc₁]; linarith
  have hc'c₁ : c' < c₁ := by rw [hc₁]; linarith
  have hc₁1 : c₁ < 1 := by rw [hc₁]; linarith
  have hp' : ∀ᶠ N : ℕ in atTop, p N ≤ c' * log N / N := by
    filter_upwards [hp, eventually_ge_atTop 1] with N hN hN1
    refine hN.trans ?_
    have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    gcongr
    exact le_max_left _ _
  -- `p_N → 0`
  have hlogdiv : Tendsto (fun N : ℕ => log (N : ℝ) / N) atTop (𝓝 0) := by
    have := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hpto : Tendsto p atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ => c' * (log (N : ℝ) / N)) atTop (𝓝 0) := by
      simpa using hlogdiv.const_mul c'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall hp0) ?_
    filter_upwards [hp'] with N hN
    rwa [mul_div_assoc] at hN
  have hcc : 0 ≤ c' / c₁ := div_nonneg hc'0 hc₁0.le
  have hε : 0 < 1 - c' / c₁ := by
    rw [sub_pos, div_lt_one hc₁0]
    exact hc'c₁
  have hpsmall : ∀ᶠ N : ℕ in atTop, p N < 1 - c' / c₁ := hpto.eventually (gt_mem_nhds hε)
  -- the expected number of isolated vertices, `E X = N (1 - p_N)^{N - 1}`, tends to infinity:
  -- `E X ≥ N (1 - p)^N ≥ N exp(-N p / (1 - p)) ≥ N exp(-c₁ log N) = N^{1 - c₁}`
  set a : ℕ → ℝ := fun N => N * (1 - p N) ^ (N - 1) with ha_def
  have ha : Tendsto a atTop atTop := by
    have hlow : ∀ᶠ N : ℕ in atTop, exp ((1 - c₁) * log N) ≤ a N := by
      filter_upwards [hp', hpsmall, eventually_ge_atTop 1] with N hN hNs hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
      have hq : 0 < 1 - p N := by linarith
      -- `1 - p ≥ exp(-p / (1 - p))`, from `1 + y ≤ e^y`
      have h1 : exp (-(p N / (1 - p N))) ≤ 1 - p N := by
        have h := add_one_le_exp (p N / (1 - p N))
        have e : (1 - p N) * (p N / (1 - p N) + 1) = 1 := by field_simp; ring
        have h2 : 1 ≤ (1 - p N) * exp (p N / (1 - p N)) := by
          calc (1 : ℝ) = (1 - p N) * (p N / (1 - p N) + 1) := e.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h hq.le
        calc exp (-(p N / (1 - p N))) = exp (-(p N / (1 - p N))) * 1 := by ring
          _ ≤ exp (-(p N / (1 - p N))) * ((1 - p N) * exp (p N / (1 - p N))) :=
              mul_le_mul_of_nonneg_left h2 (exp_pos _).le
          _ = (1 - p N) * (exp (-(p N / (1 - p N))) * exp (p N / (1 - p N))) := by ring
          _ = 1 - p N := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
      -- `N p / (1 - p) ≤ c₁ log N`
      have h2 : N * (p N / (1 - p N)) ≤ c₁ * log N := by
        have hNp : N * p N ≤ c' * log N := by
          rw [le_div_iff₀ hNpos] at hN
          linarith
        have hc'q : c' ≤ c₁ * (1 - p N) := by
          have h3 : c' / c₁ < 1 - p N := by linarith
          have := (div_lt_iff₀ hc₁0).1 h3
          linarith
        rw [mul_div_assoc', div_le_iff₀ hq]
        calc N * p N ≤ c' * log N := hNp
          _ ≤ c₁ * (1 - p N) * log N := mul_le_mul_of_nonneg_right hc'q hlog
          _ = c₁ * log N * (1 - p N) := by ring
      calc exp ((1 - c₁) * log N) = exp (log N) * exp (-(c₁ * log N)) := by
            rw [← exp_add]; ring_nf
        _ ≤ N * exp (-(N * (p N / (1 - p N)))) := by
            rw [exp_log hNpos]
            gcongr
        _ = N * exp (-(p N / (1 - p N))) ^ N := by
            rw [← exp_natCast_mul]; ring_nf
        _ ≤ N * (1 - p N) ^ N := by gcongr
        _ ≤ N * (1 - p N) ^ (N - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq.le (by linarith [hp0 N]) (Nat.sub_le N 1)) hNpos.le
    have htend : Tendsto (fun N : ℕ => exp ((1 - c₁) * log N)) atTop atTop :=
      tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by linarith))
    exact tendsto_atTop_mono' atTop hlow htend
  -- the lower bound `1 / (1 / E X + 1 / (1 - p_N))` of the second moment method tends to `1`
  have hL : Tendsto (fun N => 1 / (1 / a N + 1 / (1 - p N))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N => 1 / a N) atTop (𝓝 0) := by
      exact ha.inv_tendsto_atTop.congr fun N => by simp [one_div]
    have h2 : Tendsto (fun N => 1 / (1 - p N)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hpto
      simp only [sub_zero] at h
      simpa using h.inv₀ one_ne_zero
    have h3 := (h1.add h2).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [hpsmall, eventually_ge_atTop 2] with N hNs hN2
    exact erProb_exists_isolated_ge hN2 (hp0 N) (by linarith)
  · filter_upwards [hpsmall] with N hNs
    exact erProb_le_one (hp0 N) (by linarith) _

/-- Above the threshold, `G(N, p)` is connected with high probability: if
`c log N / N ≤ p_N ≤ 1` for `N` large, with `c > 1`.

Proof: the union bound over the sets `S` of vertices with `1 ≤ |S| ≤ N/2` that have no edge to
their complement, `P(not connected) ≤ ∑_{k = 1}^{N/2} C(N, k) (1 - p)^{k (N - k)}`; each term is at
most `r^k`, with `r = e N^{-(c - 1)/2} + (e/δ) N^{-c/2} → 0` and `δ = (c - 1)/(2c)`
(`choose_mul_pow_le`), so that the sum is at most `r / (1 - r) → 0`. -/
theorem tendsto_erProb_connected {c : ℝ} (hc : 1 < c) {p : ℕ → ℝ}
    (hp1 : ∀ N, p N ≤ 1) (hp : ∀ᶠ N : ℕ in atTop, c * log N / N ≤ p N) :
    Tendsto (fun N => erProb N (p N) fun G => G.Connected) atTop (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  set δ := (c - 1) / (2 * c) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by linarith)
  set r : ℕ → ℝ := fun N => exp 1 * exp (-((c - 1) / 2 * log N)) +
    exp 1 / δ * exp (-(c / 2 * log N)) with hr_def
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : ∀ a : ℝ, 0 < a → Tendsto (fun N : ℕ => exp (-(a * log N))) atTop (𝓝 0) :=
    fun a ha => tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hlogt.const_mul_atTop ha))
  have hr : Tendsto r atTop (𝓝 0) := by
    have := ((hexp _ (by linarith : 0 < (c - 1) / 2)).const_mul (exp 1)).add
      ((hexp _ (by linarith : 0 < c / 2)).const_mul (exp 1 / δ))
    simpa using this
  have hr0 : ∀ N, 0 ≤ r N := fun N => by positivity
  have hr1 : ∀ᶠ N : ℕ in atTop, r N < 1 := hr.eventually (gt_mem_nhds one_pos)
  -- `P(connected) ≥ 1 - ∑_{k ≥ 1} r^k = 1 - r / (1 - r) → 1`
  have hlow : Tendsto (fun N => 1 - r N / (1 - r N)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hr.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hr) (by norm_num))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hp, hr1, eventually_ge_atTop 1] with N hpN hrN hN1
    have hL0 : 0 ≤ c * log N / N :=
      div_nonneg (mul_nonneg hc0.le (log_natCast_nonneg N)) (Nat.cast_nonneg N)
    have hp0 : 0 ≤ p N := hL0.trans hpN
    have hsum := erProb_not_connected_le hN1 hp0 (hp1 N)
    have hbound : ∑ k ∈ range (N + 1), (N.choose k : ℝ) *
        (if 1 ≤ k ∧ 2 * k ≤ N then (1 - p N) ^ (k * (N - k)) else 0) ≤ r N / (1 - r N) := by
      calc _ ≤ ∑ k ∈ range (N + 1), (if 1 ≤ k then r N ^ k else 0) := by
            refine sum_le_sum fun k _ => ?_
            split_ifs with h1 h2 h2
            · exact choose_mul_pow_le hc hN1 h1.1 h1.2 hpN (hp1 N)
            · exact absurd h1.1 h2
            · rw [mul_zero]
              exact pow_nonneg (hr0 N) k
            · rw [mul_zero]
        _ = ∑ k ∈ Ico 1 (N + 1), r N ^ k := by
            rw [← sum_filter]
            congr 1
            ext k
            simp only [mem_filter, mem_range, mem_Ico]
            omega
        _ ≤ r N ^ 1 / (1 - r N) := geom_sum_Ico_le_of_lt_one (hr0 N) hrN
        _ = r N / (1 - r N) := by rw [pow_one]
    have hcompl := erProb_add_erProb_not (N := N) (p N) (fun G => G.Connected)
    linarith
  · filter_upwards [hp, eventually_ge_atTop 1] with N hpN hN1
    have hL0 : 0 ≤ c * log N / N :=
      div_nonneg (mul_nonneg hc0.le (log_natCast_nonneg N)) (Nat.cast_nonneg N)
    exact erProb_le_one (hL0.trans hpN) (hp1 N) _

end External.ErdosRenyi1959
