module

public import Abbe2016.Model.Pairs

/-! # The planted bisection model `𝒢(n, p, q)`

The model of the paper (Sections I and V): a balanced labelling `σ` of `Fin n`, uniform among the
balanced ones, and, given `σ`, independent edges with probability `p` inside a community and `q`
across. `Abbe2016.Defs` defines its probabilities as finite sums (`sbmProb`); this module adds the
probability given the labelling (`condProb`), the standard labelling of `Fin (2 m)` (its first
`m` vertices form the community `true`), the counts of edges between sets of vertices, and the
facts that reduce every event of the paper to independent binomial counts:

- the model is a probability distribution (`sum_graphProb`);
- it is invariant under the permutations of the vertices that carry one labelling to another
  (`condProb_perm`), so that the probability of an event that does not depend on the names of the
  vertices is its probability given the standard labelling (`sbmProb_eq_condProb_std`);
- the numbers of edges in disjoint sets of pairs, each set inside or across the communities, are
  independent binomial variables (`condProb_counts`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology

variable {n : ℕ}

open Classical in
/-- The probability of the event `E` given the labelling `σ`. -/
noncomputable def condProb (p q : ℝ) (σ : Fin n → Bool) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n), if E G then graphProb p q σ G else 0

/-- The standard balanced labelling of `Fin (2 m)`: the first `m` vertices are labelled `true`
(the community `A` of Section V), the others `false` (the community `B`). -/
def stdLabelling (m : ℕ) : Fin (2 * m) → Bool :=
  fun v => decide (v.val < m)

/-- The community `A` of the standard labelling: the vertices labelled `true`. -/
def commA (m : ℕ) : Finset (Fin (2 * m)) := {v | stdLabelling m v = true}

/-- The community `B` of the standard labelling: the vertices labelled `false`. -/
def commB (m : ℕ) : Finset (Fin (2 * m)) := {v | stdLabelling m v = false}

open Classical in
/-- `E(S, T)`, the number of edges between the sets of vertices `S` and `T` (Section V): the
number of pairs `(u, v) ∈ S × T` joined by an edge. For disjoint `S` and `T` each edge counts
once. -/
noncomputable def edgesBetween (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : ℕ :=
  #{x ∈ S ×ˢ T | G.Adj x.1 x.2}

open Classical in
/-- The number of edges of `G` that the labelling `τ` cuts: the edges between its two
communities. -/
noncomputable def cutSize (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) : ℕ :=
  edgesBetween G {v | τ v = true} {v | τ v = false}

/-- The model is a probability distribution: for `0 ≤ p, q ≤ 1`, the probabilities of the graphs
sum to `1`. -/
theorem sum_graphProb {p q : ℝ} (σ : Fin n → Bool) :
    ∑ G : SimpleGraph (Fin n), graphProb p q σ G = 1 := by
  rw [sum_graphs, Finset.sum_congr rfl fun s hs =>
    graphProb_graphOfPairs p q σ (mem_powerset.1 hs), ← prod_add]
  simp

/-- The probability of a graph is nonnegative, for `0 ≤ p, q ≤ 1`. -/
theorem graphProb_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) : 0 ≤ graphProb p q σ G := by
  rw [graphProb_eq_prod_pairs]
  refine prod_nonneg fun x _ => ?_
  have hw : pairWeight p q σ x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold pairWeight; split_ifs <;> assumption
  split_ifs <;> linarith [hw.1, hw.2]

/-- `sbmProb` is the average over the balanced labellings of the probability given the
labelling. -/
theorem sbmProb_eq_sum_condProb (p q : ℝ) (E : (Fin n → Bool) → SimpleGraph (Fin n) → Prop) :
    sbmProb n p q E =
      (∑ σ ∈ balancedLabellings n, condProb p q σ (E σ)) / #(balancedLabellings n) := by
  simp only [sbmProb, condProb]

/-- The standard labelling is balanced. -/
theorem stdLabelling_mem (m : ℕ) : stdLabelling m ∈ balancedLabellings (2 * m) := by
  simp only [balancedLabellings, stdLabelling, mem_filter, mem_univ, true_and,
    decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

/-- The pair `(u, v)` sorted: `(min, max)`. -/
def sortPair (u v : Fin n) : Fin n × Fin n := if u < v then (u, v) else (v, u)

theorem sortPair_mem_pairs {u v : Fin n} (h : u ≠ v) : sortPair u v ∈ pairs n := by
  unfold sortPair
  split_ifs with huv
  · exact mem_pairs.2 huv
  · exact mem_pairs.2 (lt_of_le_of_ne (not_lt.1 huv) (Ne.symm h))

/-- Two sorted pairs are equal only for the same two vertices. -/
theorem sortPair_eq_sortPair {a b c d : Fin n} (h : sortPair a b = sortPair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sortPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem sortPair_of_lt {u v : Fin n} (h : u < v) : sortPair u v = (u, v) := by
  simp [sortPair, h]

theorem sortPair_of_gt {u v : Fin n} (h : v < u) : sortPair u v = (v, u) := by
  simp [sortPair, not_lt.2 h.le]

/-- A function of a pair that is symmetric takes the same value at the sorted pair. -/
theorem sortPair_symm {M : Type*} {g : Fin n → Fin n → M} (hg : ∀ u v, g u v = g v u)
    (u v : Fin n) : g (sortPair u v).1 (sortPair u v).2 = g u v := by
  unfold sortPair
  split_ifs
  · rfl
  · exact hg v u

/-- Invariance under relabelling: the probability of `G` given `σ` is the probability of its
image under a permutation `π` of the vertices given the labelling `σ ∘ π.symm`. -/
theorem graphProb_perm (p q : ℝ) (σ : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) :
    graphProb p q (σ ∘ π.symm) (G.map π.toEmbedding) = graphProb p q σ G := by
  classical
  rw [graphProb_eq_prod_pairs, graphProb_eq_prod_pairs]
  -- the term of a pair, symmetric in the pair
  set F : (Fin n → Bool) → SimpleGraph (Fin n) → Fin n → Fin n → ℝ := fun τ H u v =>
    if H.Adj u v then pairWeight p q τ (u, v) else 1 - pairWeight p q τ (u, v) with hF
  have hFsymm : ∀ τ H u v, F τ H u v = F τ H v u := by
    intro τ H u v
    simp only [hF, pairWeight, H.adj_comm u v, eq_comm (a := τ u)]
  have hL : ∀ (τ : Fin n → Bool) (H : SimpleGraph (Fin n)),
      (∏ x ∈ pairs n, if x ∈ edgePairs H then pairWeight p q τ x else 1 - pairWeight p q τ x) =
        ∏ x ∈ pairs n, F τ H x.1 x.2 := by
    intro τ H
    refine prod_congr rfl fun x hx => ?_
    simp only [hF, mem_edgePairs, mem_pairs.1 hx, true_and]
  rw [hL, hL]
  refine prod_nbij' (fun x => sortPair (π.symm x.1) (π.symm x.2))
    (fun x => sortPair (π x.1) (π x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact sortPair_mem_pairs (π.symm.injective.ne (mem_pairs.1 hx).ne)
  · intro x hx
    exact sortPair_mem_pairs (π.injective.ne (mem_pairs.1 hx).ne)
  · intro x hx
    have hx' := mem_pairs.1 hx
    rcases lt_or_gt_of_ne (π.symm.injective.ne hx'.ne) with h | h
    · rw [sortPair_of_lt h]; simp only [Equiv.apply_symm_apply]; exact sortPair_of_lt hx'
    · rw [sortPair_of_gt h]; simp only [Equiv.apply_symm_apply]; exact sortPair_of_gt hx'
  · intro x hx
    have hx' := mem_pairs.1 hx
    rcases lt_or_gt_of_ne (π.injective.ne hx'.ne) with h | h
    · rw [sortPair_of_lt h]; simp only [Equiv.symm_apply_apply]; exact sortPair_of_lt hx'
    · rw [sortPair_of_gt h]; simp only [Equiv.symm_apply_apply]; exact sortPair_of_gt hx'
  · intro x _
    rw [sortPair_symm (hFsymm σ G)]
    simp only [hF, pairWeight, Function.comp_apply]
    have hadj : (G.map π.toEmbedding).Adj x.1 x.2 ↔ G.Adj (π.symm x.1) (π.symm x.2) := by
      conv_lhs => rw [← π.apply_symm_apply x.1, ← π.apply_symm_apply x.2]
      exact SimpleGraph.map_adj_apply
    simp only [hadj]

/-- Relabelling the vertices: the probability of `E` given `σ ∘ π.symm` is the probability, given
`σ`, that the image of the graph under `π` is in `E`. -/
theorem condProb_perm (p q : ℝ) (σ : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (E : SimpleGraph (Fin n) → Prop) :
    condProb p q (σ ∘ π.symm) E = condProb p q σ fun G => E (G.map π.toEmbedding) := by
  classical
  unfold condProb
  refine (Fintype.sum_equiv (SimpleGraph.equivOfBijective π π.bijective) _ _ fun G => ?_).symm
  change _ = if E (G.map π.toEmbedding) then
    graphProb p q (σ ∘ π.symm) (G.map π.toEmbedding) else 0
  rw [graphProb_perm]

/-- Every balanced labelling of `Fin (2 m)` is the standard labelling up to a permutation of
the vertices. -/
theorem exists_perm_of_mem_balanced {m : ℕ} {σ : Fin (2 * m) → Bool}
    (hσ : σ ∈ balancedLabellings (2 * m)) :
    ∃ π : Equiv.Perm (Fin (2 * m)), σ ∘ π = stdLabelling m := by
  classical
  have hcard : ∀ b : Bool,
      Fintype.card {v // stdLabelling m v = b} = Fintype.card {v // σ v = b} := by
    have hstd := stdLabelling_mem m
    simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ hstd
    have key : ∀ τ : Fin (2 * m) → Bool, 2 * #{v | τ v = true} = 2 * m →
        ∀ b, Fintype.card {v // τ v = b} = m := by
      intro τ hτ b
      rw [Fintype.card_subtype]
      cases b
      · have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
          (fun v => τ v = true)
        simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
        omega
      · omega
    intro b
    rw [key _ hstd b, key _ hσ b]
  let e : ∀ b : Bool, {v // stdLabelling m v = b} ≃ {v // σ v = b} := fun b =>
    Fintype.equivOfCardEq (hcard b)
  refine ⟨(Equiv.sigmaFiberEquiv (stdLabelling m)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv σ)), ?_⟩
  funext v
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  exact (e (stdLabelling m v) ⟨v, rfl⟩).2

/-- The probability of an event that does not depend on the names of the vertices is the same
given every balanced labelling, and so equals its probability given the standard labelling. -/
theorem sbmProb_eq_condProb_std (m : ℕ) (p q : ℝ)
    (E : (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) → Prop)
    (hE : ∀ (π : Equiv.Perm (Fin (2 * m))) σ G, E (σ ∘ π.symm) (G.map π.toEmbedding) ↔ E σ G) :
    sbmProb (2 * m) p q E = condProb p q (stdLabelling m) (E (stdLabelling m)) := by
  classical
  have hstd : ∀ σ ∈ balancedLabellings (2 * m),
      condProb p q σ (E σ) = condProb p q (stdLabelling m) (E (stdLabelling m)) := by
    intro σ hσ
    obtain ⟨π, hπ⟩ := exists_perm_of_mem_balanced hσ
    have hσπ : σ = stdLabelling m ∘ π.symm := by
      rw [← hπ]; funext v; simp
    rw [hσπ, condProb_perm]
    simp only [hE]
  rw [sbmProb_eq_sum_condProb, sum_congr rfl hstd, sum_const, nsmul_eq_mul]
  have hpos : (#(balancedLabellings (2 * m)) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨_, stdLabelling_mem m⟩).ne'
  field_simp

/-- The probability mass `C(N, k) p^k (1 - p)^(N - k)` of the binomial distribution `Bin(N, p)`
at `k`. -/
noncomputable def binPMF (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  N.choose k * p ^ k * (1 - p) ^ (N - k)

/-- The sure event has probability `1`. -/
theorem condProb_true {p q : ℝ} (σ : Fin n → Bool) : condProb p q σ (fun _ => True) = 1 := by
  simp only [condProb, ite_true]
  exact sum_graphProb σ

open Classical in
/-- The probability of an event that depends only on the pairs of `P` is a sum over the subsets
of `P`: the pairs outside `P` sum out. -/
theorem condProb_eq_sum_powerset (p q : ℝ) (σ : Fin n → Bool) {P : Finset (Fin n × Fin n)}
    (hP : P ⊆ pairs n) (E : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G G' : SimpleGraph (Fin n), (∀ x ∈ P, (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) →
      (E G ↔ E G')) :
    condProb p q σ E = ∑ a ∈ P.powerset,
      if E (graphOfPairs a) then subsetWeight (pairWeight p q σ) P a else 0 := by
  classical
  set w := pairWeight p q σ with hw
  set R := pairs n \ P with hR
  have hPeq : pairs n = P ∪ R := (union_sdiff_of_subset hP).symm
  have hdisj : Disjoint P R := disjoint_sdiff
  unfold condProb
  rw [sum_graphs]
  calc ∑ s ∈ (pairs n).powerset,
        (if E (graphOfPairs s) then graphProb p q σ (graphOfPairs s) else 0)
      = ∑ s ∈ (pairs n).powerset,
          if E (graphOfPairs s) then subsetWeight w (pairs n) s else 0 := by
        refine sum_congr rfl fun s hs => ?_
        rw [graphProb_graphOfPairs p q σ (mem_powerset.1 hs)]
        rfl
    _ = ∑ a ∈ P.powerset, ∑ c ∈ R.powerset,
          if E (graphOfPairs (a ∪ c)) then subsetWeight w (P ∪ R) (a ∪ c) else 0 := by
        conv_lhs => rw [hPeq]
        exact sum_powerset_union hdisj
          (fun s => if E (graphOfPairs s) then subsetWeight w (P ∪ R) s else 0)
    _ = ∑ a ∈ P.powerset, ∑ c ∈ R.powerset,
          (if E (graphOfPairs a) then subsetWeight w P a else 0) * subsetWeight w R c := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
        rw [mem_powerset] at ha hc
        have hcP : c ⊆ pairs n := hc.trans sdiff_subset
        have haP : a ⊆ pairs n := ha.trans hP
        have hE' : E (graphOfPairs (a ∪ c)) ↔ E (graphOfPairs a) := by
          apply hE
          intro x hx
          rw [graphOfPairs_adj_iff_mem (union_subset haP hcP) (hP hx),
            graphOfPairs_adj_iff_mem haP (hP hx), mem_union]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd hx (disjoint_right.1 hdisj (hc h))
          · exact Or.inl
        rw [hE', subsetWeight_union w hdisj ha hc]
        split_ifs <;> simp
    _ = ∑ a ∈ P.powerset, if E (graphOfPairs a) then subsetWeight w P a else 0 := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, sum_subsetWeight, mul_one]

open Classical in
/-- Events that depend on disjoint sets of pairs are independent. -/
theorem condProb_and_of_disjoint (p q : ℝ) (σ : Fin n → Bool)
    {P P' : Finset (Fin n × Fin n)} (hP : P ⊆ pairs n) (hP' : P' ⊆ pairs n) (hd : Disjoint P P')
    (E E' : SimpleGraph (Fin n) → Prop)
    (hE : ∀ G G' : SimpleGraph (Fin n), (∀ x ∈ P, (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) →
      (E G ↔ E G'))
    (hE' : ∀ G G' : SimpleGraph (Fin n), (∀ x ∈ P', (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) →
      (E' G ↔ E' G')) :
    condProb p q σ (fun G => E G ∧ E' G) = condProb p q σ E * condProb p q σ E' := by
  classical
  have hPP : P ∪ P' ⊆ pairs n := union_subset hP hP'
  rw [condProb_eq_sum_powerset p q σ hPP _ (fun G G' h => and_congr
      (hE G G' fun x hx => h x (mem_union_left _ hx))
      (hE' G G' fun x hx => h x (mem_union_right _ hx))),
    condProb_eq_sum_powerset p q σ hP E hE, condProb_eq_sum_powerset p q σ hP' E' hE',
    sum_powerset_union hd, sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [mem_powerset] at ha hb
  have haP := ha.trans hP
  have hbP := hb.trans hP'
  have hab : a ∪ b ⊆ pairs n := union_subset haP hbP
  have h1 : E (graphOfPairs (a ∪ b)) ↔ E (graphOfPairs a) := by
    apply hE
    intro x hx
    rw [graphOfPairs_adj_iff_mem hab (hP hx), graphOfPairs_adj_iff_mem haP (hP hx), mem_union]
    exact ⟨fun h => h.elim id fun h' => absurd (hb h') (disjoint_left.1 hd hx), Or.inl⟩
  have h2 : E' (graphOfPairs (a ∪ b)) ↔ E' (graphOfPairs b) := by
    apply hE'
    intro x hx
    rw [graphOfPairs_adj_iff_mem hab (hP' hx), graphOfPairs_adj_iff_mem hbP (hP' hx), mem_union]
    exact ⟨fun h => h.elim (fun h' => absurd (ha h') (disjoint_right.1 hd hx)) id, Or.inr⟩
  rw [h1, h2, subsetWeight_union _ hd ha hb]
  by_cases g1 : E (graphOfPairs a) <;> by_cases g2 : E' (graphOfPairs b) <;> simp [g1, g2]

/-- Events that depend on pairwise disjoint sets of pairs are independent. -/
theorem condProb_forall_of_disjoint (p q : ℝ) (σ : Fin n → Bool) {ι : Type*} (s : Finset ι)
    (P : ι → Finset (Fin n × Fin n)) (hP : ∀ i ∈ s, P i ⊆ pairs n)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (E : ι → SimpleGraph (Fin n) → Prop)
    (hE : ∀ i ∈ s, ∀ G G' : SimpleGraph (Fin n),
      (∀ x ∈ P i, (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) → (E i G ↔ E i G')) :
    condProb p q σ (fun G => ∀ i ∈ s, E i G) = ∏ i ∈ s, condProb p q σ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using condProb_true σ
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, i ∈ insert a s := fun i hi => mem_insert_of_mem hi
    have haS := mem_insert_self a s
    simp only [forall_mem_insert]
    rw [condProb_and_of_disjoint p q σ (hP a haS) (biUnion_subset.2 fun i hi => hP i (hs i hi))
      ((disjoint_biUnion_right _ _ _).2 fun i hi => hd a haS i (hs i hi) fun h => ha (h ▸ hi))
      (E a) (fun G => ∀ i ∈ s, E i G) (hE a haS)
      (fun G G' h => forall₂_congr fun i hi =>
        hE i (hs i hi) G G' fun x hx => h x (mem_biUnion.2 ⟨i, hi, hx⟩)),
      prod_insert ha, ih (fun i hi => hP i (hs i hi))
        (fun i hi j hj => hd i (hs i hi) j (hs j hj)) (fun i hi => hE i (hs i hi))]

open Classical in
/-- The numbers of edges in two disjoint sets of pairs `S` and `T`, the first inside the
communities of `σ` and the second across them, are independent binomial variables `Bin(|S|, p)`
and `Bin(|T|, q)`. The sets hold pairs `(u, v)` with `u < v`. -/
theorem condProb_counts {p q : ℝ} (σ : Fin n → Bool) (S T : Finset (Fin n × Fin n))
    (hST : Disjoint S T) (hS : ∀ x ∈ S, x.1 < x.2 ∧ σ x.1 = σ x.2)
    (hT : ∀ x ∈ T, x.1 < x.2 ∧ σ x.1 ≠ σ x.2) (f : ℕ → ℕ → Prop) :
    condProb p q σ (fun G => f #{x ∈ S | G.Adj x.1 x.2} #{x ∈ T | G.Adj x.1 x.2}) =
      ∑ k ∈ range (#S + 1), ∑ l ∈ range (#T + 1),
        if f k l then binPMF #S p k * binPMF #T q l else 0 := by
  classical
  have hSP : S ⊆ pairs n := fun x hx => mem_pairs.2 (hS x hx).1
  have hTP : T ⊆ pairs n := fun x hx => mem_pairs.2 (hT x hx).1
  rw [condProb_eq_sum_powerset p q σ (union_subset hSP hTP) _ fun G G' h => by
      rw [filter_congr fun x hx => h x (mem_union_left _ hx),
        filter_congr fun x hx => h x (mem_union_right _ hx)],
    sum_powerset_union hST]
  calc _ = ∑ a ∈ S.powerset, ∑ b ∈ T.powerset,
          if f #a #b then (p ^ #a * (1 - p) ^ (#S - #a)) * (q ^ #b * (1 - q) ^ (#T - #b))
          else 0 := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        rw [mem_powerset] at ha hb
        have hadj : ∀ x ∈ pairs n, (graphOfPairs (a ∪ b)).Adj x.1 x.2 ↔ x ∈ a ∪ b := fun x hx =>
          graphOfPairs_adj_iff_mem (union_subset (ha.trans hSP) (hb.trans hTP)) hx
        have h1 : {x ∈ S | (graphOfPairs (a ∪ b)).Adj x.1 x.2} = a := by
          rw [filter_congr fun x hx => hadj x (hSP hx), filter_mem_eq_inter,
            inter_union_distrib_left, inter_eq_right.2 ha,
            disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_right hb hST), union_empty]
        have h2 : {x ∈ T | (graphOfPairs (a ∪ b)).Adj x.1 x.2} = b := by
          rw [filter_congr fun x hx => hadj x (hTP hx), filter_mem_eq_inter,
            inter_union_distrib_left, inter_eq_right.2 hb,
            disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_right ha hST.symm), empty_union]
        rw [h1, h2, subsetWeight_union _ hST ha hb,
          subsetWeight_const (r := p) (fun x hx => by simp [pairWeight, (hS x hx).2]) ha,
          subsetWeight_const (r := q) (fun x hx => by simp [pairWeight, (hT x hx).2]) hb]
    _ = ∑ k ∈ range (#S + 1), ∑ l ∈ range (#T + 1),
          if f k l then binPMF #S p k * binPMF #T q l else 0 := by
        rw [sum_powerset_apply_card (fun k => ∑ b ∈ T.powerset,
          if f k #b then (p ^ k * (1 - p) ^ (#S - k)) * (q ^ #b * (1 - q) ^ (#T - #b)) else 0)]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_powerset_apply_card (fun l =>
          if f k l then (p ^ k * (1 - p) ^ (#S - k)) * (q ^ l * (1 - q) ^ (#T - l)) else 0),
          smul_sum]
        refine sum_congr rfl fun l _ => ?_
        simp only [binPMF, nsmul_eq_mul]
        split_ifs <;> ring

theorem sortPair_injective_of_ne {j u v : Fin n} (hu : u ≠ j) (hv : v ≠ j)
    (h : sortPair j u = sortPair j v) : u = v := by
  unfold sortPair at h
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h
  · exact h.2
  · exact absurd h.1.symm hv
  · exact absurd h.1 hu
  · exact h.1

theorem adj_sortPair (G : SimpleGraph (Fin n)) (j u : Fin n) :
    G.Adj (sortPair j u).1 (sortPair j u).2 ↔ G.Adj j u := by
  unfold sortPair
  split_ifs
  · rfl
  · exact G.adj_comm u j

open Classical in
/-- The numbers of neighbours of a vertex `j` in two disjoint sets of vertices, `S` in the community
of `j` and `T` in the other one, are independent binomial variables `Bin(|S|, p)` and
`Bin(|T|, q)`. -/
theorem condProb_nbrs {p q : ℝ} (σ : Fin n → Bool) (j : Fin n) (S T : Finset (Fin n)) (hjS : j ∉ S)
    (hS : ∀ u ∈ S, σ u = σ j) (hT : ∀ u ∈ T, σ u ≠ σ j) (f : ℕ → ℕ → Prop) :
    condProb p q σ (fun G => f #{u ∈ S | G.Adj j u} #{u ∈ T | G.Adj j u}) =
      ∑ k ∈ range (#S + 1), ∑ l ∈ range (#T + 1),
        if f k l then binPMF #S p k * binPMF #T q l else 0 := by
  classical
  have hjT : j ∉ T := fun h => hT j h rfl
  have hinjS : Set.InjOn (sortPair j) S := fun u hu v hv h =>
    sortPair_injective_of_ne (j := j) (by rintro rfl; exact hjS hu) (by rintro rfl; exact hjS hv) h
  have hinjT : Set.InjOn (sortPair j) T := fun u hu v hv h =>
    sortPair_injective_of_ne (j := j) (by rintro rfl; exact hjT hu) (by rintro rfl; exact hjT hv) h
  have hcard : ∀ (U : Finset (Fin n)) (hU : Set.InjOn (sortPair j) U) (G : SimpleGraph (Fin n)),
      #{x ∈ U.image (sortPair j) | G.Adj x.1 x.2} = #{u ∈ U | G.Adj j u} := by
    intro U hU G
    rw [filter_image, card_image_of_injOn (fun u hu v hv h => hU (mem_filter.1 hu).1
      (mem_filter.1 hv).1 h)]
    congr 1
    ext u
    simp only [mem_filter, adj_sortPair]
  have key := condProb_counts (p := p) (q := q) σ (S.image (sortPair j))
    (T.image (sortPair j)) ?_ ?_ ?_ f
  · rw [card_image_of_injOn hinjS, card_image_of_injOn hinjT] at key
    rw [← key]
    unfold condProb
    refine sum_congr rfl fun G _ => ?_
    simp only [hcard S hinjS G, hcard T hinjT G]
  · rw [disjoint_left]
    intro x hxS hxT
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hxS
    obtain ⟨v, hv, hvu⟩ := mem_image.1 hxT
    have := sortPair_injective_of_ne (j := j) (by rintro rfl; exact hjT hv)
      (by rintro rfl; exact hjS hu) hvu
    exact hT v hv (this ▸ hS u hu)
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    have hne : j ≠ u := fun h => hjS (h ▸ hu)
    refine ⟨mem_pairs.1 (sortPair_mem_pairs hne), ?_⟩
    have := sortPair_symm (g := fun a b => decide (σ a = σ b))
      (fun a b => by simp [eq_comm]) j u
    simp only [decide_eq_decide] at this
    rw [this]; exact (hS u hu).symm
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    have hne : j ≠ u := fun h => hjT (h ▸ hu)
    refine ⟨mem_pairs.1 (sortPair_mem_pairs hne), ?_⟩
    have := sortPair_symm (g := fun a b => decide (σ a = σ b))
      (fun a b => by simp [eq_comm]) j u
    simp only [decide_eq_decide] at this
    rw [Ne, this]; exact fun h => hT u hu h.symm

/-- Probabilities are monotone in the event. -/
theorem condProb_mono {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) {E E' : SimpleGraph (Fin n) → Prop} (h : ∀ G, E G → E' G) :
    condProb p q σ E ≤ condProb p q σ E' := by
  classical
  unfold condProb
  refine sum_le_sum fun G _ => ?_
  have := graphProb_nonneg hp hq σ G
  split_ifs with h1 h2 <;> first | exact le_rfl | exact this | exact absurd (h G h1) h2

/-- Probabilities are nonnegative. -/
theorem condProb_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (E : SimpleGraph (Fin n) → Prop) : 0 ≤ condProb p q σ E := by
  classical
  unfold condProb
  refine sum_nonneg fun G _ => ?_
  split_ifs
  · exact graphProb_nonneg hp hq σ G
  · exact le_rfl

/-- Probabilities are at most `1`. -/
theorem condProb_le_one {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (E : SimpleGraph (Fin n) → Prop) : condProb p q σ E ≤ 1 := by
  rw [← condProb_true (p := p) (q := q) σ]
  exact condProb_mono hp hq σ fun _ _ => trivial

/-- The probability of an event and of its complement add up to `1`. -/
theorem condProb_add_condProb_not (p q : ℝ) (σ : Fin n → Bool) (E : SimpleGraph (Fin n) → Prop) :
    condProb p q σ E + condProb p q σ (fun G => ¬ E G) = 1 := by
  classical
  rw [← condProb_true (p := p) (q := q) σ]
  unfold condProb
  rw [← sum_add_distrib]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : E G <;> simp [h]

/-- The union bound for two events. -/
theorem condProb_or_le {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (E E' : SimpleGraph (Fin n) → Prop) :
    condProb p q σ (fun G => E G ∨ E' G) ≤ condProb p q σ E + condProb p q σ E' := by
  classical
  unfold condProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun G _ => ?_
  have := graphProb_nonneg hp hq σ G
  by_cases h1 : E G <;> by_cases h2 : E' G <;> simp [h1, h2, this]

/-- The union bound over a finite family of events. -/
theorem condProb_exists_le {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) {ι : Type*} (s : Finset ι) (E : ι → SimpleGraph (Fin n) → Prop) :
    condProb p q σ (fun G => ∃ i ∈ s, E i G) ≤ ∑ i ∈ s, condProb p q σ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, false_and, exists_false, sum_empty]
    unfold condProb; simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    calc condProb p q σ (fun G => ∃ i ∈ insert a s, E i G)
        = condProb p q σ (fun G => E a G ∨ ∃ i ∈ s, E i G) := by
          congr 1; funext G; simp only [mem_insert, exists_eq_or_imp]
      _ ≤ condProb p q σ (E a) + condProb p q σ (fun G => ∃ i ∈ s, E i G) :=
          condProb_or_le hp hq σ _ _
      _ ≤ _ := by linarith

/-- `P(E ∧ E') ≥ P(E) + P(E') - 1`. -/
theorem condProb_and_ge {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) (E E' : SimpleGraph (Fin n) → Prop) :
    condProb p q σ E + condProb p q σ E' - 1 ≤ condProb p q σ (fun G => E G ∧ E' G) := by
  have h1 := condProb_add_condProb_not p q σ E
  have h2 := condProb_add_condProb_not p q σ E'
  have h3 := condProb_add_condProb_not p q σ (fun G => E G ∧ E' G)
  have h4 := condProb_or_le hp hq σ (fun G => ¬ E G) (fun G => ¬ E' G)
  have h5 : condProb p q σ (fun G => ¬ (E G ∧ E' G)) ≤
      condProb p q σ (fun G => ¬ E G ∨ ¬ E' G) :=
    condProb_mono hp hq σ fun G h => not_and_or.1 h
  linarith

/-- The clamping of `edgeProb` changes nothing for `n` large. -/
theorem edgeProb_eventually_eq (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, edgeProb c n = c * Real.log n / n := by
  have h0 : Filter.Tendsto (fun n : ℕ => c * (Real.log n / n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa using h.const_mul c
  filter_upwards [(h0.eventually (gt_mem_nhds zero_lt_one))] with n hn
  rw [edgeProb, min_eq_right]
  rw [mul_div_assoc]
  exact hn.le

/-- `edgeProb` is monotone in the constant, for `c ≥ 0`. -/
theorem edgeProb_mono_of_le {c c' : ℝ} (h : c ≤ c') (n : ℕ) :
    edgeProb c n ≤ edgeProb c' n := by
  unfold edgeProb
  refine min_le_min le_rfl ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg n)

/-- `edgeProb c n` is a probability for `c ≥ 0`. -/
theorem edgeProb_mem_Icc {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : edgeProb c n ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 ≤ c * Real.log n / n := by
    apply div_nonneg _ (Nat.cast_nonneg n)
    exact mul_nonneg hc (Real.log_natCast_nonneg n)
  exact ⟨le_min zero_le_one h, min_le_left _ _⟩

theorem mem_commA {m : ℕ} {v : Fin (2 * m)} : v ∈ commA m ↔ stdLabelling m v = true := by
  simp [commA]

theorem mem_commB {m : ℕ} {v : Fin (2 * m)} : v ∈ commB m ↔ stdLabelling m v = false := by
  simp [commB]

theorem card_commA (m : ℕ) : #(commA m) = m := by
  simp only [commA, stdLabelling, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

theorem card_commB (m : ℕ) : #(commB m) = m := by
  simp only [commB, stdLabelling, decide_eq_false_iff_not, not_lt]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
    (fun v : Fin (2 * m) => v.val < m)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  simp only [not_lt] at h
  omega

theorem commA_union_commB (m : ℕ) : commA m ∪ commB m = univ := by
  ext v
  simp only [mem_union, mem_commA, mem_commB, mem_univ, iff_true]
  cases stdLabelling m v <;> simp

theorem disjoint_commA_commB (m : ℕ) : Disjoint (commA m) (commB m) := by
  rw [disjoint_left]
  intro v hA hB
  rw [mem_commA] at hA
  rw [mem_commB] at hB
  rw [hA] at hB
  exact Bool.noConfusion hB

/-- The probabilities of the model are at most `1`. -/
theorem sbmProb_le_one {m : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (E : (Fin (2 * m) → Bool) → SimpleGraph (Fin (2 * m)) → Prop) :
    sbmProb (2 * m) p q E ≤ 1 := by
  have hpos : (0 : ℝ) < #(balancedLabellings (2 * m)) := by
    exact_mod_cast card_pos.2 ⟨_, stdLabelling_mem m⟩
  rw [sbmProb_eq_sum_condProb, div_le_iff₀ hpos, one_mul]
  calc _ ≤ ∑ _σ ∈ balancedLabellings (2 * m), (1 : ℝ) :=
        sum_le_sum fun σ _ => condProb_le_one hp hq σ _
    _ = _ := by simp

end Abbe2016
