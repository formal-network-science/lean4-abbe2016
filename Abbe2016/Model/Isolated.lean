module

public import Abbe2016.Model.Asymptotics

/-! # Isolated vertices, by the second moment method

An event that depends on a set of pairs, its independence from an event that depends on a disjoint
set of pairs (`condProb_and_of_disjoint`), and the second moment method for the number of the
vertices of a community that have no neighbour in given sets of vertices
(`condProb_exists_isolated_ge`). At `α = 2` and `β = 0`, the expected number of isolated vertices of
a community is bounded below (`isolated_mean_at_two`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

variable {n : ℕ}

/-- In the graph of a set `s` of pairs, the pair `x` is an edge exactly when `x ∈ s`. -/
theorem graphOfPairs_adj_iff_mem {s : Finset (Fin n × Fin n)} (hs : s ⊆ pairs n)
    {x : Fin n × Fin n} (hx : x ∈ pairs n) : (graphOfPairs s).Adj x.1 x.2 ↔ x ∈ s := by
  have := congrArg (x ∈ ·) (edgePairs_graphOfPairs hs)
  simp only [mem_edgePairs, eq_iff_iff] at this
  rw [← this]
  exact ⟨fun h => ⟨mem_pairs.1 hx, h⟩, fun h => h.2⟩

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

/-- The probability that no pair of `P` is an edge is `∏_{x ∈ P} (1 - w(x))`. -/
theorem condProb_noEdges (p q : ℝ) (σ : Fin n → Bool) {P : Finset (Fin n × Fin n)}
    (hP : P ⊆ pairs n) :
    condProb p q σ (fun G => ∀ x ∈ P, ¬ G.Adj x.1 x.2) = ∏ x ∈ P, (1 - pairWeight p q σ x) := by
  classical
  rw [condProb_eq_sum_powerset p q σ hP _ (fun G G' h => by
    constructor
    · intro hG x hx; rw [← h x hx]; exact hG x hx
    · intro hG x hx; rw [h x hx]; exact hG x hx)]
  rw [sum_eq_single (∅ : Finset (Fin n × Fin n))]
  · have h0 : ∀ x ∈ P, ¬ (graphOfPairs (∅ : Finset (Fin n × Fin n))).Adj x.1 x.2 := by
      intro x hx
      rw [graphOfPairs_adj_iff_mem (empty_subset _) (hP hx)]
      exact notMem_empty x
    rw [ite_eq_left h0]
    simp [subsetWeight]
  · intro a ha hne
    rw [mem_powerset] at ha
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
    have h1 : ¬ ∀ x ∈ P, ¬ (graphOfPairs a).Adj x.1 x.2 := fun h =>
      h x (ha hx) ((graphOfPairs_adj_iff_mem (ha.trans hP) (hP (ha hx))).2 hx)
    simp only [h1, ↓reduceIte]
  · intro h; exact absurd (empty_mem_powerset P) h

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

open Classical in
/-- The pairs `u < v` with one vertex in `U` and the other in `V`. -/
noncomputable def pairsBetween (U V : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (pairs n).filter fun x => (x.1 ∈ U ∧ x.2 ∈ V) ∨ (x.1 ∈ V ∧ x.2 ∈ U)

theorem pairsBetween_subset (U V : Finset (Fin n)) : pairsBetween U V ⊆ pairs n := by
  classical
  exact filter_subset _ _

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

theorem mem_pairsBetween {U V : Finset (Fin n)} {x : Fin n × Fin n} :
    x ∈ pairsBetween U V ↔ x.1 < x.2 ∧ ((x.1 ∈ U ∧ x.2 ∈ V) ∨ (x.1 ∈ V ∧ x.2 ∈ U)) := by
  classical
  simp [pairsBetween]

open Classical in
/-- The second moment method (Cauchy-Schwarz): for events `E_i`, `i ∈ s`, and `X` the number of
those that occur, `E[X]² ≤ E[X²] P(X > 0)`. -/
theorem condProb_second_moment {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) {ι : Type*} (s : Finset ι) (E : ι → SimpleGraph (Fin n) → Prop) :
    (∑ i ∈ s, condProb p q σ (E i)) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ s, condProb p q σ (fun G => E i G ∧ E j G)) *
        condProb p q σ (fun G => ∃ i ∈ s, E i G) := by
  classical
  set g : SimpleGraph (Fin n) → ℝ := fun G => graphProb p q σ G with hg
  set X : SimpleGraph (Fin n) → ℝ := fun G => ∑ i ∈ s, if E i G then (1 : ℝ) else 0 with hX
  have hg0 : ∀ G, 0 ≤ g G := fun G => graphProb_nonneg hp hq σ G
  have hX0 : ∀ G, 0 ≤ X G := fun G => sum_nonneg fun i _ => by split_ifs <;> norm_num
  have h1 : ∑ i ∈ s, condProb p q σ (E i) = ∑ G, g G * X G := by
    unfold condProb
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    rw [hX, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hg]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, condProb p q σ (fun G => E i G ∧ E j G) =
      ∑ G, g G * X G ^ 2 := by
    have hpt : ∀ i j, condProb p q σ (fun G => E i G ∧ E j G) =
        ∑ G, g G * ((if E i G then (1 : ℝ) else 0) * (if E j G then (1 : ℝ) else 0)) := by
      intro i j
      unfold condProb
      refine sum_congr rfl fun G _ => ?_
      by_cases h1 : E i G <;> by_cases h2 : E j G <;> simp [h1, h2, hg]
    simp_rw [hpt]
    calc ∑ i ∈ s, ∑ j ∈ s, ∑ G,
          g G * ((if E i G then (1 : ℝ) else 0) * (if E j G then (1 : ℝ) else 0))
        = ∑ i ∈ s, ∑ G, ∑ j ∈ s,
          g G * ((if E i G then (1 : ℝ) else 0) * (if E j G then (1 : ℝ) else 0)) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ G, ∑ i ∈ s, ∑ j ∈ s,
          g G * ((if E i G then (1 : ℝ) else 0) * (if E j G then (1 : ℝ) else 0)) := sum_comm
      _ = ∑ G, g G * X G ^ 2 := by
          refine sum_congr rfl fun G _ => ?_
          rw [hX, sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
  rw [h1, h2]
  unfold condProb
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun G _ => mul_nonneg (hg0 G) (sq_nonneg _))
    (fun G _ => by split_ifs; exacts [graphProb_nonneg hp hq σ G, le_rfl]) fun G _ => ?_
  by_cases hE : ∃ i ∈ s, E i G
  · simp only [hE, ↓reduceIte, hg]
    ring_nf
    exact le_rfl
  · have : X G = 0 := by
      rw [hX]
      refine sum_eq_zero fun i hi => ?_
      simp only [show ¬ E i G from fun h => hE ⟨i, hi, h⟩, ↓reduceIte]
    simp [this]

/-- Two sorted pairs are equal only for the same two vertices. -/
theorem sortPair_eq_sortPair {a b c d : Fin n} (h : sortPair a b = sortPair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sortPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

open Classical in
/-- The probability that the vertex `i` has no neighbour in `S ∪ T`, where `S` is in its
community and `T` in the other one: `(1 - p)^{|S|} (1 - q)^{|T|}`. -/
theorem condProb_isolated {p q : ℝ} (σ : Fin n → Bool) (i : Fin n) (S T : Finset (Fin n))
    (hiS : i ∉ S) (hS : ∀ u ∈ S, σ u = σ i) (hT : ∀ u ∈ T, σ u ≠ σ i) :
    condProb p q σ (fun G => ∀ u ∈ S ∪ T, ¬ G.Adj i u) = (1 - p) ^ #S * (1 - q) ^ #T := by
  classical
  have hev : (fun G : SimpleGraph (Fin n) => ∀ u ∈ S ∪ T, ¬ G.Adj i u) =
      fun G => (fun k l : ℕ => k = 0 ∧ l = 0) #{u ∈ S | G.Adj i u} #{u ∈ T | G.Adj i u} := by
    funext G
    simp only [card_eq_zero, filter_eq_empty_iff, mem_union, eq_iff_iff]
    constructor
    · intro h; exact ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩
    · rintro ⟨h1, h2⟩ u (hu | hu)
      · exact h1 hu
      · exact h2 hu
  rw [hev]
  refine (condProb_nbrs σ i S T hiS hS hT (fun k l => k = 0 ∧ l = 0)).trans ?_
  rw [sum_eq_single 0, sum_eq_single 0]
  · simp [binPMF]
  · intro l _ hl; simp [hl]
  · intro h; simp at h
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    simp [hk]
  · intro h; simp at h

open Classical in
/-- **Isolated vertices, second moment** (the standard argument; the paper gives none): for a
set `C` of vertices of one community and a set `D` of the other one, let `X` be the number of
vertices of `C` with no neighbour in `C ∪ D`, and `μ = E[X] = |C| (1 - p)^{|C| - 1} (1 - q)^{|D|}`.
Two distinct vertices `i, j ∈ C` are isolated with probability `P(i) P(j | i)`, where the second
factor omits the pair `ij`: the events depend on disjoint sets of pairs. So
`E[X²] ≤ μ + μ²/(1 - p)`, and the second moment method gives `μ (1 - p) ≤ (1 - p + μ) P(X > 0)`. -/
theorem condProb_exists_isolated_ge {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp1 : p < 1) (σ : Fin n → Bool) {C D : Finset (Fin n)} {b : Bool}
    (hC : ∀ u ∈ C, σ u = b) (hD : ∀ u ∈ D, σ u ≠ b) :
    (#C * ((1 - p) ^ (#C - 1) * (1 - q) ^ #D)) * (1 - p) ≤
      ((1 - p) + #C * ((1 - p) ^ (#C - 1) * (1 - q) ^ #D)) *
        condProb p q σ (fun G => ∃ i ∈ C, ∀ u ∈ C ∪ D, ¬ G.Adj i u) := by
  classical
  set k := #C with hk
  set P₁ := (1 - p) ^ (k - 1) * (1 - q) ^ #D with hP₁
  set P₂ := (1 - p) ^ (k - 2) * (1 - q) ^ #D with hP₂
  set E : Fin n → SimpleGraph (Fin n) → Prop := fun i G => ∀ u ∈ C ∪ D, ¬ G.Adj i u with hE
  have h1p : 0 < 1 - p := by linarith
  have hP₁0 : 0 ≤ P₁ := mul_nonneg (pow_nonneg h1p.le _) (pow_nonneg (by linarith [hq.2]) _)
  have hP₂0 : 0 ≤ P₂ := mul_nonneg (pow_nonneg h1p.le _) (pow_nonneg (by linarith [hq.2]) _)
  have hDb : ∀ i ∈ C, ∀ u ∈ D, σ u ≠ σ i := fun i hi u hu => by rw [hC i hi]; exact hD u hu
  have hiD : ∀ i ∈ C, i ∉ D := fun i hi h => hD i h (hC i hi)
  -- one vertex
  have hE1 : ∀ i ∈ C, condProb p q σ (E i) = P₁ := by
    intro i hi
    have hev : E i = fun G => ∀ u ∈ C.erase i ∪ D, ¬ G.Adj i u := by
      funext G
      simp only [hE, mem_union, mem_erase, eq_iff_iff]
      constructor
      · rintro h u (⟨-, hu⟩ | hu)
        · exact h u (Or.inl hu)
        · exact h u (Or.inr hu)
      · rintro h u (hu | hu)
        · by_cases hui : u = i
          · subst hui; exact G.irrefl
          · exact h u (Or.inl ⟨hui, hu⟩)
        · exact h u (Or.inr hu)
    rw [hev, condProb_isolated σ i _ D (notMem_erase i C)
      (fun u hu => by rw [hC u (mem_of_mem_erase hu), hC i hi]) (hDb i hi), card_erase_of_mem hi]
  -- two vertices: independent events on disjoint sets of pairs
  have hE2 : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → condProb p q σ (fun G => E i G ∧ E j G) = P₁ * P₂ := by
    intro i hi j hj hij
    set S' := (C.erase j).erase i with hS'
    have hiS' : i ∉ S' := notMem_erase i _
    have hjS' : j ∉ S' := fun h => notMem_erase j C (mem_of_mem_erase h)
    have hev : (fun G => E i G ∧ E j G) = fun G => E i G ∧ ∀ u ∈ S' ∪ D, ¬ G.Adj j u := by
      funext G
      simp only [hE, eq_iff_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun u hu => h2 u ?_⟩
        rcases mem_union.1 hu with hu | hu
        · exact mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hu))
        · exact mem_union_right _ hu
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun u hu => ?_⟩
        by_cases huj : u = j
        · subst huj; exact G.irrefl
        by_cases hui : u = i
        · subst hui; exact fun h => h1 j (mem_union_left _ hj) h.symm
        rcases mem_union.1 hu with hu | hu
        · exact h2 u (mem_union_left _ (mem_erase.2 ⟨hui, mem_erase.2 ⟨huj, hu⟩⟩))
        · exact h2 u (mem_union_right _ hu)
    have hdisj : Disjoint (pairsBetween {i} (C ∪ D)) (pairsBetween {j} (S' ∪ D)) := by
      rw [disjoint_left]
      intro x hx hx'
      simp only [mem_pairsBetween, mem_singleton] at hx hx'
      have hiN : i ∉ S' ∪ D := fun h => (mem_union.1 h).elim hiS' (hiD i hi)
      rcases hx.2 with ⟨h1, -⟩ | ⟨-, h1⟩ <;> rcases hx'.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact hij (h1.symm.trans h2)
      · exact hiN (h1 ▸ h2)
      · exact hiN (h1 ▸ h3)
      · exact hij (h1.symm.trans h3)
    rw [hev, condProb_and_of_disjoint p q σ (pairsBetween_subset _ _)
      (pairsBetween_subset _ _) hdisj (E i) (fun G => ∀ u ∈ S' ∪ D, ¬ G.Adj j u)
      (fun G G' h => by
        simp only [hE]
        exact forall₂_congr fun u hu =>
          not_congr (adj_iff_of_agree h (mem_singleton_self i) hu))
      (fun G G' h => forall₂_congr fun u hu =>
          not_congr (adj_iff_of_agree h (mem_singleton_self j) hu)),
      hE1 i hi, condProb_isolated σ j S' D hjS'
        (fun u hu => by
          rw [hC u (mem_of_mem_erase (mem_of_mem_erase hu)), hC j hj]) (hDb j hj)]
    have hcard : #S' = k - 2 := by
      rw [hS', card_erase_of_mem (mem_erase.2 ⟨hij, hi⟩), card_erase_of_mem hj]
      omega
    rw [hcard]
  have hsum1 : ∑ i ∈ C, condProb p q σ (E i) = k * P₁ := by
    rw [sum_congr rfl hE1, sum_const, nsmul_eq_mul]
  have hsum2 : ∑ i ∈ C, ∑ j ∈ C, condProb p q σ (fun G => E i G ∧ E j G) =
      k * (P₁ + ((k - 1 : ℕ) : ℝ) * (P₁ * P₂)) := by
    have : ∀ i ∈ C, ∑ j ∈ C, condProb p q σ (fun G => E i G ∧ E j G) =
        P₁ + ((k - 1 : ℕ) : ℝ) * (P₁ * P₂) := by
      intro i hi
      rw [← add_sum_erase C _ hi]
      simp only [and_self]
      rw [hE1 i hi, sum_congr rfl fun j hj => hE2 i hi j (mem_of_mem_erase hj)
        (ne_of_mem_erase hj).symm, sum_const, nsmul_eq_mul, card_erase_of_mem hi]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  -- `(1 - p) k (k - 1) P₁ P₂ ≤ (k P₁)²`
  have hkey : (1 - p) * (k * (((k - 1 : ℕ) : ℝ) * (P₁ * P₂))) ≤ (k * P₁) ^ 2 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : (k : ℝ) * ((k - 1 : ℕ) : ℝ) = 0 := by
        interval_cases k <;> simp
      calc (1 - p) * (k * (((k - 1 : ℕ) : ℝ) * (P₁ * P₂)))
          = (1 - p) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * (P₁ * P₂) := by ring
        _ = 0 := by rw [this]; ring
        _ ≤ _ := sq_nonneg _
    · have hP : P₁ = (1 - p) * P₂ := by
        rw [hP₁, hP₂, show k - 1 = (k - 2) + 1 by omega, pow_succ]
        ring
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ k := by
        exact_mod_cast Nat.sub_le k 1
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc (1 - p) * (k * (((k - 1 : ℕ) : ℝ) * (P₁ * P₂)))
          = k * ((k - 1 : ℕ) : ℝ) * (P₁ * ((1 - p) * P₂)) := by ring
        _ = k * ((k - 1 : ℕ) : ℝ) * P₁ ^ 2 := by rw [← hP]; ring
        _ ≤ k * k * P₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 hk0) (sq_nonneg _)
        _ = (k * P₁) ^ 2 := by ring
  have hsm := condProb_second_moment hp hq σ C E
  rw [hsum1, hsum2] at hsm
  set P := condProb p q σ (fun G => ∃ i ∈ C, E i G) with hPdef
  have hP0 : 0 ≤ P := condProb_nonneg hp hq σ _
  set μ := k * P₁ with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hP₁0
  -- `μ² (1 - p) ≤ ((1 - p) μ + μ²) P`
  have h3 : μ ^ 2 * (1 - p) ≤ ((1 - p) * μ + μ ^ 2) * P := by
    have h4 : μ ^ 2 * (1 - p) ≤ (1 - p) * (k * (P₁ + ((k - 1 : ℕ) : ℝ) * (P₁ * P₂))) * P := by
      calc μ ^ 2 * (1 - p) ≤ (k * (P₁ + ((k - 1 : ℕ) : ℝ) * (P₁ * P₂)) * P) * (1 - p) :=
            mul_le_mul_of_nonneg_right hsm h1p.le
        _ = _ := by ring
    have h5 : (1 - p) * (k * (P₁ + ((k - 1 : ℕ) : ℝ) * (P₁ * P₂))) ≤ (1 - p) * μ + μ ^ 2 := by
      have : (1 - p) * (k * (P₁ + ((k - 1 : ℕ) : ℝ) * (P₁ * P₂))) =
          (1 - p) * μ + (1 - p) * (k * (((k - 1 : ℕ) : ℝ) * (P₁ * P₂))) := by
        rw [hμ]; ring
      rw [this]
      linarith [hkey]
    exact h4.trans (mul_le_mul_of_nonneg_right h5 hP0)
  rcases hμ0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [zero_mul, add_zero]; exact mul_nonneg h1p.le hP0
  · have : μ * (μ * (1 - p)) ≤ μ * (((1 - p) + μ) * P) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- `exp(-k x - 2 k x²) ≤ (1 - x)^k` for `x ≤ 1/2`, from `log(1 - x) ≥ -x/(1 - x)`. -/
theorem exp_le_one_sub_pow {x : ℝ} (hx : x ≤ 1 / 2) (k : ℕ) :
    exp (-(k * x) - 2 * k * x ^ 2) ≤ (1 - x) ^ k := by
  have h1x : 0 < 1 - x := by linarith
  have hne : (1 : ℝ) - x ≠ 0 := h1x.ne'
  have hlog : -x - 2 * x ^ 2 ≤ log (1 - x) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1x
    have h2 : 1 - (1 - x)⁻¹ - (-x - 2 * x ^ 2) = x ^ 2 * (1 - 2 * x) / (1 - x) := by
      field_simp
      ring
    have h3 : 0 ≤ x ^ 2 * (1 - 2 * x) / (1 - x) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) h1x.le
    linarith
  have h : exp (-x - 2 * x ^ 2) ≤ 1 - x :=
    calc exp (-x - 2 * x ^ 2) ≤ exp (log (1 - x)) := exp_le_exp.2 hlog
      _ = 1 - x := exp_log h1x
  calc exp (-(k * x) - 2 * k * x ^ 2) = exp (-x - 2 * x ^ 2) ^ k := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ (1 - x) ^ k := pow_le_pow_left₀ (exp_pos _).le h k

/-- At `α = 2`, `β = 0`: `p = log(2m)/m ≤ 1/2` and the expected number of isolated vertices of a
community, `μ = m (1 - p)^{m - 1} ≥ (1/2) e^{-2 log²(2m)/m}`, is at least `1/6`, for `m` large. -/
theorem isolated_mean_at_two : ∀ᶠ m : ℕ in atTop,
    edgeProb 2 (2 * m) ≤ 1 / 2 ∧ 1 / 6 ≤ (m : ℝ) * (1 - edgeProb 2 (2 * m)) ^ (m - 1) := by
  have hL2 : Tendsto (fun m : ℕ => log (2 * m : ℝ) ^ 2 / m) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, add_zero]
    congr 1
    ring
  filter_upwards [edgeProb_two_mul_eventually_eq 2,
    (tendsto_edgeProb_two_mul 2).eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hL2.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    eventually_ge_atTop 1] with m hp hp2 hL hm
  refine ⟨hp2, ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 - edgeProb 2 (2 * m)) ^ m ≤ (1 - edgeProb 2 (2 * m)) ^ (m - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith [(edgeProb_mem_Icc (c := 2) (by norm_num)
      (2 * m)).1]) (Nat.sub_le m 1)
  have h2 := exp_le_one_sub_pow hp2 m
  rw [hp] at h1 h2
  set L := log (2 * m : ℝ) with hLdef
  have hexpL : exp L = 2 * m := exp_log (by positivity)
  have he : -(m * (2 * L / (2 * m))) - 2 * m * (2 * L / (2 * m)) ^ 2 =
      -L + -(2 * (L ^ 2 / m)) := by
    field_simp
    ring
  rw [he, exp_add] at h2
  have he1 : exp (-1 : ℝ) ≥ 1 / 3 := by
    rw [exp_neg, ge_iff_le, one_div, inv_le_inv₀ (by norm_num) (exp_pos 1)]
    have := Real.exp_one_lt_d9
    linarith
  have he2 : exp (-1 : ℝ) ≤ exp (-(2 * (L ^ 2 / m))) := exp_le_exp.2 (by linarith)
  have hexpL' : exp (-L) = 1 / (2 * m) := by rw [exp_neg, hexpL, one_div]
  rw [hexpL'] at h2
  rw [hp]
  calc (1 : ℝ) / 6 ≤ m * (1 / (2 * m) * exp (-(2 * (L ^ 2 / m)))) := by
        rw [show (m : ℝ) * (1 / (2 * m) * exp (-(2 * (L ^ 2 / m)))) =
          exp (-(2 * (L ^ 2 / m))) / 2 by field_simp]
        linarith
    _ ≤ m * (1 - 2 * L / (2 * m)) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) hm0.le

end Abbe2016
