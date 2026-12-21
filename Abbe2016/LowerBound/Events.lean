module

public import Abbe2016.Tail.Lemma4
public import Abbe2016.Model.Likelihood
public import Abbe2016.External.ErdosRenyi1959.Isolated
public import Abbe2016.External.MitzenmacherUpfal2005.Chernoff

/-! # Section V: the information-theoretic lower bound

The events of Eq. (2) and the probability `ρ(n)` of Eq. (3), for the standard labelling of
`Fin (2 m)` (`n = 2m`; `A` is its first half, `B` its second half), Lemmas 1, 2, 3 and 10, the
steps (7) and (8) of the proof of Theorem 1, and Theorem 1 itself given the standard labelling;
`Abbe2016.MainResults` transfers it to the model with a uniform labelling.

`H` is the set of the first `⌈n / γ(n)⌉` vertices of `A` (the paper's "fixed subset of `A` of
size `n / γ(n)`", whose size is not an integer; rounded up, so that `ρ |H| ≥ ρ n / γ(n)` as in
the proof of Lemma 3), `γ(n) = log³ n` and `δ(n) = log n / log log n`.
Lemmas 2 and 10 hold for `n` large, which the paper's proof of Lemma 10 assumes but its statement
omits: `P(Δ) ≥ 9/10` fails for some `n` with `α` large. The events are those of the graph with
the standard labelling, and `P` is the probability given that labelling (`condProb`).

Lemma 1's proof swaps a vertex of `A` with more neighbours in `B` than in `A` and a vertex of `B`
with more neighbours in `A` than in `B`. When the two are joined by an edge, the swap may leave the
cut unchanged: the likelihood of the swapped partition is at least that of the true one, which is a
failure of maximum likelihood as `MLFails` defines it (`eventFA_and_eventFB_imp`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `γ(n) = log³ n`. -/
noncomputable def gammaN (n : ℕ) : ℝ := log n ^ 3

/-- `δ(n) = log n / log log n`. -/
noncomputable def deltaN (n : ℕ) : ℝ := log n / log (log n)

/-- `H`: the first `⌈n / γ(n)⌉` vertices of `A` (at most `m` of them). -/
noncomputable def setH (m : ℕ) : Finset (Fin (2 * m)) :=
  {v | v.val < min m ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊}

open Classical in
/-- The number of neighbours of `j` in the set `S`. -/
noncomputable def nbrsIn {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin n) (S : Finset (Fin n)) : ℕ :=
  #{u ∈ S | G.Adj j u}

/-- `F_A`: some vertex of `A` has more neighbours in `B` than in `A`. -/
def EventFA (m : ℕ) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  ∃ i ∈ commA m, nbrsIn G i (commA m) < nbrsIn G i (commB m)

/-- `F_B`: some vertex of `B` has more neighbours in `A` than in `B`. -/
def EventFB (m : ℕ) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  ∃ i ∈ commB m, nbrsIn G i (commB m) < nbrsIn G i (commA m)

/-- `Δ`: no vertex of `H` has at least `δ(n)` neighbours in `H`. -/
def EventDelta (m : ℕ) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  ∀ j ∈ setH m, (nbrsIn G j (setH m) : ℝ) < deltaN (2 * m)

/-- `F_H^{(j)}`: the vertex `j` satisfies `E(j, A \ H) + δ(n) ≤ E(j, B)`. -/
def EventFHj (m : ℕ) (j : Fin (2 * m)) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  (nbrsIn G j (commA m \ setH m) : ℝ) + deltaN (2 * m) ≤ nbrsIn G j (commB m)

/-- `F_H = ⋃_{j ∈ H} F_H^{(j)}`. -/
def EventFH (m : ℕ) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  ∃ j ∈ setH m, EventFHj m j G

/-- The probability given the standard labelling, with `p = α log n / n`, `q = β log n / n`. -/
noncomputable def stdProb (α β : ℝ) (m : ℕ) (E : SimpleGraph (Fin (2 * m)) → Prop) : ℝ :=
  condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m) E

/-- Maximum likelihood fails, given the standard labelling. -/
def EventF (α β : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  MLFails (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m) G

/-! ### Lemma 1: the swap of two vertices -/

open Classical in
/-- The cut of `τ`, counted from its community `true`: `E(A_τ, B_τ) = ∑_{u ∈ A_τ} e(u, B_τ)`. -/
private theorem lb_edgesIn_outPairs {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
    edgesIn G (outPairs τ) =
      ∑ u ∈ ({v | τ v = true} : Finset (Fin n)), nbrsIn G u {v | τ v = false} := by
  have h1 : edgesIn G (outPairs τ) = #{x ∈ ({v | τ v = true} : Finset (Fin n)) ×ˢ
      ({v | τ v = false} : Finset (Fin n)) | G.Adj x.1 x.2} := by
    unfold edgesIn
    refine card_bij' (fun x _ => orientPair τ x) (fun y _ => sortPair y.1 y.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [outPairs, mem_filter, mem_pairs] at hx
      simp only [mem_filter, mem_product, mem_univ, true_and, orientPair]
      split_ifs with h
      · exact ⟨⟨h, by cases h1 : τ x.2 <;> simp_all⟩, hx.2⟩
      · exact ⟨⟨by cases h1 : τ x.2 <;> simp_all, by simpa using h⟩, hx.2.symm⟩
    · intro y hy
      simp only [mem_product, mem_filter, mem_univ, true_and] at hy
      have hne : y.1 ≠ y.2 := fun h => by rw [h] at hy; simp_all
      simp only [outPairs, mem_filter]
      refine ⟨⟨sortPair_mem_pairs hne, ?_⟩, (adj_sortPair G y.1 y.2).2 hy.2⟩
      unfold sortPair; split_ifs <;> simp [hy.1.1, hy.1.2]
    · intro x hx
      simp only [outPairs, mem_filter, mem_pairs] at hx
      unfold orientPair
      split_ifs with h
      · exact sortPair_of_lt hx.1.1
      · exact sortPair_of_gt hx.1.1
    · intro y hy
      simp only [mem_product, mem_filter, mem_univ, true_and] at hy
      have hne : y.1 ≠ y.2 := fun h => by rw [h] at hy; simp_all
      unfold orientPair sortPair
      split_ifs with h1 h2 h2 <;> simp_all
  rw [h1, card_filter, sum_product]
  refine sum_congr rfl fun u _ => ?_
  unfold nbrsIn
  rw [card_filter]

open Classical in
/-- `e(u, S ∪ {k}) = e(u, S) + [u ∼ k]` for `k ∉ S`. -/
private theorem lb_nbrsIn_insert {n : ℕ} (G : SimpleGraph (Fin n)) (u k : Fin n)
    {S : Finset (Fin n)} (hk : k ∉ S) :
    nbrsIn G u (insert k S) = nbrsIn G u S + if G.Adj u k then 1 else 0 := by
  unfold nbrsIn
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => hk (mem_filter.1 h').1)]
  · rfl

open Classical in
/-- `e(u, S) = e(u, S \ {k}) + [u ∼ k]` for `k ∈ S`. -/
private theorem lb_nbrsIn_erase {n : ℕ} (G : SimpleGraph (Fin n)) (u k : Fin n) {S : Finset (Fin n)}
    (hk : k ∈ S) : nbrsIn G u S = nbrsIn G u (S.erase k) + if G.Adj u k then 1 else 0 := by
  rw [← lb_nbrsIn_insert G u k (notMem_erase k S), insert_erase hk]

open Classical in
/-- `∑_{u ∈ S} [u ∼ k] = e(k, S)`. -/
private theorem lb_sum_adj {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin n) (S : Finset (Fin n)) :
    ∑ u ∈ S, (if G.Adj u k then 1 else 0) = nbrsIn G k S := by
  unfold nbrsIn
  rw [card_filter]
  refine sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm u k]

/-- A vertex is not its own neighbour: `e(k, S \ {k}) = e(k, S)`. -/
private theorem lb_nbrsIn_self_erase {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin n)
    {S : Finset (Fin n)} (hk : k ∈ S) : nbrsIn G k (S.erase k) = nbrsIn G k S := by
  rw [lb_nbrsIn_erase G k k hk]
  simp

open Classical in
/-- The community `true` of the standard labelling with `i ∈ A` and `j ∈ B` exchanged:
`(A \ {i}) ∪ {j}`. -/
private theorem lb_swap_true {m : ℕ} {i j : Fin (2 * m)} (hi : i ∈ commA m) (hj : j ∈ commB m) :
    ({v | stdLabelling m (Equiv.swap i j v) = true} : Finset (Fin (2 * m))) =
      insert j ((commA m).erase i) := by
  ext v
  simp only [commA, commB, mem_filter, mem_univ, true_and] at hi hj
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, commA]
  by_cases hvi : v = i
  · subst hvi
    simp only [Equiv.swap_apply_left, hj]
    have : v ≠ j := fun h => by rw [h] at hi; simp_all
    simp [this]
  by_cases hvj : v = j
  · subst hvj; simp [hi]
  · rw [Equiv.swap_apply_of_ne_of_ne hvi hvj]; simp [hvi, hvj]

open Classical in
/-- The community `false` of the standard labelling with `i ∈ A` and `j ∈ B` exchanged:
`(B \ {j}) ∪ {i}`. -/
private theorem lb_swap_false {m : ℕ} {i j : Fin (2 * m)} (hi : i ∈ commA m) (hj : j ∈ commB m) :
    ({v | stdLabelling m (Equiv.swap i j v) = false} : Finset (Fin (2 * m))) =
      insert i ((commB m).erase j) := by
  ext v
  simp only [commA, commB, mem_filter, mem_univ, true_and] at hi hj
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, commB]
  by_cases hvi : v = i
  · subst hvi
    simp only [Equiv.swap_apply_left, hj]
    simp
  by_cases hvj : v = j
  · subst hvj; simp [hi, hvi]
  · rw [Equiv.swap_apply_of_ne_of_ne hvi hvj]; simp [hvi, hvj]

open Classical in
/-- The change of the cut when `i ∈ A` and `j ∈ B` are exchanged:
`E(τ) + e(i, B) + e(j, A) = E(σ) + e(i, A) + e(j, B) + 2 [i ∼ j]`. -/
private theorem lb_cut_swap {m : ℕ} (G : SimpleGraph (Fin (2 * m))) {i j : Fin (2 * m)}
    (hi : i ∈ commA m) (hj : j ∈ commB m) :
    edgesIn G (outPairs (stdLabelling m ∘ Equiv.swap i j)) + nbrsIn G i (commB m) +
        nbrsIn G j (commA m) =
      edgesIn G (outPairs (stdLabelling m)) + nbrsIn G i (commA m) + nbrsIn G j (commB m) +
        2 * (if G.Adj i j then 1 else 0) := by
  have hjA : j ∉ (commA m).erase i := fun h => by
    simp only [commA, commB, mem_erase, mem_filter, mem_univ, true_and] at h hj
    rw [h.2] at hj; exact absurd hj (by simp)
  have hiB : i ∉ (commB m).erase j := fun h => by
    simp only [commA, commB, mem_erase, mem_filter, mem_univ, true_and] at h hi
    rw [h.2] at hi; exact absurd hi (by simp)
  rw [lb_edgesIn_outPairs, lb_edgesIn_outPairs]
  simp only [Function.comp_apply]
  rw [lb_swap_true hi hj, lb_swap_false hi hj, sum_insert hjA]
  change _ = ∑ u ∈ commA m, nbrsIn G u (commB m) + _ + _ + _
  rw [← add_sum_erase _ _ hi]
  have e1 : ∀ u ∈ (commA m).erase i, nbrsIn G u (insert i ((commB m).erase j)) =
      nbrsIn G u ((commB m).erase j) + if G.Adj u i then 1 else 0 :=
    fun u _ => lb_nbrsIn_insert G u i hiB
  have e2 : ∀ u ∈ (commA m).erase i, nbrsIn G u (commB m) =
      nbrsIn G u ((commB m).erase j) + if G.Adj u j then 1 else 0 :=
    fun u _ => lb_nbrsIn_erase G u j hj
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib, lb_sum_adj,
    lb_sum_adj, lb_nbrsIn_self_erase G i hi, lb_nbrsIn_insert G j i hiB,
    lb_nbrsIn_self_erase G j hj, lb_nbrsIn_erase G j i hi]
  have hsym : (if G.Adj j i then 1 else 0) = if G.Adj i j then 1 else 0 := by
    simp only [G.adj_comm j i]
  rw [hsym]
  ring

/-- If exchanging `i ∈ A` and `j ∈ B` does not increase the cut, maximum likelihood fails. -/
private theorem lb_mlFails_of_swap {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : p ≤ 1) (G : SimpleGraph (Fin (2 * m))) {i j : Fin (2 * m)} (hi : i ∈ commA m)
    (hj : j ∈ commB m)
    (hcut : edgesIn G (outPairs (stdLabelling m ∘ Equiv.swap i j)) ≤
      edgesIn G (outPairs (stdLabelling m))) :
    MLFails p q (stdLabelling m) G := by
  classical
  have hiA : stdLabelling m i = true := by simpa [commA] using hi
  have hjB : stdLabelling m j = false := by simpa [commB] using hj
  have hbal : stdLabelling m ∘ Equiv.swap i j ∈ balancedLabellings (2 * m) := by
    have hstd := stdLabelling_mem m
    simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hstd ⊢
    simp only [Function.comp_apply]
    rw [lb_swap_true hi hj]
    have hjA : j ∉ (commA m).erase i := fun h => by
      have := (mem_erase.1 h).2
      simp only [commA, mem_filter, mem_univ, true_and] at this
      rw [this] at hjB; exact absurd hjB (by simp)
    rw [card_insert_of_notMem hjA, card_erase_of_mem hi]
    have hpos : 0 < #(commA m) := card_pos.2 ⟨i, hi⟩
    change 2 * #(commA m) = 2 * m at hstd
    omega
  refine ⟨_, hbal, ?_, graphProb_le_of_cut_le hq hqp hp (stdLabelling_mem m) hbal G hcut⟩
  rintro (h | h)
  · have := congrFun h i
    simp only [Function.comp_apply, Equiv.swap_apply_left] at this
    rw [hiA, hjB] at this; exact absurd this (by simp)
  · obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card (s := ({i, j} : Finset (Fin (2 * m))))
      (t := univ) (by
        rw [card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (card_le_two) (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hk
    have := congrFun h k
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2] at this
    cases hs : stdLabelling m k <;> rw [hs] at this <;> simp at this

/-- The deterministic step of Lemma 1: if some vertex of `A` has more neighbours in `B` than in
`A` and some vertex of `B` more neighbours in `A` than in `B`, maximum likelihood fails, for
`0 ≤ q ≤ p ≤ 1`. -/
theorem eventFA_and_eventFB_imp {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : p ≤ 1) (G : SimpleGraph (Fin (2 * m))) (hA : EventFA m G) (hB : EventFB m G) :
    MLFails p q (stdLabelling m) G := by
  classical
  obtain ⟨i, hi, hiAB⟩ := hA
  obtain ⟨j, hj, hjBA⟩ := hB
  refine lb_mlFails_of_swap hm hq hqp hp G hi hj ?_
  have h := lb_cut_swap G hi hj
  have h1 : (if G.Adj i j then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- The probability of a graph does not change when the labelling is complemented. -/
theorem graphProb_compl {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    graphProb p q (fun v => !σ v) G = graphProb p q σ G := by
  unfold graphProb
  refine prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
  simp only [Bool.not_inj_iff]

/-- Reversing the order of the vertices exchanges the two communities of the standard
labelling. -/
theorem stdLabelling_rev {m : ℕ} (v : Fin (2 * m)) :
    stdLabelling m (Fin.rev v) = !stdLabelling m v := by
  simp only [stdLabelling, Fin.val_rev]
  by_cases h : v.val < m
  · simp [h]; omega
  · simp [h]; omega

/-- "By symmetry, the probability of a failure in `B` is also at least `2/3`" (proof of
Lemma 1): `P(F_B) = P(F_A)`. -/
theorem stdProb_eventFB (α β : ℝ) (m : ℕ) :
    stdProb α β m (EventFB m) = stdProb α β m (EventFA m) := by
  classical
  set ς : Equiv.Perm (Fin (2 * m)) := Fin.revPerm with hς
  have hrevA : ∀ v, v ∈ commA m ↔ Fin.rev v ∈ commB m := by
    intro v; simp [commA, commB, stdLabelling_rev]
  have hrevB : ∀ v, v ∈ commB m ↔ Fin.rev v ∈ commA m := by
    intro v; simp [commA, commB, stdLabelling_rev]
  have hadj : ∀ (G : SimpleGraph (Fin (2 * m))) u v,
      (G.map ς.toEmbedding).Adj u v ↔ G.Adj (Fin.rev u) (Fin.rev v) := by
    intro G u v
    have : u = ς (Fin.rev u) := by simp [hς]
    have h2 : v = ς (Fin.rev v) := by simp [hς]
    conv_lhs => rw [this, h2]
    exact SimpleGraph.map_adj_apply
  have hnbrs : ∀ (G : SimpleGraph (Fin (2 * m))) i (S : Finset (Fin (2 * m))),
      nbrsIn (G.map ς.toEmbedding) i S = nbrsIn G (Fin.rev i) (S.image Fin.rev) := by
    intro G i S
    unfold nbrsIn
    rw [filter_image, card_image_of_injective _ Fin.rev_injective]
    congr 1; ext u
    simp only [mem_filter]
    exact and_congr_right fun _ => hadj G i u
  have himA : (commA m).image Fin.rev = commB m := by
    ext v; constructor
    · intro hv; obtain ⟨u, hu, rfl⟩ := mem_image.1 hv; exact (hrevA u).1 hu
    · intro hv; exact mem_image.2 ⟨Fin.rev v, (hrevB v).1 hv, Fin.rev_rev v⟩
  have himB : (commB m).image Fin.rev = commA m := by
    ext v; constructor
    · intro hv; obtain ⟨u, hu, rfl⟩ := mem_image.1 hv; exact (hrevB u).1 hu
    · intro hv; exact mem_image.2 ⟨Fin.rev v, (hrevA v).1 hv, Fin.rev_rev v⟩
  have hev : ∀ G, EventFA m (G.map ς.toEmbedding) ↔ EventFB m G := by
    intro G
    unfold EventFA EventFB
    simp only [hnbrs, himA, himB]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨Fin.rev i, (hrevA i).1 hi, h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨Fin.rev j, (hrevB j).1 hj, by simpa using h⟩
  have hprob : ∀ G, graphProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (G.map ς.toEmbedding) = graphProb (edgeProb α (2 * m)) (edgeProb β (2 * m))
        (stdLabelling m) G := by
    intro G
    have h1 := graphProb_perm (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m) ς G
    have h2 : stdLabelling m ∘ ς.symm = fun v => !stdLabelling m v := by
      funext v; simp [hς, stdLabelling_rev]
    rw [h2, graphProb_compl] at h1
    exact h1
  let eG : SimpleGraph (Fin (2 * m)) ≃ SimpleGraph (Fin (2 * m)) :=
    { toFun := fun H => H.map ς.toEmbedding
      invFun := fun H => H.map ς.symm.toEmbedding
      left_inv := fun H => by
        simp only [SimpleGraph.map_map]
        convert SimpleGraph.map_id (G := H)
        funext v; simp
      right_inv := fun H => by
        simp only [SimpleGraph.map_map]
        convert SimpleGraph.map_id (G := H)
        funext v; simp }
  unfold stdProb condProb
  refine Fintype.sum_equiv eG _ _ fun G => ?_
  change (if EventFB m G then _ else 0) = if EventFA m (G.map ς.toEmbedding) then _ else 0
  rw [hev]
  split_ifs
  · exact (hprob G).symm
  · rfl

/-- **Lemma 1** (`lemma_FAF`): if `P(F_A) ≥ 2/3` then `P(F) ≥ 1/3`, for `n ≥ 4`. For `n = 2` the
swap of the proof gives the complementary labelling, the same partition, and the lemma fails when
`q ≥ 2/3`. -/
theorem lemma1 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) {m : ℕ} (hm : 2 ≤ m)
    (h : 2 / 3 ≤ stdProb α β m (EventFA m)) : 1 / 3 ≤ stdProb α β m (EventF α β m) := by
  have hp := edgeProb_mem_Icc (c := α) (by linarith) (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hB : 2 / 3 ≤ stdProb α β m (EventFB m) := by rw [stdProb_eventFB]; exact h
  have hboth := condProb_and_ge hp hq (stdLabelling m) (EventFA m) (EventFB m)
  have himp : stdProb α β m (fun G => EventFA m G ∧ EventFB m G) ≤ stdProb α β m (EventF α β m) :=
    condProb_mono hp hq _ fun G hG => eventFA_and_eventFB_imp hm hq.1
      (edgeProb_mono_of_le hβα (2 * m)) hp.2 G hG.1 hG.2
  unfold stdProb at *
  linarith

/-- "`Δ ∩ F_H ⇒ F_A`" (proof of Lemma 2). -/
theorem eventDelta_and_eventFH_imp {m : ℕ} (G : SimpleGraph (Fin (2 * m)))
    (hH : setH m ⊆ commA m) (hΔ : EventDelta m G) (hF : EventFH m G) : EventFA m G := by
  classical
  obtain ⟨j, hjH, hj⟩ := hF
  refine ⟨j, hH hjH, ?_⟩
  have hsplit : nbrsIn G j (commA m) = nbrsIn G j (commA m \ setH m) + nbrsIn G j (setH m) := by
    unfold nbrsIn
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_left),
      ← filter_union, sdiff_union_of_subset hH]
  have hΔj := hΔ j hjH
  unfold EventFHj at hj
  have : (nbrsIn G j (commA m) : ℝ) < nbrsIn G j (commB m) := by
    rw [hsplit]; push_cast; linarith
  exact_mod_cast this

/-! ### Events on disjoint sets of pairs

An event that depends only on the edges among a set `S` of pairs has the probability of a random
subset of `S`, each pair in it independently (`lb_condProb_marginal`); events on disjoint sets of
pairs are independent. These identities hold for all real `p` and `q`. -/

open Classical in
/-- The probability of an event that depends only on the edges among the pairs of `S`: the sum
of the weights of the subsets of `S` on which it holds. -/
private theorem lb_condProb_marginal {n : ℕ} (p q : ℝ) (σ : Fin n → Bool)
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ pairs n) (Φ : Finset (Fin n × Fin n) → Prop) :
    condProb p q σ (fun G => Φ (edgePairs G ∩ S)) =
      ∑ a ∈ S.powerset, if Φ a then subsetWeight (pairWeight p q σ) S a else 0 := by
  set w := pairWeight p q σ with hw
  set R := pairs n \ S with hR
  have hPeq : pairs n = S ∪ R := (union_sdiff_of_subset hS).symm
  have hdisj : Disjoint S R := disjoint_sdiff
  unfold condProb
  rw [sum_graphs]
  calc ∑ s ∈ (pairs n).powerset, (if Φ (edgePairs (graphOfPairs s) ∩ S)
          then graphProb p q σ (graphOfPairs s) else 0)
      = ∑ s ∈ (pairs n).powerset, if Φ (s ∩ S) then subsetWeight w (pairs n) s else 0 := by
        refine sum_congr rfl fun s hs => ?_
        rw [mem_powerset] at hs
        rw [edgePairs_graphOfPairs hs, graphProb_graphOfPairs p q σ hs]
        rfl
    _ = ∑ a ∈ S.powerset, ∑ c ∈ R.powerset,
          if Φ ((a ∪ c) ∩ S) then subsetWeight w (S ∪ R) (a ∪ c) else 0 := by
        conv_lhs => rw [hPeq]
        exact sum_powerset_union hdisj
          (fun s => if Φ (s ∩ S) then subsetWeight w (S ∪ R) s else 0)
    _ = ∑ a ∈ S.powerset, ∑ c ∈ R.powerset,
          (if Φ a then subsetWeight w S a else 0) * subsetWeight w R c := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
        rw [mem_powerset] at ha hc
        have hcS : c ∩ S = ∅ :=
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hc hdisj.symm)
        rw [union_inter_distrib_right, inter_eq_left.2 ha, hcS, union_empty,
          subsetWeight_union w hdisj ha hc]
        split_ifs <;> simp
    _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, sum_subsetWeight, mul_one]

/-- The sure event has probability `1`, for all `p` and `q`. -/
private theorem lb_condProb_true {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) :
    condProb p q σ (fun _ => True) = 1 := by
  have h := lb_condProb_marginal p q σ (empty_subset (pairs n)) (fun _ => True)
  simpa [subsetWeight] using h

/-- The probabilities of an event and of its complement add up to `1`, for all `p` and `q`. -/
private theorem lb_condProb_add_not {n : ℕ} (p q : ℝ) (σ : Fin n → Bool)
    (E : SimpleGraph (Fin n) → Prop) :
    condProb p q σ E + condProb p q σ (fun G => ¬ E G) = 1 := by
  classical
  rw [← lb_condProb_true p q σ]
  unfold condProb
  rw [← sum_add_distrib]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : E G <;> simp [h]

/-- A subset weight depends only on the weights of the elements of the set. -/
private theorem lb_subsetWeight_congr {ι : Type*} [DecidableEq ι] {w w' : ι → ℝ}
    {S a : Finset ι} (h : ∀ x ∈ S, w x = w' x) (ha : a ⊆ S) :
    subsetWeight w S a = subsetWeight w' S a := by
  unfold subsetWeight
  congr 1
  · exact prod_congr rfl fun x hx => h x (ha hx)
  · exact prod_congr rfl fun x hx => by rw [h x (mem_sdiff.1 hx).1]

/-! ### Lemmas 10 and 2 -/

/-- `H ⊆ A`. -/
private theorem lb_setH_subset (m : ℕ) : setH m ⊆ commA m := by
  intro v hv
  simp only [setH, commA, stdLabelling, mem_filter, mem_univ, true_and,
    decide_eq_true_eq] at hv ⊢
  exact lt_of_lt_of_le hv (min_le_left _ _)

/-- `γ(2m) = log³(2m)`. -/
private theorem lb_gammaN (m : ℕ) : gammaN (2 * m) = log (2 * (m : ℝ)) ^ 3 := by
  simp [gammaN]

/-- `δ(2m) = log(2m) / log log(2m)`. -/
private theorem lb_deltaN (m : ℕ) :
    deltaN (2 * m) = log (2 * (m : ℝ)) / log (log (2 * (m : ℝ))) := by
  simp [deltaN]

/-- For `m ≥ 2` and `log n ≥ 2`, `H` has `⌈n / γ(n)⌉ < m` vertices. -/
private theorem lb_card_setH {m : ℕ} (hm : 2 ≤ m) (hL : 2 ≤ log (2 * (m : ℝ))) :
    #(setH m) = ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ ∧ ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ < m := by
  have hγ8 : 8 ≤ gammaN (2 * m) := by
    rw [lb_gammaN]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3
    norm_num at this
    exact this
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 ≤ (2 * m : ℝ) / gammaN (2 * m) := by positivity
  have hlt : ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ < m := by
    have h1 := Nat.ceil_lt_add_one hx0
    have h2 : (2 * m : ℝ) / gammaN (2 * m) ≤ 2 * m / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hγ8
    have : (⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ : ℝ) < m := by linarith
    exact_mod_cast this
  refine ⟨?_, hlt⟩
  unfold setH
  rw [Fin.card_filter_val_lt]
  omega

/-- The facts about `L = log n`, `n = 2m`, for `m` large that the proofs of Lemmas 3 and 10 and of
Theorem 1 use. -/
private theorem lb_eventually_log (c η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ log (2 * (m : ℝ)) ∧ c < log (2 * (m : ℝ)) ^ 2 ∧
      log (2 * (m : ℝ)) ^ 3 ≤ 2 * m ∧
      log (log (log (2 * (m : ℝ)))) + c ≤ η * log (log (2 * (m : ℝ))) := by
  have h2m : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hL : Tendsto (fun m : ℕ => log (2 * (m : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp h2m
  have hLL : Tendsto (fun m : ℕ => log (log (2 * (m : ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp hL
  have e1 := hL.eventually_ge_atTop 2
  have e2 := ((tendsto_pow_atTop two_ne_zero).comp hL).eventually_gt_atTop c
  have e3 : ∀ᶠ m : ℕ in atTop, log (2 * (m : ℝ)) ^ 3 ≤ 2 * m := by
    have h := (isLittleO_pow_log_id_atTop (n := 3)).bound one_pos
    filter_upwards [h2m.eventually h, h2m.eventually (eventually_ge_atTop 0)] with m hm hm0
    simp only [id, Real.norm_eq_abs, one_mul, abs_of_nonneg hm0] at hm
    linarith [le_abs_self (log (2 * (m : ℝ)) ^ 3)]
  have e4 : ∀ᶠ y : ℝ in atTop, log y + c ≤ η * y := by
    have h1 := isLittleO_log_id_atTop.bound (half_pos hη)
    filter_upwards [h1, eventually_ge_atTop (2 * c / η), eventually_ge_atTop 0] with y hy hyc hy0
    simp only [id, Real.norm_eq_abs, abs_of_nonneg hy0] at hy
    have h2 := le_abs_self (log y)
    have h3 : c ≤ η / 2 * y := by
      rw [div_le_iff₀ hη] at hyc
      linarith
    linarith
  filter_upwards [e1, e2, e3, hLL.eventually e4] with m h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

open Classical in
/-- The pairs inside `H`. -/
private noncomputable def lb_pairsH (m : ℕ) : Finset (Fin (2 * m) × Fin (2 * m)) :=
  {x ∈ pairs (2 * m) | x.1 ∈ setH m ∧ x.2 ∈ setH m}

open Classical in
/-- `Δ` as an event on the edges among the pairs inside `H`. -/
private theorem lb_eventDelta_iff (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :
    EventDelta m G ↔ ∀ j ∈ setH m,
      (#{u ∈ setH m | sortPair j u ∈ edgePairs G ∩ lb_pairsH m} : ℝ) < deltaN (2 * m) := by
  have key : ∀ j ∈ setH m, ∀ u ∈ setH m,
      sortPair j u ∈ edgePairs G ∩ lb_pairsH m ↔ G.Adj j u := by
    intro j hj u hu
    by_cases hju : j = u
    · subst hju
      simp only [SimpleGraph.irrefl, iff_false]
      intro h
      have := (mem_edgePairs.1 (mem_inter.1 h).1).1
      simp [sortPair] at this
    · rw [mem_inter, mem_edgePairs, adj_sortPair]
      constructor
      · exact fun h => h.1.2
      · intro h
        refine ⟨⟨mem_pairs.1 (sortPair_mem_pairs hju), h⟩, ?_⟩
        simp only [lb_pairsH, mem_filter]
        refine ⟨sortPair_mem_pairs hju, ?_⟩
        unfold sortPair
        split_ifs <;> simp [hj, hu]
  unfold EventDelta nbrsIn
  refine forall₂_congr fun j hj => ?_
  rw [filter_congr fun u hu => key j hj u hu]

/-- `Δ` depends only on the edges inside `H ⊆ A`, so its probability does not depend on `β`
(proof of Lemma 10: "`Δ` is the event that in a graph with `n / log³ n` vertices where each pair
of nodes is connected, independently, with probability `α log n / n`, …"). -/
private theorem lb_stdProb_eventDelta (α β : ℝ) (m : ℕ) :
    stdProb α β m (EventDelta m) = stdProb α 0 m (EventDelta m) := by
  classical
  have hS : lb_pairsH m ⊆ pairs (2 * m) := filter_subset _ _
  set Φ : Finset (Fin (2 * m) × Fin (2 * m)) → Prop := fun c => ∀ j ∈ setH m,
    (#{u ∈ setH m | sortPair j u ∈ c} : ℝ) < deltaN (2 * m) with hΦ
  have hev : EventDelta m = fun G => Φ (edgePairs G ∩ lb_pairsH m) := by
    funext G
    exact propext (lb_eventDelta_iff m G)
  have hw : ∀ (q q' : ℝ), ∀ x ∈ lb_pairsH m,
      pairWeight (edgeProb α (2 * m)) q (stdLabelling m) x =
        pairWeight (edgeProb α (2 * m)) q' (stdLabelling m) x := by
    intro q q' x hx
    simp only [lb_pairsH, mem_filter] at hx
    have h1 := lb_setH_subset m hx.2.1
    have h2 := lb_setH_subset m hx.2.2
    simp only [commA, mem_filter, mem_univ, true_and] at h1 h2
    simp [pairWeight, h1, h2]
  unfold stdProb
  rw [hev, lb_condProb_marginal _ _ _ hS Φ, lb_condProb_marginal _ _ _ hS Φ]
  refine sum_congr rfl fun a ha => ?_
  rw [lb_subsetWeight_congr (hw _ _) (mem_powerset.1 ha)]

open Classical in
/-- The degree of `j ∈ H` inside `H` is at most its number of neighbours in `(H \ {j}) ∪ {v}`
for a vertex `v ∈ A \ H`, a `Bin(|H|, p)` variable (proof of Lemma 10:
`P(∑_{i ≤ |H| - 1} X_i ≥ x) ≤ P(∑_{i ≤ |H|} X_i ≥ x)`). -/
private theorem lb_degree_tail_le {α : ℝ} (hα : 0 ≤ α) {m : ℕ} {j v : Fin (2 * m)}
    (hj : j ∈ setH m) (hv : v ∈ commA m) (hvH : v ∉ setH m) (x : ℝ) :
    stdProb α 0 m (fun G => x ≤ (nbrsIn G j (setH m) : ℝ)) ≤
      ∑ k ∈ range (#(setH m) + 1),
        (if x ≤ (k : ℝ) then binPMF #(setH m) (edgeProb α (2 * m)) k else 0) := by
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  set S := insert v ((setH m).erase j) with hSdef
  have hvS : v ∉ (setH m).erase j := fun h => hvH (mem_erase.1 h).2
  have hjv : j ≠ v := fun h => hvH (h ▸ hj)
  have hjS : j ∉ S := by
    rw [hSdef, mem_insert, not_or]
    exact ⟨hjv, notMem_erase j _⟩
  have hcard : #S = #(setH m) := by
    rw [hSdef, card_insert_of_notMem hvS, card_erase_of_mem hj]
    have := card_pos.2 ⟨j, hj⟩
    omega
  have hjA := lb_setH_subset m hj
  have hSA : ∀ u ∈ S, stdLabelling m u = stdLabelling m j := by
    intro u hu
    have huA : u ∈ commA m := by
      rcases mem_insert.1 hu with rfl | h
      · exact hv
      · exact lb_setH_subset m (mem_erase.1 h).2
    simp only [commA, mem_filter, mem_univ, true_and] at huA hjA
    rw [huA, hjA]
  have hmono : ∀ G : SimpleGraph (Fin (2 * m)), nbrsIn G j (setH m) ≤ nbrsIn G j S := by
    intro G
    rw [hSdef, lb_nbrsIn_insert G j v hvS, lb_nbrsIn_self_erase G j hj]
    omega
  have h0 : binPMF 0 (edgeProb 0 (2 * m)) 0 = 1 := by simp [binPMF]
  calc stdProb α 0 m (fun G => x ≤ (nbrsIn G j (setH m) : ℝ))
      ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
          (fun G => (fun (k : ℕ) (_ : ℕ) => x ≤ (k : ℝ)) #{u ∈ S | G.Adj j u}
            #{u ∈ (∅ : Finset (Fin (2 * m))) | G.Adj j u}) :=
        condProb_mono hp hq _ fun G hG => le_trans hG (by exact_mod_cast hmono G)
    _ = ∑ k ∈ range (#S + 1), ∑ l ∈ range (#(∅ : Finset (Fin (2 * m))) + 1),
          if x ≤ (k : ℝ) then binPMF #S (edgeProb α (2 * m)) k *
            binPMF #(∅ : Finset (Fin (2 * m))) (edgeProb 0 (2 * m)) l else 0 :=
        condProb_nbrs _ j S ∅ hjS hSA (by simp) (fun (k : ℕ) (_ : ℕ) => x ≤ (k : ℝ))
    _ = _ := by
        rw [hcard]
        simp only [card_empty, zero_add, range_one, sum_singleton, h0, mul_one]

open MeasureTheory ProbabilityTheory in
/-- The multiplicative Chernoff bound in the form of the proof of Lemma 10: with `μ = N p` and
`t = x / μ > 1`, `P(Bin(N, p) ≥ x) ≤ (e^{t - 1} / t^t)^μ ≤ (e^t / t^t)^μ = (t / e)^{-x}`. -/
private theorem lb_binomial_tail_le {N : ℕ} {p x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hμ : 0 < N * p) (hx : N * p < x) :
    ∑ k ∈ range (N + 1), (if x ≤ (k : ℝ) then binPMF N p k else 0) ≤
      exp (x - x * log (x / (N * p))) := by
  set pI : unitInterval := ⟨p, hp⟩ with hpI
  set t := x / (N * p) with ht
  have ht1 : 1 < t := (one_lt_div hμ).2 hx
  have ht0 : 0 < t := by linarith
  have htx : t * (N * p) = x := div_mul_cancel₀ x hμ.ne'
  have h1 : ∑ k ∈ range (N + 1), (if x ≤ (k : ℝ) then binPMF N p k else 0) ≤
      (binomial N pI).real {k : ℕ | t * (N * (pI : ℝ)) ≤ k} := by
    rw [← sum_filter]
    have e : ∀ k ∈ filter (fun k : ℕ => x ≤ (k : ℝ)) (range (N + 1)),
        binPMF N p k = (binomial N pI).real {k} := by
      intro k _
      rw [binomial_real_singleton]
      rfl
    rw [sum_congr rfl e, sum_measureReal_singleton]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro k hk
    simp only [coe_filter, Set.mem_ofPred_eq] at hk ⊢
    change t * (N * p) ≤ k
    rw [htx]
    exact hk.2
  have h2 := External.MitzenmacherUpfal2005.chernoff_binomial N pI ht1
  have h3 : (exp (t - 1) / t ^ t) ^ (N * (pI : ℝ)) = exp ((t - 1 - t * log t) * (N * p)) := by
    have hb : 0 < exp (t - 1) / t ^ t := div_pos (exp_pos _) (rpow_pos_of_pos ht0 t)
    rw [rpow_def_of_pos hb, log_div (exp_pos _).ne' (rpow_pos_of_pos ht0 t).ne', log_exp,
      log_rpow ht0]
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h3
    _ ≤ exp (x - x * log t) := by
        apply exp_le_exp.2
        have : (t - 1 - t * log t) * (N * p) = x - N * p - x * log t := by
          rw [← htx]
          ring
        rw [this]
        linarith

/-- The arithmetic of the proof of Lemma 10: with `L = log n`, `δ = L / log L`, `|H| ≤ n`,
`|H| ≤ 2n / L³` and `μ = |H| α L / n ≤ 2α / L²`, `|H| (t / e)^{-δ} ≤ exp(-(2 - η) L)` for
`t = δ / μ`, once `log log L + log(2α) + 1 ≤ η log L`. -/
private theorem lb_rate_arith {n L h α η : ℝ} (hn : 0 < n) (hL : L = log n) (hL1 : 1 < L)
    (hh0 : 0 < h) (hhn : h ≤ n) (hh : h ≤ 2 * n / L ^ 3) (hα : 0 < α)
    (hrate : log (log L) + log (2 * α) + 1 ≤ η * log L) :
    h * exp (L / log L - L / log L * log (L / log L / (h * (α * L / n)))) ≤
      exp (-((2 - η) * L)) := by
  have hLL : 0 < log L := log_pos hL1
  have hL0 : 0 < L := by linarith
  set δ := L / log L with hδ
  have hδ0 : 0 < δ := div_pos hL0 hLL
  set μ := h * (α * L / n) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμle : μ ≤ 2 * α / L ^ 2 := by
    calc μ ≤ 2 * n / L ^ 3 * (α * L / n) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 2 * α / L ^ 2 := by field_simp
  have hlogμ : log μ ≤ log (2 * α) - 2 * log L := by
    calc log μ ≤ log (2 * α / L ^ 2) := log_le_log hμ0 hμle
      _ = log (2 * α) - 2 * log L := by
          rw [log_div (by positivity) (by positivity), log_pow]
          push_cast
          ring
  have hlogδ : log δ = log L - log (log L) := log_div hL0.ne' hLL.ne'
  have hlogt : 3 * log L - log (log L) - log (2 * α) ≤ log (δ / μ) := by
    rw [log_div hδ0.ne' hμ0.ne', hlogδ]
    linarith
  have hδLL : δ * log L = L := by
    rw [hδ]
    field_simp
  have k1 : δ * (3 * log L - log (log L) - log (2 * α)) ≤ δ * log (δ / μ) :=
    mul_le_mul_of_nonneg_left hlogt hδ0.le
  have k2 : δ * (log (log L) + log (2 * α) + 1) ≤ δ * (η * log L) :=
    mul_le_mul_of_nonneg_left hrate hδ0.le
  have k3 : δ * (η * log L) = η * L := by
    calc δ * (η * log L) = η * (δ * log L) := by ring
      _ = η * L := by rw [hδLL]
  have hexp : δ - δ * log (δ / μ) ≤ (η - 3) * L := by nlinarith
  have hnL : n = exp L := by rw [hL, exp_log hn]
  calc h * exp (δ - δ * log (δ / μ)) ≤ n * exp ((η - 3) * L) :=
        mul_le_mul hhn (exp_le_exp.2 hexp) (exp_pos _).le hn.le
    _ = exp (-((2 - η) * L)) := by
        rw [hnL, ← exp_add]
        congr 1
        ring

/-- The rate of the proof of Lemma 10 (`eq:lemma10-rate`):
`1 - P(Δ) ≤ exp(-(2 - o(1)) log n)`, that is, at most `exp(-(2 - η) log n)` for every `η > 0` and
`n` large. The paper makes the `o(1)` explicit, `O(log log log n / log log n)`, which its proofs do
not use. In the case `α = 0`, outside the paper's range, there is no edge inside `A`, and
`1 - P(Δ) = 0`. -/
theorem lemma10_rate {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 1 - stdProb α β m (EventDelta m) ≤ exp (-((2 - η) * log (2 * m))) := by
  have hev2m : ∀ᶠ m : ℕ in atTop, edgeProb α (2 * m) = α * log (2 * (m : ℝ)) / (2 * m) := by
    have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_id.const_mul_atTop' two_pos
    filter_upwards [h2.eventually (edgeProb_eventually_eq α)] with m hm
    rw [hm]
    push_cast
    ring
  filter_upwards [lb_eventually_log (max (2 * α) (log (2 * α) + 1)) η hη, hev2m,
    eventually_ge_atTop 2] with m hlog hpeq hm
  obtain ⟨hL2, hL2c, hL3, hrate⟩ := hlog
  rw [lb_stdProb_eventDelta α β m]
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  obtain ⟨hcard, hlt⟩ := lb_card_setH hm hL2
  set L := log (2 * (m : ℝ)) with hLdef
  have hL1 : 1 < L := by linarith
  have hLL : 0 < log L := log_pos hL1
  have hδ : deltaN (2 * m) = L / log L := lb_deltaN m
  have hδ0 : 0 < deltaN (2 * m) := by rw [hδ]; exact div_pos (by linarith) hLL
  -- a vertex of `A \ H`
  set c := ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ with hc
  let v : Fin (2 * m) := ⟨c, by omega⟩
  have hvA : v ∈ commA m := by
    simp only [commA, stdLabelling, mem_filter, mem_univ, true_and, decide_eq_true_eq, v]
    exact hlt
  have hvH : v ∉ setH m := by
    simp only [setH, mem_filter, mem_univ, true_and, v, not_lt]
    exact min_le_right _ _
  -- the union bound
  have hadd := condProb_add_condProb_not (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
    (stdLabelling m) (EventDelta m)
  have hnot : (fun G => ¬ EventDelta m G) =
      fun G => ∃ j ∈ setH m, deltaN (2 * m) ≤ (nbrsIn G j (setH m) : ℝ) := by
    funext G
    simp only [EventDelta, not_forall, not_lt, exists_prop]
  rw [hnot] at hadd
  have hunion := condProb_exists_le hp hq (stdLabelling m) (setH m)
    (fun j G => deltaN (2 * m) ≤ (nbrsIn G j (setH m) : ℝ))
  set B := ∑ k ∈ range (#(setH m) + 1),
    (if deltaN (2 * m) ≤ (k : ℝ) then binPMF #(setH m) (edgeProb α (2 * m)) k else 0) with hB
  have hj : ∀ j ∈ setH m, condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (fun G => deltaN (2 * m) ≤ (nbrsIn G j (setH m) : ℝ)) ≤ B :=
    fun j hj => lb_degree_tail_le hα hj hvA hvH _
  have hsum := (sum_le_sum hj).trans_eq (sum_const B)
  rw [nsmul_eq_mul] at hsum
  have hfail : 1 - stdProb α 0 m (EventDelta m) ≤ #(setH m) * B := by
    unfold stdProb
    linarith
  refine hfail.trans ?_
  rcases hα.lt_or_eq with hα0 | hα0
  · -- `α > 0`: the multiplicative Chernoff bound
    have hh0 : (0 : ℝ) < #(setH m) := by
      rw [hcard]
      exact_mod_cast Nat.ceil_pos.2 (by rw [lb_gammaN]; positivity)
    have hp_eq : edgeProb α (2 * m) = α * L / (2 * m) := hpeq
    have hn : (0 : ℝ) < 2 * m := by positivity
    have hγ : gammaN (2 * m) = L ^ 3 := lb_gammaN m
    have hL30 : 0 < L ^ 3 := by positivity
    have hhle : (#(setH m) : ℝ) ≤ 2 * (2 * m) / L ^ 3 := by
      rw [hcard]
      have h1 : (c : ℝ) < 2 * m / gammaN (2 * m) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by positivity) (by rw [hγ]; positivity))
      have h2 : 1 ≤ (2 * m : ℝ) / L ^ 3 := by rw [le_div_iff₀ hL30]; linarith
      rw [hγ] at h1
      have : 2 * (2 * (m : ℝ)) / L ^ 3 = 2 * m / L ^ 3 + 2 * m / L ^ 3 := by ring
      rw [this]
      linarith
    have hhn : (#(setH m) : ℝ) ≤ 2 * m := by
      rw [hcard]
      have : (c : ℝ) < m := by exact_mod_cast hlt
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    have hμ0 : 0 < (#(setH m) : ℝ) * edgeProb α (2 * m) := by
      rw [hp_eq]
      positivity
    have hμδ : (#(setH m) : ℝ) * edgeProb α (2 * m) < deltaN (2 * m) := by
      have hμle : (#(setH m) : ℝ) * edgeProb α (2 * m) ≤ 2 * α / L ^ 2 := by
        rw [hp_eq]
        calc (#(setH m) : ℝ) * (α * L / (2 * m)) ≤ 2 * (2 * m) / L ^ 3 * (α * L / (2 * m)) :=
              mul_le_mul_of_nonneg_right hhle (by positivity)
          _ = 2 * α / L ^ 2 := by field_simp
      have h1 : 2 * α / L ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        exact lt_of_le_of_lt (le_max_left _ _) hL2c
      have h2 : 1 < deltaN (2 * m) := by
        rw [hδ, one_lt_div hLL]
        have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)
        linarith
      linarith
    have hB := lb_binomial_tail_le hp hμ0 hμδ
    have hrate' : log (log L) + log (2 * α) + 1 ≤ η * log L :=
      le_trans (by linarith [le_max_right (2 * α) (log (2 * α) + 1)]) hrate
    have key := lb_rate_arith hn hLdef hL1 hh0 hhn hhle hα0 hrate'
    rw [← hp_eq, ← hδ] at key
    calc (#(setH m) : ℝ) * B ≤ #(setH m) * exp (deltaN (2 * m) - deltaN (2 * m) *
          log (deltaN (2 * m) / (#(setH m) * edgeProb α (2 * m)))) :=
          mul_le_mul_of_nonneg_left hB hh0.le
      _ ≤ _ := key
  · -- `α = 0`: there is no edge inside `A`
    have hp0 : edgeProb α (2 * m) = 0 := by simp [← hα0, edgeProb]
    have hB0 : B = 0 := by
      rw [hB]
      refine sum_eq_zero fun k _ => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [not_le.2 hδ0]
      · rw [hp0]
        simp [binPMF, zero_pow hk.ne']
    rw [hB0, mul_zero]
    exact (exp_pos _).le

/-- **Lemma 10** (`lemma:delta910`): `P(Δ) ≥ 9/10`, for `n` sufficiently large. -/
theorem lemma10 {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ∀ᶠ m : ℕ in atTop, 9 / 10 ≤ stdProb α β m (EventDelta m) := by
  have h2m : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [lemma10_rate hα β (η := 1) (by norm_num),
    (tendsto_log_atTop.comp h2m).eventually_ge_atTop (log 10)] with m h1 h2
  simp only [Function.comp_apply] at h2
  have e : -((2 - 1) * log (2 * (m : ℝ))) = -log (2 * m) := by ring
  rw [e] at h1
  have h3 : exp (-log (2 * (m : ℝ))) ≤ 1 / 10 := by
    calc exp (-log (2 * (m : ℝ))) ≤ exp (-log 10) := exp_le_exp.2 (by linarith)
      _ = 1 / 10 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  linarith

/-- **Lemma 2** (`lemma:reverseunionboundH`): if `P(F_H) ≥ 9/10` then `P(F) ≥ 1/3`, for `n`
sufficiently large (through Lemma 10). -/
theorem lemma2 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) :
    ∀ᶠ m : ℕ in atTop, 9 / 10 ≤ stdProb α β m (EventFH m) →
      1 / 3 ≤ stdProb α β m (EventF α β m) := by
  have hα : 0 ≤ α := hβ.trans hβα
  filter_upwards [lemma10 hα β, eventually_ge_atTop 2] with m hΔ hm hFH
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hand := condProb_and_ge hp hq (stdLabelling m) (EventDelta m) (EventFH m)
  have himp : condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => EventDelta m G ∧ EventFH m G) ≤ stdProb α β m (EventFA m) :=
    condProb_mono hp hq _ fun G hG =>
      eventDelta_and_eventFH_imp G (lb_setH_subset m) hG.1 hG.2
  refine lemma1 hβ hβα hm ?_
  unfold stdProb at *
  linarith

/-! ### Lemma 3: the independence of the `F_H^{(j)}` -/

open Classical in
/-- Two events that depend on the edges among disjoint sets of pairs are independent. -/
private theorem lb_condProb_and {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) {S T : Finset (Fin n × Fin n)}
    (hS : S ⊆ pairs n) (hT : T ⊆ pairs n) (hST : Disjoint S T)
    (Φ Ψ : Finset (Fin n × Fin n) → Prop) :
    condProb p q σ (fun G => Φ (edgePairs G ∩ S) ∧ Ψ (edgePairs G ∩ T)) =
      condProb p q σ (fun G => Φ (edgePairs G ∩ S)) *
        condProb p q σ (fun G => Ψ (edgePairs G ∩ T)) := by
  have hU : S ∪ T ⊆ pairs n := union_subset hS hT
  have h1 : (fun G => Φ (edgePairs G ∩ S) ∧ Ψ (edgePairs G ∩ T)) =
      fun G => (fun c => Φ (c ∩ S) ∧ Ψ (c ∩ T)) (edgePairs G ∩ (S ∪ T)) := by
    funext G
    simp only [inter_assoc, union_inter_cancel_left, union_inter_cancel_right]
  rw [h1, lb_condProb_marginal p q σ hU (fun c => Φ (c ∩ S) ∧ Ψ (c ∩ T)),
    lb_condProb_marginal p q σ hS, lb_condProb_marginal p q σ hT, sum_powerset_union hST,
    sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [mem_powerset] at ha hb
  have haT : a ∩ T = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left ha hST)
  have hbS : b ∩ S = ∅ :=
    disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hb hST.symm)
  rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 ha,
    inter_eq_left.2 hb, haT, hbS, union_empty, empty_union,
    subsetWeight_union _ hST ha hb]
  by_cases h1 : Φ a <;> by_cases h2 : Ψ b <;> simp [h1, h2]

open Classical in
/-- Events that depend on the edges among pairwise disjoint sets of pairs are independent. -/
private theorem lb_condProb_forall {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Finset (Fin n × Fin n)) (hP : ∀ i ∈ s, P i ⊆ pairs n)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (Φ : ι → Finset (Fin n × Fin n) → Prop) :
    condProb p q σ (fun G => ∀ i ∈ s, Φ i (edgePairs G ∩ P i)) =
      ∏ i ∈ s, condProb p q σ (fun G => Φ i (edgePairs G ∩ P i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, prod_empty]
    exact lb_condProb_true p q σ
  | insert a s ha ih =>
    have hPs : ∀ i ∈ s, P i ⊆ pairs n := fun i hi => hP i (mem_insert_of_mem hi)
    have hds : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j) := fun i hi j hj =>
      hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hU : s.biUnion P ⊆ pairs n := biUnion_subset.2 hPs
    have hdU : Disjoint (P a) (s.biUnion P) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hdisj a (mem_insert_self a s) i (mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hinter : ∀ (c : Finset (Fin n × Fin n)), ∀ i ∈ s, c ∩ s.biUnion P ∩ P i = c ∩ P i := by
      intro c i hi
      rw [inter_assoc, inter_eq_right.2 (subset_biUnion_of_mem P hi)]
    have h1 : (fun G => ∀ i ∈ insert a s, Φ i (edgePairs G ∩ P i)) =
        fun G => Φ a (edgePairs G ∩ P a) ∧
          (fun c => ∀ i ∈ s, Φ i (c ∩ P i)) (edgePairs G ∩ s.biUnion P) := by
      funext G
      apply propext
      simp only [forall_mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi => by rw [hinter _ i hi]; exact h2 i hi⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi => by rw [← hinter _ i hi]; exact h2 i hi⟩
    have h2 : (fun G => (fun c => ∀ i ∈ s, Φ i (c ∩ P i)) (edgePairs G ∩ s.biUnion P)) =
        fun G => ∀ i ∈ s, Φ i (edgePairs G ∩ P i) := by
      funext G
      apply propext
      constructor
      · intro h i hi; rw [← hinter _ i hi]; exact h i hi
      · intro h i hi; rw [hinter _ i hi]; exact h i hi
    rw [h1, lb_condProb_and p q σ (hP a (mem_insert_self a s)) hU hdU (Φ a)
      (fun c => ∀ i ∈ s, Φ i (c ∩ P i)), prod_insert ha, h2, ih hPs hds]

/-- Two sorted pairs are equal only when the pairs are equal as sets. -/
private theorem lb_sortPair_eq {n : ℕ} {a b c d : Fin n} (h : sortPair a b = sortPair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sortPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

/-- A permutation of the vertices that preserves the labelling preserves the probabilities. -/
private theorem lb_condProb_map {n : ℕ} (p q : ℝ) (σ : Fin n → Bool) (ς : Equiv.Perm (Fin n))
    (hς : σ ∘ ς.symm = σ) (E : SimpleGraph (Fin n) → Prop) :
    condProb p q σ (fun G => E (G.map ς.toEmbedding)) = condProb p q σ E := by
  classical
  let eG : SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) :=
    { toFun := fun H => H.map ς.toEmbedding
      invFun := fun H => H.map ς.symm.toEmbedding
      left_inv := fun H => by
        simp only [SimpleGraph.map_map]
        convert SimpleGraph.map_id (G := H)
        funext v; simp
      right_inv := fun H => by
        simp only [SimpleGraph.map_map]
        convert SimpleGraph.map_id (G := H)
        funext v; simp }
  unfold condProb
  refine Fintype.sum_equiv eG _ _ fun G => ?_
  change (if E (G.map ς.toEmbedding) then graphProb p q σ G else 0) =
    if E (G.map ς.toEmbedding) then graphProb p q σ (G.map ς.toEmbedding) else 0
  have h := graphProb_perm p q σ ς G
  rw [hς] at h
  rw [h]

/-- The pairs between `j` and `(A \ H) ∪ B`, on which `F_H^{(j)}` depends. -/
private noncomputable def lb_pairsFH (m : ℕ) (j : Fin (2 * m)) :
    Finset (Fin (2 * m) × Fin (2 * m)) :=
  ((commA m \ setH m) ∪ commB m).image (sortPair j)

/-- A vertex of `(A \ H) ∪ B` is not a vertex `j` of `H`. -/
private theorem lb_notMem_of_mem_setH {m : ℕ} (hH : setH m ⊆ commA m) {j u : Fin (2 * m)}
    (hj : j ∈ setH m) (hu : u ∈ (commA m \ setH m) ∪ commB m) : u ≠ j := by
  rintro rfl
  rcases mem_union.1 hu with h | h
  · exact (mem_sdiff.1 h).2 hj
  · have h1 := hH hj
    simp only [commA, commB, mem_filter, mem_univ, true_and] at h h1
    rw [h1] at h; exact absurd h (by simp)

/-- The pairs of `F_H^{(j)}` are pairs `u < v`. -/
private theorem lb_pairsFH_subset {m : ℕ} (hH : setH m ⊆ commA m) {j : Fin (2 * m)}
    (hj : j ∈ setH m) :
    lb_pairsFH m j ⊆ pairs (2 * m) := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  exact sortPair_mem_pairs (lb_notMem_of_mem_setH hH hj hu).symm

/-- For `j ≠ j'` in `H`, `F_H^{(j)}` and `F_H^{(j')}` depend on disjoint sets of pairs: a pair
`{j, u}` with `u ∉ H` is not a pair `{j', u'}` with `u' ∉ H`. -/
private theorem lb_pairsFH_disjoint {m : ℕ} {j j' : Fin (2 * m)} (hj' : j' ∈ setH m)
    (hne : j ≠ j') : Disjoint (lb_pairsFH m j) (lb_pairsFH m j') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  obtain ⟨u', hu', he⟩ := mem_image.1 hx'
  have huH : ∀ v ∈ (commA m \ setH m) ∪ commB m, v ∉ setH m := by
    intro v hv hvH
    rcases mem_union.1 hv with h | h
    · exact (mem_sdiff.1 h).2 hvH
    · have : v.val < m := by
        simp only [setH, mem_filter, mem_univ, true_and] at hvH
        exact lt_of_lt_of_le hvH (min_le_left _ _)
      simp only [commB, stdLabelling, mem_filter, mem_univ, true_and,
        decide_eq_false_iff_not] at h
      exact h this
  rcases lb_sortPair_eq he with h | h
  · exact hne h.1.symm
  · exact huH u hu (h.1 ▸ hj')

open Classical in
/-- `F_H^{(j)}` as an event on the edges among the pairs of `lb_pairsFH m j`. -/
private theorem lb_eventFHj_iff {m : ℕ} (hH : setH m ⊆ commA m) {j : Fin (2 * m)} (hj : j ∈ setH m)
    (G : SimpleGraph (Fin (2 * m))) :
    EventFHj m j G ↔
      (#{u ∈ commA m \ setH m | sortPair j u ∈ edgePairs G ∩ lb_pairsFH m j} : ℝ) +
          deltaN (2 * m) ≤ #{u ∈ commB m | sortPair j u ∈ edgePairs G ∩ lb_pairsFH m j} := by
  have key : ∀ u ∈ (commA m \ setH m) ∪ commB m,
      sortPair j u ∈ edgePairs G ∩ lb_pairsFH m j ↔ G.Adj j u := by
    intro u hu
    have hne := lb_notMem_of_mem_setH hH hj hu
    rw [mem_inter, mem_edgePairs, adj_sortPair]
    constructor
    · exact fun h => h.1.2
    · intro h
      exact ⟨⟨mem_pairs.1 (sortPair_mem_pairs hne.symm), h⟩, mem_image_of_mem _ hu⟩
  unfold EventFHj nbrsIn
  rw [filter_congr fun u hu => key u (mem_union_left _ hu),
    filter_congr fun u hu => key u (mem_union_right _ hu)]

/-- Exchanging `j` and `j'` moves the neighbours of `j'` in a set avoiding both to `j`. -/
private theorem lb_nbrsIn_map_swap {n : ℕ} (G : SimpleGraph (Fin n)) {j j' : Fin n}
    {S : Finset (Fin n)} (hj : j ∉ S) (hj' : j' ∉ S) :
    nbrsIn (G.map (Equiv.swap j j').toEmbedding) j S = nbrsIn G j' S := by
  unfold nbrsIn
  congr 1
  ext u
  simp only [mem_filter]
  refine and_congr_right fun hu => ?_
  have hu1 : u ≠ j := fun h => hj (h ▸ hu)
  have hu2 : u ≠ j' := fun h => hj' (h ▸ hu)
  have h := SimpleGraph.map_adj_apply (G := G) (f := (Equiv.swap j j').toEmbedding) (a := j')
    (b := u)
  simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hu1 hu2] at h
  exact h

/-- The events `F_H^{(j)}`, `j ∈ H`, have the same probability. -/
private theorem lb_stdProb_eventFHj_eq (α β : ℝ) {m : ℕ} (hH : setH m ⊆ commA m)
    {j j' : Fin (2 * m)} (hj : j ∈ setH m) (hj' : j' ∈ setH m) :
    stdProb α β m (EventFHj m j') = stdProb α β m (EventFHj m j) := by
  set ς := Equiv.swap j j' with hς
  have hςσ : stdLabelling m ∘ ς.symm = stdLabelling m := by
    funext v
    have h1 := hH hj
    have h2 := hH hj'
    simp only [commA, mem_filter, mem_univ, true_and] at h1 h2
    simp only [Function.comp_apply, hς, Equiv.symm_swap]
    by_cases hv1 : v = j
    · subst hv1; simp [h1, h2]
    by_cases hv2 : v = j'
    · subst hv2; simp [h1, h2]
    rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
  have hS : ∀ k ∈ setH m, k ∉ (commA m \ setH m) := fun k hk h => (mem_sdiff.1 h).2 hk
  have hB : ∀ k ∈ setH m, k ∉ commB m := fun k hk h => by
    have h1 := hH hk
    simp only [commA, commB, mem_filter, mem_univ, true_and] at h h1
    rw [h1] at h; exact absurd h (by simp)
  have hev : ∀ G, EventFHj m j (G.map ς.toEmbedding) ↔ EventFHj m j' G := by
    intro G
    unfold EventFHj
    rw [lb_nbrsIn_map_swap G (hS j hj) (hS j' hj'), lb_nbrsIn_map_swap G (hB j hj) (hB j' hj')]
  unfold stdProb
  rw [← lb_condProb_map _ _ _ ς hςσ (EventFHj m j)]
  congr 1
  funext G
  exact propext (hev G).symm

/-- "The `F_H^{(i)}` are independent and identically distributed" (proof of Lemma 3):
`P(F_H) = 1 - (1 - ρ(n))^{|H|}`, where `ρ(n) = P(F_H^{(j)})` for any `j ∈ H`. -/
theorem stdProb_eventFH (α β : ℝ) {m : ℕ} (hH : setH m ⊆ commA m) (j : Fin (2 * m))
    (hj : j ∈ setH m) :
    stdProb α β m (EventFH m) = 1 - (1 - stdProb α β m (EventFHj m j)) ^ #(setH m) := by
  classical
  have hadd := lb_condProb_add_not (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
    (EventFH m)
  have hnot : (fun G => ¬ EventFH m G) = fun G => ∀ k ∈ setH m,
      (fun c => ¬ ((#{u ∈ commA m \ setH m | sortPair k u ∈ c} : ℝ) +
          deltaN (2 * m) ≤ #{u ∈ commB m | sortPair k u ∈ c})) (edgePairs G ∩ lb_pairsFH m k) := by
    funext G
    apply propext
    unfold EventFH
    simp only [not_exists, not_and]
    constructor
    · intro h k hk; have := h k hk; rwa [lb_eventFHj_iff hH hk] at this
    · intro h k hk; rw [lb_eventFHj_iff hH hk]; exact h k hk
  rw [hnot, lb_condProb_forall _ _ _ (setH m) (lb_pairsFH m)
    (fun k hk => lb_pairsFH_subset hH hk)
    (fun _ _ k' hk' hne => lb_pairsFH_disjoint hk' hne)
    (fun k c => ¬ ((#{u ∈ commA m \ setH m | sortPair k u ∈ c} : ℝ) +
          deltaN (2 * m) ≤ #{u ∈ commB m | sortPair k u ∈ c}))] at hadd
  have hfac : ∀ k ∈ setH m, condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => (fun c => ¬ ((#{u ∈ commA m \ setH m | sortPair k u ∈ c} : ℝ) +
          deltaN (2 * m) ≤ #{u ∈ commB m | sortPair k u ∈ c})) (edgePairs G ∩ lb_pairsFH m k)) =
        1 - stdProb α β m (EventFHj m j) := by
    intro k hk
    have h1 := lb_condProb_add_not (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (EventFHj m k)
    have h2 : (fun G => ¬ EventFHj m k G) = fun G => (fun c => ¬ ((#{u ∈ commA m \ setH m |
        sortPair k u ∈ c} : ℝ) + deltaN (2 * m) ≤ #{u ∈ commB m | sortPair k u ∈ c}))
          (edgePairs G ∩ lb_pairsFH m k) := by
      funext G
      exact propext (not_congr (lb_eventFHj_iff hH hk G))
    rw [h2] at h1
    have h3 := lb_stdProb_eventFHj_eq α β hH hj hk
    unfold stdProb at h3 ⊢
    linarith
  rw [prod_congr rfl hfac, prod_const] at hadd
  unfold stdProb at hadd ⊢
  linarith

/-- **Lemma 3** (`lemma:controlrhoisenough`): if `ρ(n) > n⁻¹ γ(n) log 10`, then for `n`
sufficiently large `P(F) ≥ 1/3`. Here `ρ(n) = P(F_H^{(j)})` (Eq. (3), `definitionofrho`), the
same for every `j ∈ H`.

Departure from the paper: the paper splits on whether `ρ(n) = o(1)` and bounds the limit of
`(1 - ρ)^{n/γ(n)}` by that of `exp(-ρ n / γ(n))`; a bound on the limit does not bound each term,
and the inequality `(1 - ρ)^{|H|} ≤ exp(-ρ |H|)`, true for every `n`, replaces both cases
(`|H| ≥ n / γ(n)`). -/
theorem lemma3 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) :
    ∀ᶠ m : ℕ in atTop, (∀ j ∈ setH m,
        gammaN (2 * m) * log 10 / (2 * m) < stdProb α β m (EventFHj m j)) →
      1 / 3 ≤ stdProb α β m (EventF α β m) := by
  have hα : 0 ≤ α := hβ.trans hβα
  filter_upwards [lemma2 hβ hβα, lb_eventually_log 0 1 one_pos, eventually_ge_atTop 2]
    with m h2 hlog hm hρ
  obtain ⟨hL2, -, -, -⟩ := hlog
  apply h2
  obtain ⟨hcard, hlt⟩ := lb_card_setH hm hL2
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc hβ (2 * m)
  have hγ : 0 < gammaN (2 * m) := by rw [lb_gammaN]; positivity
  have hn : (0 : ℝ) < 2 * m := by positivity
  have hc0 : 0 < ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ := Nat.ceil_pos.2 (by positivity)
  set j : Fin (2 * m) := ⟨0, by omega⟩
  have hj : j ∈ setH m := by
    simp only [setH, mem_filter, mem_univ, true_and, j, lt_min_iff]
    omega
  rw [stdProb_eventFH α β (lb_setH_subset m) j hj]
  set ρ := stdProb α β m (EventFHj m j) with hρdef
  have hρj := hρ j hj
  have hρ1 : ρ ≤ 1 := condProb_le_one hp hq _ _
  have hρ0 : 0 ≤ ρ := condProb_nonneg hp hq _ _
  have hcardR : (2 * m : ℝ) / gammaN (2 * m) ≤ #(setH m) := by
    rw [hcard]
    exact Nat.le_ceil _
  have hprod : log 10 < ρ * #(setH m) := by
    have e : log 10 = gammaN (2 * m) * log 10 / (2 * m) * ((2 * m) / gammaN (2 * m)) := by
      field_simp
    rw [e]
    calc gammaN (2 * m) * log 10 / (2 * m) * ((2 * m) / gammaN (2 * m))
        < ρ * ((2 * m) / gammaN (2 * m)) :=
          mul_lt_mul_of_pos_right hρj (by positivity)
      _ ≤ ρ * #(setH m) := mul_le_mul_of_nonneg_left hcardR hρ0
  have hpow : (1 - ρ) ^ #(setH m) ≤ exp (-(ρ * #(setH m))) := by
    calc (1 - ρ) ^ #(setH m) ≤ exp (-ρ) ^ #(setH m) :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg ρ) _
      _ = exp (-(ρ * #(setH m))) := by
          rw [← exp_natCast_mul]
          ring_nf
  have hexp : exp (-(ρ * #(setH m))) < 1 / 10 := by
    calc exp (-(ρ * #(setH m))) < exp (-log 10) := exp_lt_exp.2 (by linarith)
      _ = 1 / 10 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  linarith

/-! ### The proof of Theorem 1 -/

/-- **Eq. (7)** (`eq:7`):
`ρ(n) = P(∑_{i ≤ n/2} Z_i - ∑_{i ≤ n/2 - n/γ(n)} W_i ≥ log n / log log n)`. -/
theorem eq7 (α β : ℝ) {m : ℕ} (hH : setH m ⊆ commA m)
    (j : Fin (2 * m)) (hj : j ∈ setH m) :
    stdProb α β m (EventFHj m j) =
      tailTgen m (m - #(setH m)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) (deltaN (2 * m)) := by
  classical
  have hjA : j ∈ commA m := hH hj
  have hAB : ∀ u ∈ commB m, stdLabelling m u ≠ stdLabelling m j := by
    intro u hu
    simp only [commA, commB, mem_filter, mem_univ, true_and] at hu hjA
    rw [hu, hjA]; simp
  have hAA : ∀ u ∈ commA m \ setH m, stdLabelling m u = stdLabelling m j := by
    intro u hu
    have hu' := (mem_sdiff.1 hu).1
    simp only [commA, mem_filter, mem_univ, true_and] at hu' hjA
    rw [hu', hjA]
  have hjS : j ∉ commA m \ setH m := fun h => (mem_sdiff.1 h).2 hj
  have hcardA : #(commA m \ setH m) = m - #(setH m) := by
    rw [card_sdiff_of_subset hH]
    congr 1
    simp only [commA, stdLabelling, decide_eq_true_eq]
    rw [Fin.card_filter_val_lt]; omega
  have hcardB : #(commB m) = m := by
    simp only [commB, stdLabelling, decide_eq_false_iff_not, not_lt]
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
      (fun v : Fin (2 * m) => v.val < m)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
    simp only [not_lt] at h
    omega
  unfold stdProb EventFHj nbrsIn
  rw [condProb_nbrs (stdLabelling m) j
    (commA m \ setH m) (commB m) hjS hAA hAB (fun k l => (k : ℝ) + deltaN (2 * m) ≤ l),
    hcardA, hcardB]
  unfold tailTgen
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- The binomial probabilities are nonnegative for `0 ≤ p ≤ 1`. -/
private theorem lb_binPMF_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (N k : ℕ) :
    0 ≤ binPMF N p k := by
  have h1 : 0 ≤ 1 - p := by linarith [hp.2]
  unfold binPMF
  have := hp.1
  positivity

/-- Pascal's rule for the binomial probabilities: `Bin(n + 1, p)` is `Bin(n, p)` plus one more
`Bernoulli(p)` variable. -/
private theorem lb_binPMF_succ_succ (n k : ℕ) (p : ℝ) :
    binPMF (n + 1) p (k + 1) = p * binPMF n p k + (1 - p) * binPMF n p (k + 1) := by
  unfold binPMF
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  rcases le_or_gt (k + 1) n with h | h
  · have e : n - k = n - (k + 1) + 1 := by omega
    rw [e, pow_succ, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt h]
    ring

/-- `P(Bin(n + 1, p) = 0) = (1 - p) P(Bin(n, p) = 0)`. -/
private theorem lb_binPMF_zero (n : ℕ) (p : ℝ) : binPMF (n + 1) p 0 = (1 - p) * binPMF n p 0 := by
  simp [binPMF, pow_succ]
  ring

/-- Adding one `Bernoulli(p)` variable to `W` does not increase `P(W ≤ c)`: for a set `P` of
values closed under going down. -/
private theorem lb_sum_binPMF_succ_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ k, P (k + 1) → P k) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), (if P k then binPMF (n + 1) p k else 0) ≤
      ∑ k ∈ range (n + 1), (if P k then binPMF n p k else 0) := by
  set F := ∑ k ∈ range (n + 1), (if P k then binPMF n p k else 0) with hF
  have h1p : 0 ≤ 1 - p := by linarith [hp.2]
  have hlast : binPMF n p (n + 1) = 0 := by
    simp [binPMF]
  have hF' : ∑ k ∈ range (n + 1), (if P (k + 1) then binPMF n p (k + 1) else 0) +
      (if P 0 then binPMF n p 0 else 0) = F := by
    rw [← sum_range_succ' (fun k => if P k then binPMF n p k else 0), sum_range_succ, hlast]
    simp [hF]
  have hdown : ∑ k ∈ range (n + 1), (if P (k + 1) then binPMF n p k else 0) ≤ F := by
    refine sum_le_sum fun k _ => ?_
    by_cases h : P (k + 1)
    · simp [h, hP k h]
    · simp only [h, ite_false]
      split_ifs
      · exact lb_binPMF_nonneg hp n k
      · exact le_rfl
  rw [sum_range_succ']
  calc ∑ k ∈ range (n + 1), (if P (k + 1) then binPMF (n + 1) p (k + 1) else 0) +
        (if P 0 then binPMF (n + 1) p 0 else 0)
      = p * ∑ k ∈ range (n + 1), (if P (k + 1) then binPMF n p k else 0) +
          (1 - p) * (∑ k ∈ range (n + 1), (if P (k + 1) then binPMF n p (k + 1) else 0) +
            (if P 0 then binPMF n p 0 else 0)) := by
        rw [mul_add, mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun k _ => ?_
          rw [lb_binPMF_succ_succ]
          split_ifs <;> ring
        · rw [lb_binPMF_zero]
          split_ifs <;> ring
    _ ≤ p * F + (1 - p) * F := by
        rw [hF']
        gcongr
        exact hp.1
    _ = F := by ring

/-- Removing some of the `W_i` does not decrease `P(W ≤ c)`. -/
private theorem lb_sum_binPMF_add_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ k, P (k + 1) → P k) (a : ℕ) : ∀ b : ℕ,
    ∑ k ∈ range (a + b + 1), (if P k then binPMF (a + b) p k else 0) ≤
      ∑ k ∈ range (a + 1), (if P k then binPMF a p k else 0)
  | 0 => le_rfl
  | b + 1 => (lb_sum_binPMF_succ_le hp P hP (a + b)).trans (lb_sum_binPMF_add_le hp P hP a b)

/-- `T(N_z, N_w, p, q, ε) = ∑_l P(Z = l) P(W ≤ l - ε)`. -/
private theorem lb_tailTgen_eq (Nz Nw : ℕ) (p q ε : ℝ) :
    tailTgen Nz Nw p q ε = ∑ l ∈ range (Nz + 1), binPMF Nz q l *
      ∑ k ∈ range (Nw + 1), (if ε ≤ (l : ℝ) - k then binPMF Nw p k else 0) := by
  unfold tailTgen
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **Eq. (8)** (`eq:8`): removing some of the `W_i` does not decrease the probability, for
`0 ≤ p ≤ 1`. -/
theorem eq8 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (N h : ℕ) (x : ℝ) :
    tailT N p q x ≤ tailTgen N (N - h) p q x := by
  classical
  unfold tailT
  rw [lb_tailTgen_eq, lb_tailTgen_eq]
  refine sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (lb_binPMF_nonneg hq N l)
  have hN : N = (N - h) + (N - (N - h)) := by omega
  have key := lb_sum_binPMF_add_le hp (fun k => x ≤ (l : ℝ) - k)
    (fun k hk => by push_cast at hk; linarith) (N - h) (N - (N - h))
  rw [← hN] at key
  exact key

/-- The remark after Theorem 1 (`rt:beta0-isolated`): "if `β = 0`, recovery is possible if and
only if there are no isolated nodes". Maximum likelihood fails when both communities have an
isolated vertex. One isolated vertex in `A` is not enough: when the other vertices of `A`, and those
of `B`, are connected among themselves, the communities are still the only balanced partition that
cuts no edge. -/
theorem mlFails_of_isolated {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : p ≤ 1) (G : SimpleGraph (Fin (2 * m))) (hA : ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u)
    (hB : ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u) : MLFails p q (stdLabelling m) G := by
  classical
  obtain ⟨i, hi, hi0⟩ := hA
  obtain ⟨j, hj, hj0⟩ := hB
  refine lb_mlFails_of_swap hm hq hqp hp G hi hj ?_
  have h := lb_cut_swap G hi hj
  have h0 : ∀ k : Fin (2 * m), (∀ u, ¬ G.Adj k u) → ∀ S, nbrsIn G k S = 0 := by
    intro k hk S
    unfold nbrsIn
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun u _ => hk u
  rw [h0 i hi0, h0 i hi0, h0 j hj0, h0 j hj0] at h
  simp only [hi0 j, ↓reduceIte] at h
  omega

/-- `n⁻¹ γ(n) log 10 < exp(-a log n) = n^{-a}` for `a < 1` and `n` large: the step
"`-log ρ(n) ≤ f log n + o(log n)`, hence `ρ(n) > n⁻¹ γ(n) log 10`" of the proof of Theorem 1. -/
private theorem lb_eventually_lt_exp {a : ℝ} (ha : a < 1) :
    ∀ᶠ m : ℕ in atTop, gammaN (2 * m) * log 10 / (2 * m) < exp (-(a * log (2 * m))) := by
  have h2m : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hL : Tendsto (fun m : ℕ => log (2 * (m : ℝ))) atTop atTop := tendsto_log_atTop.comp h2m
  have hl10 : 0 < log 10 := log_pos (by norm_num)
  have hb := (isLittleO_pow_exp_pos_mul_atTop 3 (sub_pos.2 ha)).bound
    (by positivity : (0 : ℝ) < 1 / (2 * log 10))
  filter_upwards [hL.eventually hb, hL.eventually (eventually_ge_atTop 0),
    eventually_ge_atTop 1] with m h1 h2 hm
  have hn : (0 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set L := log (2 * (m : ℝ)) with hLdef
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 3),
    abs_of_pos (exp_pos _)] at h1
  have hnL : (2 * m : ℝ) = exp L := by rw [hLdef, exp_log hn]
  rw [lb_gammaN, ← hLdef, hnL, div_lt_iff₀ (exp_pos _), ← exp_add]
  have e : -(a * L) + L = (1 - a) * L := by ring
  rw [e]
  have hE := exp_pos ((1 - a) * L)
  have : L ^ 3 * log 10 ≤ exp ((1 - a) * L) / 2 := by
    calc L ^ 3 * log 10 ≤ 1 / (2 * log 10) * exp ((1 - a) * L) * log 10 :=
          mul_le_mul_of_nonneg_right h1 hl10.le
      _ = exp ((1 - a) * L) / 2 := by field_simp
  linarith

section BetaZero

open External.ErdosRenyi1959 (erGraphProb erProb tendsto_erProb_exists_isolated)

/-- The probability of a graph in `G(N, p)` is its probability in the model with `p = q`. -/
private theorem lb_erGraphProb_eq {N : ℕ} (p : ℝ) (σ : Fin N → Bool) (H : SimpleGraph (Fin N)) :
    erGraphProb p H = graphProb p p σ H := by
  unfold erGraphProb graphProb
  refine prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
  rw [ite_self]

/-- If `σ` is constant on the image of a strictly monotone map `e : Fin N → Fin n`, the graph
that `G` induces on that image, `G.comap e`, is a `G(N, p)` graph. -/
private theorem lb_condProb_comap {n N : ℕ} (p q : ℝ) (σ : Fin n → Bool) {e : Fin N → Fin n}
    (he : StrictMono e) (hσ : ∀ i j, σ (e i) = σ (e j)) (E : SimpleGraph (Fin N) → Prop) :
    condProb p q σ (fun G => E (G.comap e)) = erProb N p E := by
  classical
  set w := pairWeight p q σ with hw
  set f : Fin N × Fin N → Fin n × Fin n := fun x => (e x.1, e x.2) with hf
  have hfinj : Function.Injective f := fun x y h => by
    simp only [hf, Prod.mk.injEq] at h
    exact Prod.ext (he.injective h.1) (he.injective h.2)
  set P := (pairs N).image f with hP
  set R := pairs n \ P with hR
  have hPsub : P ⊆ pairs n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_pairs.2 (he (mem_pairs.1 hy))
  have hPeq : pairs n = P ∪ R := (union_sdiff_of_subset hPsub).symm
  have hdisj : Disjoint P R := disjoint_sdiff
  have hnotR : ∀ i j, (e i, e j) ∉ R := by
    intro i j hm
    obtain ⟨hm1, hm2⟩ := mem_sdiff.1 hm
    exact hm2 (mem_image.2 ⟨(i, j), mem_pairs.2 (he.lt_iff_lt.1 (mem_pairs.1 hm1)), rfl⟩)
  have hcomap : ∀ a ⊆ P, ∀ c ⊆ R,
      (graphOfPairs (a ∪ c)).comap e = (graphOfPairs a).comap e := by
    intro a _ c hc
    ext i j
    simp only [SimpleGraph.comap_adj, graphOfPairs, SimpleGraph.fromRel_adj, mem_union]
    have h1 : (e i, e j) ∉ c := fun h => hnotR i j (hc h)
    have h2 : (e j, e i) ∉ c := fun h => hnotR j i (hc h)
    simp only [h1, h2, or_false]
  have hcomap2 : ∀ b : Finset (Fin N × Fin N),
      (graphOfPairs (b.image f)).comap e = graphOfPairs b := by
    intro b
    have key : ∀ u v, (e u, e v) ∈ b.image f ↔ (u, v) ∈ b := fun u v =>
      hfinj.mem_finset_image (a := (u, v))
    ext i j
    simp only [SimpleGraph.comap_adj, graphOfPairs, SimpleGraph.fromRel_adj, key,
      he.injective.ne_iff]
  have hwP : ∀ x ∈ P, w x = p := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    simp only [hw, pairWeight, hf, hσ y.1 y.2, ite_true]
  unfold condProb erProb
  rw [sum_graphs, sum_graphs]
  calc ∑ s ∈ (pairs n).powerset, (if E ((graphOfPairs s).comap e) then
          graphProb p q σ (graphOfPairs s) else 0)
      = ∑ s ∈ (pairs n).powerset,
          if E ((graphOfPairs s).comap e) then subsetWeight w (pairs n) s else 0 := by
        refine sum_congr rfl fun s hs => ?_
        rw [graphProb_graphOfPairs p q σ (mem_powerset.1 hs)]
        rfl
    _ = ∑ a ∈ P.powerset, ∑ c ∈ R.powerset,
          if E ((graphOfPairs (a ∪ c)).comap e) then subsetWeight w (P ∪ R) (a ∪ c) else 0 := by
        conv_lhs => rw [hPeq]
        exact sum_powerset_union hdisj (fun s =>
          if E ((graphOfPairs s).comap e) then subsetWeight w (P ∪ R) s else 0)
    _ = ∑ a ∈ P.powerset, ∑ c ∈ R.powerset,
          (if E ((graphOfPairs a).comap e) then subsetWeight w P a else 0) *
            subsetWeight w R c := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun c hc => ?_
        rw [mem_powerset] at ha hc
        rw [hcomap a ha c hc, subsetWeight_union w hdisj ha hc]
        split_ifs <;> simp
    _ = ∑ a ∈ P.powerset, if E ((graphOfPairs a).comap e) then subsetWeight w P a else 0 := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, sum_subsetWeight, mul_one]
    _ = ∑ b ∈ (pairs N).powerset, if E ((graphOfPairs (b.image f)).comap e) then
          subsetWeight w P (b.image f) else 0 := by
        rw [hP, powerset_image, sum_image fun x _ y _ hxy => image_injective hfinj hxy]
    _ = ∑ b ∈ (pairs N).powerset,
          if E (graphOfPairs b) then erGraphProb p (graphOfPairs b) else 0 := by
        refine sum_congr rfl fun b hb => ?_
        rw [mem_powerset] at hb
        rw [hcomap2 b, subsetWeight_const hwP (image_subset_image hb),
          lb_erGraphProb_eq p (fun _ => true), graphProb_graphOfPairs p p _ hb,
          card_image_of_injective _ hfinj, hP, card_image_of_injective _ hfinj]
        simp only [pairWeight, ite_self, prod_const, card_sdiff_of_subset hb]

/-- The vertices of `A`: `i ↦ i`. -/
private def lb_embA (m : ℕ) : Fin m → Fin (2 * m) := fun i => ⟨i, by omega⟩

/-- The vertices of `B`: `i ↦ m + i`. -/
private def lb_embB (m : ℕ) : Fin m → Fin (2 * m) := fun i => ⟨m + i, by omega⟩

/-- The vertices of `A` are in increasing order. -/
private theorem lb_embA_strictMono (m : ℕ) : StrictMono (lb_embA m) := fun i j h => by
  simp only [lb_embA, Fin.mk_lt_mk]; exact h

/-- The vertices of `B` are in increasing order. -/
private theorem lb_embB_strictMono (m : ℕ) : StrictMono (lb_embB m) := fun i j h => by
  simp only [lb_embB, Fin.mk_lt_mk]; exact Nat.add_lt_add_left h m

/-- The vertices of `A` are labelled `true`. -/
private theorem lb_std_embA (m : ℕ) (i : Fin m) : stdLabelling m (lb_embA m i) = true := by
  simp [stdLabelling, lb_embA]

/-- The vertices of `B` are labelled `false`. -/
private theorem lb_std_embB (m : ℕ) (i : Fin m) : stdLabelling m (lb_embB m i) = false := by
  simp [stdLabelling, lb_embB]

/-- Every vertex of `A` is some `lb_embA m i`, and every vertex of `B` some `lb_embB m i`. -/
private theorem lb_exists_emb {m : ℕ} (v : Fin (2 * m)) :
    (stdLabelling m v = true → ∃ i, lb_embA m i = v) ∧
      (stdLabelling m v = false → ∃ i, lb_embB m i = v) := by
  constructor
  · intro hv
    simp only [stdLabelling, decide_eq_true_eq] at hv
    exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  · intro hv
    simp only [stdLabelling, decide_eq_false_iff_not, not_lt] at hv
    exact ⟨⟨v.val - m, by omega⟩, Fin.ext (by simp only [lb_embB]; omega)⟩

/-- With `q = 0`, a graph of positive probability has no edge across the communities. -/
private theorem lb_no_cross_of_graphProb_pos {n : ℕ} {p : ℝ} {σ : Fin n → Bool}
    {G : SimpleGraph (Fin n)} (h : 0 < graphProb p 0 σ G) : ∀ u v, G.Adj u v → σ u = σ v := by
  classical
  intro u v huv
  by_contra hne
  have hpos : 0 < edgesIn G (outPairs σ) := by
    unfold edgesIn
    refine card_pos.2 ⟨sortPair u v, ?_⟩
    simp only [outPairs, mem_filter]
    refine ⟨⟨sortPair_mem_pairs (G.ne_of_adj huv), ?_⟩, (adj_sortPair G u v).2 huv⟩
    unfold sortPair
    split_ifs
    · exact hne
    · exact fun h => hne h.symm
  rw [graphProb_eq_pow, zero_pow hpos.ne'] at h
  simp at h

/-- Monotonicity of probabilities up to the graphs of probability `0`. -/
private theorem lb_condProb_le_of_imp {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) {E E' : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, E G → 0 < graphProb p q σ G → E' G) : condProb p q σ E ≤ condProb p q σ E' := by
  classical
  unfold condProb
  refine sum_le_sum fun G _ => ?_
  have h0 := graphProb_nonneg hp hq σ G
  by_cases hG : E G
  · rcases h0.lt_or_eq with hpos | hz
    · rw [ite_eq_left hG, ite_eq_left (h G hG hpos)]
    · rw [ite_eq_left hG, ← hz]; split_ifs <;> simp
  · rw [ite_eq_right hG]; split_ifs <;> simp [h0]

/-- The case `β = 0` of Theorem 1 (`rt:beta0-isolated`, the remark after the theorem): each
community is a `G(n/2, α log n / n)` graph, `α / 2 < 1`, which has an isolated vertex with high
probability (Erdős and Rényi); with `q = 0` such a vertex is isolated in the whole graph, and an
isolated vertex in each community makes maximum likelihood fail (`mlFails_of_isolated`). -/
private theorem lb_theorem1_std_zero {α : ℝ} (hα : 0 < α) (h : thresholdF α 0 < 1) :
    ∀ᶠ m : ℕ in atTop, 1 / 3 ≤ stdProb α 0 m (EventF α 0 m) := by
  have hα2 : α < 2 := by
    simp only [thresholdF, mul_zero, Real.sqrt_zero, sub_zero, add_zero] at h
    linarith
  set pr : ℕ → ℝ := fun N => edgeProb α (2 * N) with hpr
  set c := (α / 2 + 1) / 2 with hc
  have hc1 : c < 1 := by linarith
  have hcα : 0 < c - α / 2 := by linarith
  have hER : Tendsto (fun N => erProb N (pr N) fun H => ∃ v, ∀ u, ¬ H.Adj v u) atTop (𝓝 1) := by
    refine tendsto_erProb_exists_isolated hc1 (fun N => (edgeProb_mem_Icc hα.le _).1) ?_
    have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop (α / 2 * log 2 / (c - α / 2)),
      eventually_ge_atTop 1] with N hN hN1
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    simp only [hpr, edgeProb]
    refine (min_le_right _ _).trans ?_
    push_cast
    rw [log_mul (by norm_num) (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    rw [div_le_iff₀ hcα] at hN
    have hl0 : 0 ≤ log (N : ℝ) := log_nonneg hNR
    nlinarith
  filter_upwards [hER.eventually (le_mem_nhds (by norm_num : (2 : ℝ) / 3 < 1)),
    eventually_ge_atTop 2] with m hm hm2
  have hp := edgeProb_mem_Icc hα.le (2 * m)
  have hq := edgeProb_mem_Icc (le_refl (0 : ℝ)) (2 * m)
  have hq0 : edgeProb 0 (2 * m) = 0 := by simp [edgeProb]
  -- an isolated vertex of the community, in the graph it induces, is isolated
  have hiso : ∀ (e : Fin m → Fin (2 * m)) (b : Bool), (∀ i, stdLabelling m (e i) = b) →
      (∀ v, stdLabelling m v = b → ∃ i, e i = v) → ∀ G : SimpleGraph (Fin (2 * m)),
      (∃ v, ∀ u, ¬ (G.comap e).Adj v u) →
      0 < graphProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m) G →
      ∃ i, stdLabelling m i = b ∧ ∀ u, ¬ G.Adj i u := by
    intro e b he hsurj G ⟨v, hv⟩ hpos
    rw [hq0] at hpos
    refine ⟨e v, he v, fun u hu => ?_⟩
    have hσ := lb_no_cross_of_graphProb_pos hpos _ _ hu
    obtain ⟨i, rfl⟩ := hsurj u (hσ ▸ he v)
    exact hv i (SimpleGraph.comap_adj.2 hu)
  have hA : 2 / 3 ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (fun G => ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u) := by
    have hc := lb_condProb_comap (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (lb_embA_strictMono m) (fun i j => by rw [lb_std_embA, lb_std_embA])
      (fun H => ∃ v, ∀ u, ¬ H.Adj v u)
    refine hm.trans (le_of_eq_of_le hc.symm (lb_condProb_le_of_imp hp hq _ fun G hG hpos => ?_))
    obtain ⟨i, hi, hiso'⟩ := hiso (lb_embA m) true (lb_std_embA m)
      (fun v hv => (lb_exists_emb v).1 hv) G hG hpos
    exact ⟨i, by simpa [commA] using hi, hiso'⟩
  have hB : 2 / 3 ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (fun G => ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u) := by
    have hc := lb_condProb_comap (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (lb_embB_strictMono m) (fun i j => by rw [lb_std_embB, lb_std_embB])
      (fun H => ∃ v, ∀ u, ¬ H.Adj v u)
    refine hm.trans (le_of_eq_of_le hc.symm (lb_condProb_le_of_imp hp hq _ fun G hG hpos => ?_))
    obtain ⟨i, hi, hiso'⟩ := hiso (lb_embB m) false (lb_std_embB m)
      (fun v hv => (lb_exists_emb v).2 hv) G hG hpos
    exact ⟨i, by simpa [commB] using hi, hiso'⟩
  have hand := condProb_and_ge hp hq (stdLabelling m) (fun G => ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u)
    (fun G => ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u)
  have himp := condProb_mono hp hq (stdLabelling m)
    (E := fun G => (∃ i ∈ commA m, ∀ u, ¬ G.Adj i u) ∧ ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u)
    (E' := EventF α 0 m) fun G hG =>
      mlFails_of_isolated hm2 hq.1 (by rw [hq0]; exact hp.1) hp.2 G hG.1 hG.2
  unfold stdProb
  linarith

end BetaZero

/-- **Theorem 1** (`theorem:mainlowerbound`) given the standard labelling: for `α > β ≥ 0` with
`f(α, β) < 1`, `P(F) ≥ 1/3` for `n` sufficiently large. The case `β > 0` follows the paper's
proof; the case `β = 0` its remark on isolated vertices. -/
theorem theorem1_std {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : thresholdF α β < 1) :
    ∀ᶠ m : ℕ in atTop, 1 / 3 ≤ stdProb α β m (EventF α β m) := by
  rcases hβ.lt_or_eq with hβ0 | hβ0
  · -- `ρ(n) = T(n/2, n/2 - n/γ(n), p, q, δ(n)) ≥ T(n/2, p, q, δ(n)) ≥ n^{-f - η}`
    have hα : 0 ≤ α := by linarith
    set η := (1 - thresholdF α β) / 2 with hη
    have hη0 : 0 < η := by linarith
    have ha : thresholdF α β + η < 1 := by linarith
    filter_upwards [lemma3 hβ hβα.le, lemma4 hβ0 hβα hη0, lb_eventually_lt_exp ha]
      with m h3 h4 hb
    apply h3
    intro j hj
    rw [eq7 α β (lb_setH_subset m) j hj]
    calc gammaN (2 * m) * log 10 / (2 * m) < exp (-((thresholdF α β + η) * log (2 * m))) := hb
      _ ≤ tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m))
            (log (2 * m) / log (log (2 * m))) := h4
      _ = tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (deltaN (2 * m)) := by
          rw [lb_deltaN]
      _ ≤ _ := eq8 (edgeProb_mem_Icc hα _) (edgeProb_mem_Icc hβ _) m #(setH m) _
  · subst hβ0
    exact lb_theorem1_std_zero (by linarith) h

/-- Below the threshold and for `β > 0`, given the standard labelling, maximum likelihood fails with
probability tending to 1. The events and the estimates are those of the proof of Theorem 1:
`ρ(n) ≥ n^{-a}` with `a < 1` (Lemma 4), so that `ρ(n) |H| → ∞` and
`P(F_H) = 1 - (1 - ρ(n))^{|H|} → 1`, and `P(Δ) → 1` (`lemma10_rate`). -/
theorem theorem1_std_whp {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (h : thresholdF α β < 1) :
    Tendsto (fun m : ℕ => stdProb α β m (EventF α β m)) atTop (𝓝 1) := by
  have hα : 0 ≤ α := by linarith
  set η := (1 - thresholdF α β) / 2 with hη
  have hη0 : 0 < η := by linarith
  set a := thresholdF α β + η with haη
  have ha : a < 1 := by linarith
  set b := (a + 1) / 2 with hb
  have hb1 : b < 1 := by linarith
  have hba : 0 < b - a := by linarith
  have h2m : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hL : Tendsto (fun m : ℕ => log (2 * (m : ℝ))) atTop atTop := tendsto_log_atTop.comp h2m
  have hl10 : 0 < log 10 := log_pos (by norm_num)
  -- the lower bound for `P(F)`
  have hlow : Tendsto (fun m : ℕ => 1 - 2 * exp (-((2 - 1) * log (2 * (m : ℝ)))) -
      2 * exp (-(log 10 * exp ((b - a) * log (2 * (m : ℝ)))))) atTop (𝓝 1) := by
    have e1 : Tendsto (fun m : ℕ => exp (-((2 - 1) * log (2 * (m : ℝ))))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop (by norm_num))
    have e2 : Tendsto (fun m : ℕ => exp (-(log 10 * exp ((b - a) * log (2 * (m : ℝ))))))
        atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_exp_atTop.comp (hL.const_mul_atTop hba)).const_mul_atTop hl10)
    simpa using (tendsto_const_nhds.sub (e1.const_mul 2)).sub (e2.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun m => condProb_le_one (edgeProb_mem_Icc hα _)
      (edgeProb_mem_Icc hβ.le _) _ _)
  filter_upwards [lemma4 hβ hβα hη0, lb_eventually_lt_exp hb1,
    lemma10_rate hα β (η := 1) (by norm_num), lb_eventually_log 0 1 one_pos,
    eventually_ge_atTop 2] with m h4 hbm hΔ hlog hm
  have hp := edgeProb_mem_Icc hα (2 * m)
  have hq := edgeProb_mem_Icc hβ.le (2 * m)
  obtain ⟨hcard, -⟩ := lb_card_setH hm hlog.1
  have hγ : 0 < gammaN (2 * m) := by
    rw [lb_gammaN]; have := hlog.1; positivity
  have hn : (0 : ℝ) < 2 * m := by positivity
  set j : Fin (2 * m) := ⟨0, by omega⟩
  have hc0 : 0 < ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hj : j ∈ setH m := by
    simp only [setH, mem_filter, mem_univ, true_and, j, lt_min_iff]
    omega
  set ρ := stdProb α β m (EventFHj m j) with hρdef
  have hρ1 : ρ ≤ 1 := condProb_le_one hp hq _ _
  have hρ : exp (-(a * log (2 * m))) ≤ ρ := by
    rw [hρdef, eq7 α β (lb_setH_subset m) j hj]
    calc exp (-(a * log (2 * m))) ≤ tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m))
            (log (2 * m) / log (log (2 * m))) := h4
      _ = tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) (deltaN (2 * m)) := by
          rw [lb_deltaN]
      _ ≤ _ := eq8 hp hq m #(setH m) _
  have hcardR : log 10 * exp (b * log (2 * m)) ≤ #(setH m) := by
    rw [hcard]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [exp_neg, div_lt_iff₀ hn, inv_mul_eq_div, lt_div_iff₀ (exp_pos _)] at hbm
    rw [le_div_iff₀ hγ]
    linarith
  have hprod : log 10 * exp ((b - a) * log (2 * m)) ≤ ρ * #(setH m) := by
    calc log 10 * exp ((b - a) * log (2 * m))
        = exp (-(a * log (2 * m))) * (log 10 * exp (b * log (2 * m))) := by
          rw [sub_mul, sub_eq_add_neg, exp_add]; ring
      _ ≤ ρ * #(setH m) :=
          mul_le_mul hρ hcardR (by positivity) ((exp_pos _).le.trans hρ)
  have hFH : 1 - exp (-(log 10 * exp ((b - a) * log (2 * (m : ℝ))))) ≤
      stdProb α β m (EventFH m) := by
    rw [stdProb_eventFH α β (lb_setH_subset m) j hj, ← hρdef]
    have hpow : (1 - ρ) ^ #(setH m) ≤ exp (-(ρ * #(setH m))) := by
      calc (1 - ρ) ^ #(setH m) ≤ exp (-ρ) ^ #(setH m) :=
            pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg ρ) _
        _ = exp (-(ρ * #(setH m))) := by
            rw [← exp_natCast_mul]
            ring_nf
    have := exp_le_exp.2 (neg_le_neg hprod)
    linarith
  -- `P(F_A) ≥ P(Δ) + P(F_H) - 1` and `P(F) ≥ P(F_A) + P(F_B) - 1`
  have hand := condProb_and_ge hp hq (stdLabelling m) (EventDelta m) (EventFH m)
  have himp : condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => EventDelta m G ∧ EventFH m G) ≤ stdProb α β m (EventFA m) :=
    condProb_mono hp hq _ fun G hG =>
      eventDelta_and_eventFH_imp G (lb_setH_subset m) hG.1 hG.2
  have hB := stdProb_eventFB α β m
  have hboth := condProb_and_ge hp hq (stdLabelling m) (EventFA m) (EventFB m)
  have himp2 : condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => EventFA m G ∧ EventFB m G) ≤ stdProb α β m (EventF α β m) :=
    condProb_mono hp hq _ fun G hG => eventFA_and_eventFB_imp hm hq.1
      (edgeProb_mono_of_le hβα.le (2 * m)) hp.2 G hG.1 hG.2
  unfold stdProb at *
  linarith

end Abbe2016
