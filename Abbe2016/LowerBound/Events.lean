module

public import Abbe2016.Tail.Lemma4
public import Abbe2016.Model.Communities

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
  rw [← cutSize_eq_edgesIn, cutSize, edgesBetween, card_filter, sum_product]
  exact sum_congr rfl fun u _ => by rw [nbrsIn, card_filter]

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

/-- The numbers of neighbours in a relabelled graph. -/
private theorem lb_nbrsIn_map {n : ℕ} (G : SimpleGraph (Fin n)) (ς : Equiv.Perm (Fin n))
    (i : Fin n) (S : Finset (Fin n)) :
    nbrsIn (G.map ς.toEmbedding) (ς i) (S.map ς.toEmbedding) = nbrsIn G i S := by
  classical
  symm
  unfold nbrsIn
  rw [← card_map ς.toEmbedding]
  congr 1
  ext u
  simp only [Finset.mem_map, mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, h⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, SimpleGraph.map_adj_apply.2 h⟩
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    exact ⟨v, ⟨hv, SimpleGraph.map_adj_apply.1 h⟩, rfl⟩

/-- "By symmetry, the probability of a failure in `B` is also at least `2/3`" (proof of
Lemma 1): `P(F_B) = P(F_A)`. -/
theorem stdProb_eventFB (α β : ℝ) (m : ℕ) :
    stdProb α β m (EventFB m) = stdProb α β m (EventFA m) := by
  set ς : Equiv.Perm (Fin (2 * m)) := Fin.revPerm with hς
  have hA : (commB m).map ς.toEmbedding = commA m := by
    ext v; simp [hς, mem_map_equiv, mem_commA, mem_commB, stdLabelling_rev]
  have hB : (commA m).map ς.toEmbedding = commB m := by
    ext v; simp [hς, mem_map_equiv, mem_commA, mem_commB, stdLabelling_rev]
  have hev : ∀ G, EventFA m (G.map ς.toEmbedding) ↔ EventFB m G := by
    intro G
    rw [EventFA, ς.surjective.exists]
    refine exists_congr fun i => and_congr ?_ ?_
    · rw [← hA]; exact mem_map' ς.toEmbedding
    · rw [← lb_nbrsIn_map G ς i (commB m), ← lb_nbrsIn_map G ς i (commA m), hA, hB]
  have h := condProb_perm (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m) ς (EventFA m)
  rw [show stdLabelling m ∘ ς.symm = fun v => !stdLabelling m v from
    funext fun v => by simp [hς, stdLabelling_rev]] at h
  rw [stdProb, stdProb, ← congrArg (condProb _ _ _) (funext fun G => propext (hev G)), ← h]
  simp only [condProb, graphProb_compl]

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

/-! ### Lemmas 10 and 2 -/

/-- `H ⊆ A`. -/
theorem setH_subset_commA (m : ℕ) : setH m ⊆ commA m := by
  intro v hv
  simp only [setH, commA, stdLabelling, mem_filter, mem_univ, true_and,
    decide_eq_true_eq] at hv ⊢
  exact lt_of_lt_of_le hv (min_le_left _ _)

theorem card_setH (m : ℕ) : #(setH m) = min m ⌈(2 * m : ℝ) / gammaN (2 * m)⌉₊ := by
  unfold setH
  rw [Fin.card_filter_val_lt]
  omega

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
  exact ⟨(card_setH m).trans (min_eq_right hlt.le), hlt⟩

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

/-- `Δ` depends only on the edges inside `H ⊆ A`, so its probability does not depend on `β`
(proof of Lemma 10: "`Δ` is the event that in a graph with `n / log³ n` vertices where each pair
of nodes is connected, independently, with probability `α log n / n`, …"). -/
private theorem lb_stdProb_eventDelta (α β : ℝ) (m : ℕ) :
    stdProb α β m (EventDelta m) = stdProb α 0 m (EventDelta m) := by
  classical
  have h := fun q => condProb_eq_sum_powerset (edgeProb α (2 * m)) q (stdLabelling m)
    (pairsBetween_subset (setH m) (setH m)) (EventDelta m) fun G G' h => by
      unfold EventDelta nbrsIn
      exact forall₂_congr fun j hj => by rw [filter_congr fun u hu => adj_iff_of_agree h hj hu]
  rw [stdProb, stdProb, h, h]
  refine sum_congr rfl fun a ha => ?_
  rw [subsetWeight_congr (fun x hx => ?_) (mem_powerset.1 ha)]
  have hx' : x.1 ∈ setH m ∧ x.2 ∈ setH m := by
    rcases (mem_pairsBetween.1 hx).2 with h | h <;> exact ⟨h.1, h.2⟩
  simp [pairWeight, mem_commA.1 (setH_subset_commA m hx'.1),
    mem_commA.1 (setH_subset_commA m hx'.2)]

open Classical in
/-- The degree of `j ∈ H` inside `H` is at most its number of neighbours in `(H \ {j}) ∪ {v}`
for a vertex `v ∈ A \ H`, a `Bin(|H|, p)` variable (proof of Lemma 10:
`P(∑_{i ≤ |H| - 1} X_i ≥ x) ≤ P(∑_{i ≤ |H|} X_i ≥ x)`). -/
private theorem lb_degree_tail_le {α : ℝ} (hα : 0 ≤ α) {m : ℕ} {j v : Fin (2 * m)}
    (hj : j ∈ setH m) (hv : v ∈ commA m) (hvH : v ∉ setH m) (x : ℝ) :
    stdProb α 0 m (fun G => x ≤ (nbrsIn G j (setH m) : ℝ)) ≤
      binExp #(setH m) (edgeProb α (2 * m)) fun k => if x ≤ k then 1 else 0 := by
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
  have hjA := setH_subset_commA m hj
  have hSA : ∀ u ∈ S, stdLabelling m u = stdLabelling m j := by
    intro u hu
    have huA : u ∈ commA m := by
      rcases mem_insert.1 hu with rfl | h
      · exact hv
      · exact setH_subset_commA m (mem_erase.1 h).2
    simp only [commA, mem_filter, mem_univ, true_and] at huA hjA
    rw [huA, hjA]
  have hmono : ∀ G : SimpleGraph (Fin (2 * m)), nbrsIn G j (setH m) ≤ nbrsIn G j S := by
    intro G
    rw [hSdef, lb_nbrsIn_insert G j v hvS, lb_nbrsIn_self_erase G j hj]
    omega
  calc stdProb α 0 m (fun G => x ≤ (nbrsIn G j (setH m) : ℝ))
      ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
          (fun G => x ≤ (nbrsIn G j S : ℝ)) :=
        condProb_mono hp hq _ fun G hG => le_trans hG (by exact_mod_cast hmono G)
    _ = _ := by rw [← hcard]; exact condProb_card_nbrs _ _ _ hjS hSA fun k => x ≤ (k : ℝ)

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
  set B := binExp #(setH m) (edgeProb α (2 * m)) fun k => if deltaN (2 * m) ≤ k then 1 else 0
    with hB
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
    have hB := binExp_tail_le_of_le hp le_rfl hμ0 le_rfl hμδ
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
      rw [hB, hp0, binExp_zero_right]
      simp [not_le.2 hδ0]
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
      eventDelta_and_eventFH_imp G (setH_subset_commA m) hG.1 hG.2
  refine lemma1 hβ hβα hm ?_
  unfold stdProb at *
  linarith

/-! ### Lemma 3: the independence of the `F_H^{(j)}` -/

/-- Exchanging `j` and `j'` moves the neighbours of `j'` in a set avoiding both to `j`. -/
private theorem lb_nbrsIn_map_swap {n : ℕ} (G : SimpleGraph (Fin n)) {j j' : Fin n}
    {S : Finset (Fin n)} (hj : j ∉ S) (hj' : j' ∉ S) :
    nbrsIn (G.map (Equiv.swap j j').toEmbedding) j S = nbrsIn G j' S := by
  have hS : S.map (Equiv.swap j j').toEmbedding = S := by
    refine map_eq_of_subset fun u hu => ?_
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hu
    have h1 : v ≠ j := fun h => hj (h ▸ hv)
    have h2 : v ≠ j' := fun h => hj' (h ▸ hv)
    rwa [Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simpa [hS] using lb_nbrsIn_map G (Equiv.swap j j') j' S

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
  have hB : ∀ k ∈ setH m, k ∉ commB m := fun k hk =>
    disjoint_left.1 (disjoint_commA_commB m) (hH hk)
  have h := condProb_perm (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m) ς
    (EventFHj m j)
  rw [hςσ] at h
  rw [stdProb, stdProb, h]
  congr 1
  funext G
  rw [EventFHj, EventFHj, lb_nbrsIn_map_swap G (hS j hj) (hS j' hj'),
    lb_nbrsIn_map_swap G (hB j hj) (hB j' hj')]

/-- "The `F_H^{(i)}` are independent and identically distributed" (proof of Lemma 3):
`P(F_H) = 1 - (1 - ρ(n))^{|H|}`, where `ρ(n) = P(F_H^{(j)})` for any `j ∈ H`. -/
theorem stdProb_eventFH (α β : ℝ) {m : ℕ} (hH : setH m ⊆ commA m) (j : Fin (2 * m))
    (hj : j ∈ setH m) :
    stdProb α β m (EventFH m) = 1 - (1 - stdProb α β m (EventFHj m j)) ^ #(setH m) := by
  classical
  -- `F_H^{(k)}` depends on the pairs between `k` and `(A \ H) ∪ B`
  set T := (commA m \ setH m) ∪ commB m with hT
  have hTH : ∀ v ∈ T, v ∉ setH m := fun v hv hvH => by
    rcases mem_union.1 hv with h | h
    · exact (mem_sdiff.1 h).2 hvH
    · exact disjoint_left.1 (disjoint_commA_commB m) (hH hvH) h
  have hdisj : ∀ k ∈ setH m, ∀ k' ∈ setH m, k ≠ k' →
      Disjoint (pairsBetween {k} T) (pairsBetween {k'} T) := by
    intro k _ k' hk' hne
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_pairsBetween, mem_singleton] at hx hx'
    rcases hx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hne (h1.symm.trans h3)
    · exact hTH _ h2 (h4 ▸ hk')
    · exact hTH _ h1 (h3 ▸ hk')
    · exact hne (h2.symm.trans h4)
  have hind := condProb_forall_of_disjoint (edgeProb α (2 * m)) (edgeProb β (2 * m))
    (stdLabelling m) (setH m) (fun k => pairsBetween {k} T) (fun _ _ => pairsBetween_subset _ _)
    hdisj (fun k G => ¬ EventFHj m k G) fun k _ G G' h => by
      unfold EventFHj nbrsIn
      rw [filter_congr fun u hu => adj_iff_of_agree h (mem_singleton_self k) (mem_union_left _ hu),
        filter_congr fun u hu => adj_iff_of_agree h (mem_singleton_self k) (mem_union_right _ hu)]
  have hnot : (fun G => ¬ EventFH m G) = fun G => ∀ k ∈ setH m, ¬ EventFHj m k G := by
    funext G; simp [EventFH]
  have hadd := condProb_add_condProb_not (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
    (EventFH m)
  have hfac : ∀ k ∈ setH m, condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => ¬ EventFHj m k G) = 1 - stdProb α β m (EventFHj m j) := by
    intro k hk
    rw [← lb_stdProb_eventFHj_eq α β hH hj hk, stdProb]
    linarith [condProb_add_condProb_not (edgeProb α (2 * m)) (edgeProb β (2 * m))
      (stdLabelling m) (EventFHj m k)]
  rw [hnot, hind, prod_congr rfl hfac, prod_const] at hadd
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
  rw [stdProb_eventFH α β (setH_subset_commA m) j hj]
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
    rw [card_sdiff_of_subset hH, card_commA]
  unfold stdProb EventFHj nbrsIn
  rw [condProb_nbrs (stdLabelling m) j
    (commA m \ setH m) (commB m) hjS hAA hAB (fun k l => (k : ℝ) + deltaN (2 * m) ≤ l),
    hcardA, card_commB]
  unfold tailTgen
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- **Eq. (8)** (`eq:8`): removing some of the `W_i` does not decrease the probability, for
`0 ≤ p ≤ 1`. -/
theorem eq8 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (N h : ℕ) (x : ℝ) :
    tailT N p q x ≤ tailTgen N (N - h) p q x := by
  rw [tailT, tailTgen_eq_binExp, tailTgen_eq_binExp]
  refine binExp_mono hq fun l => binExp_le_of_ge hp (fun k k' hk => ?_) (Nat.sub_le N h)
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  split_ifs <;> linarith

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

open External.ErdosRenyi1959 (erProb tendsto_erProb_exists_isolated)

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
      graphProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m) G ≠ 0 →
      ∃ i, stdLabelling m i = b ∧ ∀ u, ¬ G.Adj i u := by
    intro e b he hsurj G ⟨v, hv⟩ hpos
    rw [hq0] at hpos
    refine ⟨e v, he v, fun u hu => ?_⟩
    have hσ := label_eq_of_adj hpos hu
    obtain ⟨i, rfl⟩ := hsurj u (hσ ▸ he v)
    exact hv i (SimpleGraph.comap_adj.2 hu)
  have hA : 2 / 3 ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (fun G => ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u) := by
    have hc := condProb_comap_embA m (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
      fun H => ∃ v, ∀ u, ¬ H.Adj v u
    refine hm.trans (le_of_eq_of_le hc.symm (condProb_mono_ae hp hq _ fun G hpos hG => ?_))
    obtain ⟨i, hi, hiso'⟩ := hiso (embA m) true (stdLabelling_embA m)
      (fun v hv => (mem_commA_iff_embA m v).1 (mem_commA.2 hv)) G hG hpos
    exact ⟨i, by simpa [commA] using hi, hiso'⟩
  have hB : 2 / 3 ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (fun G => ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u) := by
    have hc := condProb_comap_embB m (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
      fun H => ∃ v, ∀ u, ¬ H.Adj v u
    refine hm.trans (le_of_eq_of_le hc.symm (condProb_mono_ae hp hq _ fun G hpos hG => ?_))
    obtain ⟨i, hi, hiso'⟩ := hiso (embB m) false (stdLabelling_embB m)
      (fun v hv => (mem_commB_iff_embB m v).1 (mem_commB.2 hv)) G hG hpos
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
    rw [eq7 α β (setH_subset_commA m) j hj]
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
    rw [hρdef, eq7 α β (setH_subset_commA m) j hj]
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
    rw [stdProb_eventFH α β (setH_subset_commA m) j hj, ← hρdef]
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
      eventDelta_and_eventFH_imp G (setH_subset_commA m) hG.1 hG.2
  have hB := stdProb_eventFB α β m
  have hboth := condProb_and_ge hp hq (stdLabelling m) (EventFA m) (EventFB m)
  have himp2 : condProb (edgeProb α (2 * m)) (edgeProb β (2 * m)) (stdLabelling m)
      (fun G => EventFA m G ∧ EventFB m G) ≤ stdProb α β m (EventF α β m) :=
    condProb_mono hp hq _ fun G hG => eventFA_and_eventFB_imp hm hq.1
      (edgeProb_mono_of_le hβα.le (2 * m)) hp.2 G hG.1 hG.2
  unfold stdProb at *
  linarith

end Abbe2016
