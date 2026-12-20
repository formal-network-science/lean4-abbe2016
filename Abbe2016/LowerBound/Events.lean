module

public import Abbe2016.Tail.Lemma4
public import Abbe2016.External.ErdosRenyi1959.Isolated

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
with more neighbours in `A` than in `B`. When the two are joined by an edge, the swap does not
decrease the cut strictly, only weakly: the likelihood of the swapped partition is at least that
of the true one, which is a failure of maximum likelihood as `MLFails` defines it
(`eventFA_and_eventFB_imp`). -/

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

/-- The deterministic step of Lemma 1: if some vertex of `A` has more neighbours in `B` than in
`A` and some vertex of `B` more neighbours in `A` than in `B`, maximum likelihood fails, for
`0 ≤ q ≤ p ≤ 1`. -/
theorem eventFA_and_eventFB_imp {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : p ≤ 1) (G : SimpleGraph (Fin (2 * m))) (hA : EventFA m G) (hB : EventFB m G) :
    MLFails p q (stdLabelling m) G := by
  sorry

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
      (edgeProb_mono_of_le hβ hβα (2 * m)) hp.2 G hG.1 hG.2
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

/-- **Lemma 10** (`lemma:delta910`): `P(Δ) ≥ 9/10`, for `n` sufficiently large. -/
theorem lemma10 {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ∀ᶠ m : ℕ in atTop, 9 / 10 ≤ stdProb α β m (EventDelta m) := by
  sorry

/-- The rate of the proof of Lemma 10 (`eq:lemma10-rate`):
`1 - P(Δ) ≤ exp(-(2 - O(log log log n / log log n)) log n)`, that is, at most
`exp(-(2 - η) log n)` for every `η > 0` and `n` large. -/
theorem lemma10_rate {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 1 - stdProb α β m (EventDelta m) ≤ exp (-((2 - η) * log (2 * m))) := by
  sorry

/-- **Lemma 2** (`lemma:reverseunionboundH`): if `P(F_H) ≥ 9/10` then `P(F) ≥ 1/3`, for `n`
sufficiently large (through Lemma 10). -/
theorem lemma2 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) :
    ∀ᶠ m : ℕ in atTop, 9 / 10 ≤ stdProb α β m (EventFH m) →
      1 / 3 ≤ stdProb α β m (EventF α β m) := by
  sorry

/-- "The `F_H^{(i)}` are independent and identically distributed" (proof of Lemma 3):
`P(F_H) = 1 - (1 - ρ(n))^{|H|}`, where `ρ(n) = P(F_H^{(j)})` for any `j ∈ H`. -/
theorem stdProb_eventFH (α β : ℝ) {m : ℕ} (hH : setH m ⊆ commA m) (j : Fin (2 * m))
    (hj : j ∈ setH m) :
    stdProb α β m (EventFH m) = 1 - (1 - stdProb α β m (EventFHj m j)) ^ #(setH m) := by
  sorry

/-- **Lemma 3** (`lemma:controlrhoisenough`): if `ρ(n) > n⁻¹ γ(n) log 10`, then for `n`
sufficiently large `P(F) ≥ 1/3`. Here `ρ(n) = P(F_H^{(j)})` (Eq. (3), `definitionofrho`), the
same for every `j ∈ H`. -/
theorem lemma3 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) :
    ∀ᶠ m : ℕ in atTop, (∀ j ∈ setH m,
        gammaN (2 * m) * log 10 / (2 * m) < stdProb α β m (EventFHj m j)) →
      1 / 3 ≤ stdProb α β m (EventF α β m) := by
  sorry

/-- **Eq. (7)** (`eq:7`):
`ρ(n) = P(∑_{i ≤ n/2} Z_i - ∑_{i ≤ n/2 - n/γ(n)} W_i ≥ log n / log log n)`. -/
theorem eq7 (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {m : ℕ} (hH : setH m ⊆ commA m)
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
  rw [condProb_nbrs (edgeProb_mem_Icc hα _) (edgeProb_mem_Icc hβ _) (stdLabelling m) j
    (commA m \ setH m) (commB m) hjS hAA hAB (fun k l => (k : ℝ) + deltaN (2 * m) ≤ l),
    hcardA, hcardB]
  unfold tailTgen
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- **Eq. (8)** (`eq:8`): removing some of the `W_i` does not decrease the probability, for
`0 ≤ p ≤ 1`. -/
theorem eq8 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (N h : ℕ) (x : ℝ) :
    tailT N p q x ≤ tailTgen N (N - h) p q x := by
  sorry

/-- The remark after Theorem 1 (`rt:beta0-isolated`): "if `β = 0`, recovery is possible if and
only if there are no isolated nodes". Maximum likelihood fails when both communities have an
isolated vertex. -/
theorem mlFails_of_isolated {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hp : p ≤ 1) (G : SimpleGraph (Fin (2 * m))) (hA : ∃ i ∈ commA m, ∀ u, ¬ G.Adj i u)
    (hB : ∃ j ∈ commB m, ∀ u, ¬ G.Adj j u) : MLFails p q (stdLabelling m) G := by
  sorry

/-- **Theorem 1** (`theorem:mainlowerbound`) given the standard labelling: for `α > β ≥ 0` with
`f(α, β) < 1`, `P(F) ≥ 1/3` for `n` sufficiently large. The case `β > 0` follows the paper's
proof; the case `β = 0` its remark on isolated vertices. -/
theorem theorem1_std {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : thresholdF α β < 1) :
    ∀ᶠ m : ℕ in atTop, 1 / 3 ≤ stdProb α β m (EventF α β m) := by
  sorry

end Abbe2016
