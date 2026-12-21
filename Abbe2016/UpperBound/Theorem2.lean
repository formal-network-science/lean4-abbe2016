module

public import Abbe2016.LowerBound.Events
public import Abbe2016.Tail.Lemma8
public import Abbe2016.Basic.Binomial
public import Abbe2016.External.ErdosRenyi1959.Isolated
public import Abbe2016.Model.Likelihood

/-! # Section VI: the information-theoretic upper bound

Lemma 5, the union bound (12) over the probabilities `P_n^{(k)}` of Eq. (11), the bound (14), the
rate `P(F) ≤ c n^{-ε/4}` under the hypothesis (15), and Theorem 2 given the standard labelling of
`Fin (2 m)`; `Abbe2016.MainResults` transfers it to the model with a uniform labelling. Theorem 2's
case `β = 0` follows from the connectivity of `G(n/2, α log n / n)` (the paper's remark, from Erdős
and Rényi).

The paper bounds `P_n^{(k)}` by (13), which it takes from Lemma 8 without its `o(1)`. The proof here
uses Lemma 8 with its `o(1)`, uniform in `k`; (13) itself is `eq13` of `Abbe2016.Tail.Lemma8`.
In the display that follows "Combining (14) and (15), we have", the last line has
`-2k(log 2k - (2k/n) log n + 1)` where the line before gives `-1`: a misprint. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

section Cuts

variable {n : ℕ}

/-- `E(S ∪ S', T) = E(S, T) + E(S', T)` for disjoint `S` and `S'`. -/
theorem ub_edgesBetween_union_left (G : SimpleGraph (Fin n)) {S S' : Finset (Fin n)}
    (T : Finset (Fin n)) (h : Disjoint S S') :
    edgesBetween G (S ∪ S') T = edgesBetween G S T + edgesBetween G S' T := by
  classical
  unfold edgesBetween
  rw [union_product, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (disjoint_product.2 (Or.inl h))

/-- `E(S, T) = E(T, S)`. -/
theorem ub_edgesBetween_comm (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    edgesBetween G S T = edgesBetween G T S := by
  classical
  unfold edgesBetween
  refine card_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
  · intro x _; rfl
  · intro x _; rfl

/-- `E(S, T ∪ T') = E(S, T) + E(S, T')` for disjoint `T` and `T'`. -/
theorem ub_edgesBetween_union_right (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {T T' : Finset (Fin n)} (h : Disjoint T T') :
    edgesBetween G S (T ∪ T') = edgesBetween G S T + edgesBetween G S T' := by
  rw [ub_edgesBetween_comm, ub_edgesBetween_union_left _ _ h, ub_edgesBetween_comm G T,
    ub_edgesBetween_comm G T']

/-- `E(S ∪ S', T ∪ T') = E(S, T) + E(S, T') + E(S', T) + E(S', T')` for disjoint `S`, `S'` and
disjoint `T`, `T'`. -/
theorem ub_edgesBetween_union_union (G : SimpleGraph (Fin n)) {S S' T T' : Finset (Fin n)}
    (hS : Disjoint S S') (hT : Disjoint T T') :
    edgesBetween G (S ∪ S') (T ∪ T') = edgesBetween G S T + edgesBetween G S T' +
      edgesBetween G S' T + edgesBetween G S' T' := by
  rw [ub_edgesBetween_union_left _ _ hS, ub_edgesBetween_union_right _ _ hT,
    ub_edgesBetween_union_right _ _ hT]
  ring

end Cuts

/-- The community `A` of the standard labelling has `m` vertices. -/
theorem ub_card_commA (m : ℕ) : #(commA m) = m := by
  simp only [commA, stdLabelling, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]; omega

/-- The community `B` of the standard labelling has `m` vertices. -/
theorem ub_card_commB (m : ℕ) : #(commB m) = m := by
  simp only [commB, stdLabelling, decide_eq_false_iff_not, not_lt]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
    (fun v : Fin (2 * m) => v.val < m)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  simp only [not_lt] at h
  omega

/-- The number of vertices labelled `true` by a balanced labelling of `Fin (2 m)`. -/
theorem ub_card_true_of_balanced {m : ℕ} {τ : Fin (2 * m) → Bool}
    (hτ : τ ∈ balancedLabellings (2 * m)) : #{v | τ v = true} = m := by
  simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hτ
  omega

/-- The vertices with labels `b` in the standard labelling and `c` in `τ`. -/
def ub_quad {m : ℕ} (τ : Fin (2 * m) → Bool) (b c : Bool) : Finset (Fin (2 * m)) :=
  {v | stdLabelling m v = b ∧ τ v = c}

/-- The sets `ub_quad τ b c` for different pairs of labels are disjoint. -/
theorem ub_quad_disjoint {m : ℕ} (τ : Fin (2 * m) → Bool) {b c b' c' : Bool}
    (h : b ≠ b' ∨ c ≠ c') : Disjoint (ub_quad τ b c) (ub_quad τ b' c') := by
  rw [disjoint_left]
  intro v hv hv'
  simp only [ub_quad, mem_filter, mem_univ, true_and] at hv hv'
  rcases h with h | h
  · exact h (hv.1.symm.trans hv'.1)
  · exact h (hv.2.symm.trans hv'.2)

/-- A set of vertices given by a label of `τ` or of the standard labelling, split by the other
labelling. -/
theorem ub_filter_tau_eq {m : ℕ} (τ : Fin (2 * m) → Bool) (c : Bool) :
    ({v | τ v = c} : Finset (Fin (2 * m))) = ub_quad τ true c ∪ ub_quad τ false c := by
  ext v
  simp only [ub_quad, mem_filter, mem_univ, true_and, mem_union]
  cases stdLabelling m v <;> simp

/-- A community of the standard labelling, split by the labels of `τ`. -/
theorem ub_filter_std_eq {m : ℕ} (τ : Fin (2 * m) → Bool) (b : Bool) :
    ({v | stdLabelling m v = b} : Finset (Fin (2 * m))) = ub_quad τ b true ∪ ub_quad τ b false := by
  ext v
  simp only [ub_quad, mem_filter, mem_univ, true_and, mem_union]
  cases τ v <;> simp

/-- The step "Picking `A_w = Z_B ∩ A` and `B_w = Z_A ∩ B` gives the result" of the proof of
Lemma 5, when `Z_A`, the community `true` of `τ`, holds at least `n/4` vertices of `A`. -/
theorem ub_lemma5_of_le {m : ℕ} (G : SimpleGraph (Fin (2 * m))) (τ : Fin (2 * m) → Bool)
    (hτ : τ ∈ balancedLabellings (2 * m)) (hne : ¬ SamePartition (stdLabelling m) τ)
    (hcut : cutSize G τ ≤ cutSize G (stdLabelling m))
    (hle : m ≤ 2 * #(ub_quad τ true true)) :
    ∃ k : ℕ, 1 ≤ k ∧ 4 * k ≤ 2 * m ∧ ∃ Aw ⊆ commA m, ∃ Bw ⊆ commB m, #Aw = k ∧ #Bw = k ∧
      edgesBetween G Aw (commA m \ Aw) + edgesBetween G Bw (commB m \ Bw) ≤
        edgesBetween G Aw (commB m \ Bw) + edgesBetween G Bw (commA m \ Aw) := by
  have hA : commA m = ub_quad τ true true ∪ ub_quad τ true false := ub_filter_std_eq τ true
  have hB : commB m = ub_quad τ false true ∪ ub_quad τ false false := ub_filter_std_eq τ false
  have hdA : Disjoint (ub_quad τ true true) (ub_quad τ true false) :=
    ub_quad_disjoint τ (Or.inr (by decide))
  have hdB : Disjoint (ub_quad τ false true) (ub_quad τ false false) :=
    ub_quad_disjoint τ (Or.inr (by decide))
  have hcA : #(ub_quad τ true true) + #(ub_quad τ true false) = m := by
    rw [← card_union_of_disjoint hdA, ← hA, ub_card_commA]
  have hcT : #(ub_quad τ true true) + #(ub_quad τ false true) = m := by
    rw [← card_union_of_disjoint (ub_quad_disjoint τ (Or.inl (by decide))),
      ← ub_filter_tau_eq τ true, ub_card_true_of_balanced hτ]
  refine ⟨#(ub_quad τ true false), ?_, by omega, ub_quad τ true false,
    hA ▸ subset_union_right, ub_quad τ false true, hB ▸ subset_union_left, rfl, by omega, ?_⟩
  · -- `k ≥ 1`: otherwise `τ` is the standard labelling
    by_contra h0
    have h1 : ub_quad τ true false = ∅ := card_eq_zero.1 (by omega)
    have h2 : ub_quad τ false true = ∅ := card_eq_zero.1 (by omega)
    apply hne
    left
    funext v
    have e1 : v ∉ ub_quad τ true false := by rw [h1]; exact notMem_empty v
    have e2 : v ∉ ub_quad τ false true := by rw [h2]; exact notMem_empty v
    simp only [ub_quad, mem_filter, mem_univ, true_and] at e1 e2
    cases hs : stdLabelling m v <;> cases ht : τ v <;> simp_all
  · have hAw : commA m \ ub_quad τ true false = ub_quad τ true true := by
      rw [hA, union_sdiff_right, sdiff_eq_self_of_disjoint hdA]
    have hBw : commB m \ ub_quad τ false true = ub_quad τ false false := by
      rw [hB, union_sdiff_left, sdiff_eq_self_of_disjoint hdB.symm]
    rw [hAw, hBw]
    unfold cutSize at hcut
    rw [ub_filter_tau_eq τ true, ub_filter_tau_eq τ false, ub_filter_std_eq τ true,
      ub_filter_std_eq τ false] at hcut
    rw [ub_edgesBetween_union_union G (ub_quad_disjoint τ (Or.inl (by decide)))
        (ub_quad_disjoint τ (Or.inl (by decide))),
      ub_edgesBetween_union_union G hdA hdB] at hcut
    have c1 := ub_edgesBetween_comm G (ub_quad τ true true) (ub_quad τ true false)
    have c2 := ub_edgesBetween_comm G (ub_quad τ false true) (ub_quad τ true false)
    have c3 := ub_edgesBetween_comm G (ub_quad τ true true) (ub_quad τ false true)
    omega

/-- The labelling with the two communities exchanged is balanced. -/
theorem ub_flip_mem_balanced {m : ℕ} {τ : Fin (2 * m) → Bool}
    (hτ : τ ∈ balancedLabellings (2 * m)) : (fun v => !τ v) ∈ balancedLabellings (2 * m) := by
  have h := ub_card_true_of_balanced hτ
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
    (fun v => τ v = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
  simp only [balancedLabellings, mem_filter, mem_univ, true_and, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  omega

/-- Exchanging the two communities of `τ` does not change its cut. -/
theorem ub_cutSize_flip {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
    cutSize G (fun v => !τ v) = cutSize G τ := by
  unfold cutSize
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false]
  exact ub_edgesBetween_comm G _ _

/-- **Lemma 5** (`lem:ml-swap`, no label in the paper): if maximum likelihood does not coincide
with the ground truth, that is, if another balanced partition cuts at most as many edges as the
true one, then there are `1 ≤ k ≤ n/4`, `A_w ⊆ A` and `B_w ⊆ B` with `|A_w| = |B_w| = k` and
`E(A_w, B \ B_w) + E(B_w, A \ A_w) ≥ E(A_w, A \ A_w) + E(B_w, B \ B_w)`. -/
theorem lemma5 {m : ℕ} (G : SimpleGraph (Fin (2 * m))) (τ : Fin (2 * m) → Bool)
    (hτ : τ ∈ balancedLabellings (2 * m)) (hne : ¬ SamePartition (stdLabelling m) τ)
    (hcut : cutSize G τ ≤ cutSize G (stdLabelling m)) :
    ∃ k : ℕ, 1 ≤ k ∧ 4 * k ≤ 2 * m ∧ ∃ Aw ⊆ commA m, ∃ Bw ⊆ commB m, #Aw = k ∧ #Bw = k ∧
      edgesBetween G Aw (commA m \ Aw) + edgesBetween G Bw (commB m \ Bw) ≤
        edgesBetween G Aw (commB m \ Bw) + edgesBetween G Bw (commA m \ Aw) := by
  by_cases hle : m ≤ 2 * #(ub_quad τ true true)
  · exact ub_lemma5_of_le G τ hτ hne hcut hle
  · -- "Without loss of generality `Z_A ∩ A ≥ n/4`": otherwise exchange `Z_A` and `Z_B`
    have hne' : ¬ SamePartition (stdLabelling m) (fun v => !τ v) := by
      rintro (h | h)
      · apply hne; right; funext v; have := congrFun h v; simp [← this]
      · apply hne; left; funext v; have := congrFun h v; simpa using this
    have hq : ub_quad (fun v => !τ v) true true = ub_quad τ true false := by
      ext v; simp [ub_quad]
    have hcA : #(ub_quad τ true true) + #(ub_quad τ true false) = m := by
      rw [← card_union_of_disjoint (ub_quad_disjoint τ (Or.inr (by decide))),
        ← ub_filter_std_eq τ true, ← commA, ub_card_commA]
    refine ub_lemma5_of_le G _ (ub_flip_mem_balanced hτ) hne' (by rwa [ub_cutSize_flip]) ?_
    rw [hq]
    omega

section Likelihood

variable {n : ℕ}

/-- The strict form of `graphProb_le_of_cut_le`: for balanced labellings and `0 < q < p < 1`, a
labelling that cuts strictly more edges than another has a strictly smaller likelihood. -/
theorem ub_graphProb_lt_of_cut_lt {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    {σ τ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n) (hτ : τ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) (h : edgesIn G (outPairs τ) < edgesIn G (outPairs σ)) :
    graphProb p q σ G < graphProb p q τ G := by
  rw [graphProb_eq_pow, graphProb_eq_pow, card_inPairs_of_balanced hσ hτ,
    card_outPairs_of_balanced hσ hτ]
  set N := #(inPairs τ)
  set X := #(outPairs τ)
  have hE := edgesIn_inPairs_add_outPairs G σ
  have hE' := edgesIn_inPairs_add_outPairs G τ
  set aσ := edgesIn G (inPairs σ)
  set aτ := edgesIn G (inPairs τ)
  set cσ := edgesIn G (outPairs σ)
  set cτ := edgesIn G (outPairs τ)
  have haN : aτ ≤ N := edgesIn_le G _
  have hcX : cσ ≤ X := by
    have := edgesIn_le G (outPairs σ)
    rwa [card_outPairs_of_balanced hσ hτ] at this
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.le
  have hd0 : d ≠ 0 := by omega
  have haτ : aτ = aσ + d := by omega
  rw [show N - aσ = (N - aτ) + d by omega, show X - cτ = (X - cσ) + d by omega, hd, haτ,
    pow_add, pow_add, pow_add, pow_add]
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hp0 : 0 < p := lt_trans hq hqp
  have key : ((1 - p) * q) ^ d < (p * (1 - q)) ^ d :=
    pow_lt_pow_left₀ (by nlinarith) (mul_nonneg h1p.le hq.le) hd0
  set e₁ := N - (aσ + d)
  set e₂ := X - (cτ + d)
  have hK : 0 < p ^ aσ * (1 - p) ^ e₁ * q ^ cτ * (1 - q) ^ e₂ := by positivity
  calc p ^ aσ * ((1 - p) ^ e₁ * (1 - p) ^ d) * (q ^ cτ * q ^ d * (1 - q) ^ e₂)
      = p ^ aσ * (1 - p) ^ e₁ * q ^ cτ * (1 - q) ^ e₂ * ((1 - p) * q) ^ d := by
        rw [mul_pow]; ring
    _ < p ^ aσ * (1 - p) ^ e₁ * q ^ cτ * (1 - q) ^ e₂ * (p * (1 - q)) ^ d :=
        mul_lt_mul_of_pos_left key hK
    _ = p ^ aσ * p ^ d * (1 - p) ^ e₁ * (q ^ cτ * ((1 - q) ^ e₂ * (1 - q) ^ d)) := by
        rw [mul_pow]; ring

/-- Maximum likelihood is the minimum bisection (Section III), with the cut counted on the pairs
across the communities: for `0 < q < p < 1` and a balanced labelling `σ`, maximum likelihood fails
exactly when another balanced partition cuts at most as many edges as `σ`. -/
theorem ub_mlFails_iff_edgesIn {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    {σ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n)) :
    MLFails p q σ G ↔ ∃ τ ∈ balancedLabellings n, ¬ SamePartition σ τ ∧
      edgesIn G (outPairs τ) ≤ edgesIn G (outPairs σ) := by
  constructor
  · rintro ⟨τ, hτ, hne, hle⟩
    refine ⟨τ, hτ, hne, ?_⟩
    by_contra hlt
    exact absurd hle (not_le.2 (ub_graphProb_lt_of_cut_lt hq hqp hp hτ hσ G (not_le.1 hlt)))
  · rintro ⟨τ, hτ, hne, hle⟩
    exact ⟨τ, hτ, hne, graphProb_le_of_cut_le hq.le hqp.le hp.le hσ hτ G hle⟩

/-- The cut of `τ`, `E(Z_A, Z_B)`, is the number of edges among the pairs across the communities
of `τ`. -/
theorem ub_cutSize_eq_edgesIn (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
    cutSize G τ = edgesIn G (outPairs τ) := by
  classical
  unfold cutSize edgesBetween edgesIn
  symm
  refine card_bij' (fun x _ => orientPair τ x) (fun y _ => sortPair y.1 y.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [outPairs, mem_filter, mem_pairs] at hx
    simp only [mem_filter, mem_product, mem_univ, true_and, orientPair]
    split_ifs with h
    · exact ⟨⟨h, by cases h1 : τ x.2 <;> simp_all⟩, hx.2⟩
    · exact ⟨⟨by cases h1 : τ x.2 <;> simp_all, by simpa using h⟩, hx.2.symm⟩
  · intro y hy
    simp only [mem_filter, mem_product, mem_univ, true_and] at hy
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
    simp only [mem_filter, mem_product, mem_univ, true_and] at hy
    have hne : y.1 ≠ y.2 := fun h => by rw [h] at hy; simp_all
    unfold orientPair sortPair
    split_ifs with h1 h2 h2 <;> simp_all

open Classical in
/-- The edges of `G` across the communities of `τ`, as a set of edges, are as many as the edges
among the pairs across the communities. -/
theorem ub_card_cutEdges_eq_edgesIn (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
    #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ τ u ≠ τ v} = edgesIn G (outPairs τ) := by
  unfold edgesIn
  symm
  refine card_bij (fun x _ => s(x.1, x.2)) ?_ ?_ ?_
  · intro x hx
    simp only [outPairs, mem_filter, mem_pairs] at hx
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hx.2, x.1, x.2, rfl, hx.1.2⟩
  · intro x hx y hy hxy
    simp only [outPairs, mem_filter, mem_pairs] at hx hy
    rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hx.1.1
      rw [h1, h2] at this
      exact lt_asymm this hy.1.1
  · intro e he
    simp only [mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he, u, v, rfl, huv⟩ := he
    have hne : u ≠ v := fun h => huv (h ▸ rfl)
    refine ⟨sortPair u v, ?_, ?_⟩
    · simp only [outPairs, mem_filter]
      refine ⟨⟨sortPair_mem_pairs hne, ?_⟩, (adj_sortPair G u v).2 he⟩
      unfold sortPair; split_ifs
      · exact huv
      · exact fun h => huv h.symm
    · unfold sortPair; split_ifs
      · rfl
      · exact Sym2.eq_swap

end Likelihood

/-- Maximum likelihood is the minimum bisection (Section III), given the standard labelling: for
`0 < q < p < 1`, maximum likelihood fails exactly when another balanced partition cuts at most as
many edges as the true one. -/
theorem mlFails_std_iff {m : ℕ} {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (G : SimpleGraph (Fin (2 * m))) :
    MLFails p q (stdLabelling m) G ↔ ∃ τ ∈ balancedLabellings (2 * m),
      ¬ SamePartition (stdLabelling m) τ ∧ cutSize G τ ≤ cutSize G (stdLabelling m) := by
  simp only [ub_cutSize_eq_edgesIn]
  exact ub_mlFails_iff_edgesIn hq hqp hp (stdLabelling_mem m) G

open Classical in
/-- Maximum likelihood is the minimum bisection (Section III): for `0 < q < p < 1` and a balanced
labelling `σ`, maximum likelihood fails exactly when another balanced partition cuts at most as
many edges of `G` as `σ`. -/
theorem ub_mlFails_iff_cut {n : ℕ} (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (G : SimpleGraph (Fin n)) :
    MLFails p q σ G ↔ ∃ τ ∈ balancedLabellings n, ¬ SamePartition σ τ ∧
      #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ τ u ≠ τ v} ≤
        #{e ∈ G.edgeFinset | ∃ u v, e = s(u, v) ∧ σ u ≠ σ v} := by
  simp only [ub_card_cutEdges_eq_edgesIn]
  exact ub_mlFails_iff_edgesIn hq hqp hp hσ G

section PairsOf

variable {n : ℕ}

/-- Equal sorted pairs come from the same unordered pair. -/
theorem ub_eq_of_sortPair_eq {a b c d : Fin n} (h : sortPair a b = sortPair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold sortPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

/-- The pairs `u < v` with one end in `X` and the other in `Y`: the image of `X × Y` under
`sortPair`. -/
def ub_pairsOf (X Y : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (X ×ˢ Y).image fun x => sortPair x.1 x.2

/-- Sorting is injective on `X × Y` for disjoint `X` and `Y`. -/
theorem ub_sortPair_injOn {X Y : Finset (Fin n)} (h : Disjoint X Y) :
    Set.InjOn (fun x : Fin n × Fin n => sortPair x.1 x.2) (X ×ˢ Y : Finset (Fin n × Fin n)) := by
  intro a ha b hb hab
  simp only [coe_product, Set.mem_prod, mem_coe] at ha hb
  rcases ub_eq_of_sortPair_eq hab with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ hb.2) (disjoint_left.1 h ha.1)

/-- `|ub_pairsOf X Y| = |X| |Y|` for disjoint `X` and `Y`. -/
theorem ub_card_pairsOf {X Y : Finset (Fin n)} (h : Disjoint X Y) :
    #(ub_pairsOf X Y) = #X * #Y := by
  rw [ub_pairsOf, card_image_of_injOn (ub_sortPair_injOn h), card_product]

/-- A pair of `ub_pairsOf X Y` is a sorted pair of `X × Y`. -/
theorem ub_mem_pairsOf {X Y : Finset (Fin n)} {x : Fin n × Fin n} (hx : x ∈ ub_pairsOf X Y) :
    ∃ a ∈ X, ∃ b ∈ Y, x = sortPair a b := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact ⟨y.1, (mem_product.1 hy).1, y.2, (mem_product.1 hy).2, rfl⟩

/-- A pair of `ub_pairsOf X Y` is ordered, and its ends have the same label exactly when the
ends of the unordered pair do. -/
theorem ub_pairsOf_lt_and_label {X Y : Finset (Fin n)} (h : Disjoint X Y) (σ : Fin n → Bool)
    {x : Fin n × Fin n} (hx : x ∈ ub_pairsOf X Y) :
    x.1 < x.2 ∧ ∃ a ∈ X, ∃ b ∈ Y, (σ x.1 = σ x.2 ↔ σ a = σ b) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := ub_mem_pairsOf hx
  have hab : a ≠ b := fun e => disjoint_left.1 h ha (e ▸ hb)
  refine ⟨mem_pairs.1 (sortPair_mem_pairs hab), a, ha, b, hb, ?_⟩
  have := sortPair_symm (g := fun u v => decide (σ u = σ v)) (fun u v => by simp [eq_comm]) a b
  simpa only [decide_eq_decide] using this

/-- `ub_pairsOf X Y` and `ub_pairsOf X' Y'` are disjoint when `X` is disjoint from `X'` and
from `Y'`. -/
theorem ub_disjoint_pairsOf {X Y X' Y' : Finset (Fin n)} (h1 : Disjoint X X')
    (h2 : Disjoint X Y') : Disjoint (ub_pairsOf X Y) (ub_pairsOf X' Y') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := ub_mem_pairsOf hx
  obtain ⟨c, hc, d, hd, hcd⟩ := ub_mem_pairsOf hx'
  rcases ub_eq_of_sortPair_eq hcd with ⟨e, _⟩ | ⟨e, _⟩
  · exact disjoint_left.1 h1 ha (e ▸ hc)
  · exact disjoint_left.1 h2 ha (e ▸ hd)

open Classical in
/-- The edges among the pairs of `ub_pairsOf X Y` are the edges between `X` and `Y`. -/
theorem ub_edges_pairsOf (G : SimpleGraph (Fin n)) {X Y : Finset (Fin n)} (h : Disjoint X Y) :
    #{x ∈ ub_pairsOf X Y | G.Adj x.1 x.2} = edgesBetween G X Y := by
  unfold ub_pairsOf edgesBetween
  rw [filter_image, card_image_of_injOn ((ub_sortPair_injOn h).mono
    (coe_subset.2 (filter_subset _ _)))]
  congr 1
  ext x
  simp only [mem_filter, adj_sortPair]

open Classical in
/-- The edges among the pairs of a disjoint union of sets of pairs. -/
theorem ub_edges_union (G : SimpleGraph (Fin n)) {P P' : Finset (Fin n × Fin n)}
    (h : Disjoint P P') :
    #{x ∈ P ∪ P' | G.Adj x.1 x.2} = #{x ∈ P | G.Adj x.1 x.2} + #{x ∈ P' | G.Adj x.1 x.2} := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

end PairsOf

/-- The event of Eq. (11) for the sets `A_w ⊆ A` and `B_w ⊆ B`:
`E(A_w, B \ B_w) + E(B_w, A \ A_w) ≥ E(A_w, A \ A_w) + E(B_w, B \ B_w)`. -/
def EventSwap {m : ℕ} (Aw Bw : Finset (Fin (2 * m))) (G : SimpleGraph (Fin (2 * m))) : Prop :=
  edgesBetween G Aw (commA m \ Aw) + edgesBetween G Bw (commB m \ Bw) ≤
    edgesBetween G Aw (commB m \ Bw) + edgesBetween G Bw (commA m \ Aw)

/-- The two communities of the standard labelling are disjoint. -/
theorem ub_disjoint_commA_commB (m : ℕ) : Disjoint (commA m) (commB m) := by
  rw [disjoint_left]
  intro v hA hB
  simp only [commA, commB, mem_filter, mem_univ, true_and] at hA hB
  rw [hA] at hB; exact Bool.noConfusion hB

/-- **Eq. (11)** (`eq:def:Pnk_1`) and the identity after Eq. (12): for `A_w ⊆ A` and `B_w ⊆ B` of
size `k`, `P_n^{(k)} = T(2k(n/2 - k), p, q, 0)`. -/
theorem eq11 (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {m k : ℕ} (Aw Bw : Finset (Fin (2 * m)))
    (hA : Aw ⊆ commA m) (hB : Bw ⊆ commB m) (hAk : #Aw = k) (hBk : #Bw = k) :
    stdProb α β m (EventSwap Aw Bw) =
      tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 := by
  classical
  have hAB := ub_disjoint_commA_commB m
  -- the four sets of pairs of the event
  have d1 : Disjoint Aw (commA m \ Aw) := disjoint_sdiff
  have d2 : Disjoint Bw (commB m \ Bw) := disjoint_sdiff
  have d3 : Disjoint Aw (commB m \ Bw) := disjoint_of_subset_left hA (disjoint_of_subset_right
    sdiff_subset hAB)
  have d4 : Disjoint Bw (commA m \ Aw) := disjoint_of_subset_left hB (disjoint_of_subset_right
    sdiff_subset hAB.symm)
  have dAwBw : Disjoint Aw Bw := disjoint_of_subset_left hA (disjoint_of_subset_right hB hAB)
  set S := ub_pairsOf Aw (commA m \ Aw) ∪ ub_pairsOf Bw (commB m \ Bw) with hS
  set T := ub_pairsOf Aw (commB m \ Bw) ∪ ub_pairsOf Bw (commA m \ Aw) with hT
  have dS : Disjoint (ub_pairsOf Aw (commA m \ Aw)) (ub_pairsOf Bw (commB m \ Bw)) :=
    ub_disjoint_pairsOf dAwBw d3
  have dT : Disjoint (ub_pairsOf Aw (commB m \ Bw)) (ub_pairsOf Bw (commA m \ Aw)) :=
    ub_disjoint_pairsOf dAwBw d1
  have hlab : ∀ u ∈ commA m, ∀ v ∈ commA m, stdLabelling m u = stdLabelling m v := by
    intro u hu v hv
    simp only [commA, mem_filter, mem_univ, true_and] at hu hv
    rw [hu, hv]
  have hlabB : ∀ u ∈ commB m, ∀ v ∈ commB m, stdLabelling m u = stdLabelling m v := by
    intro u hu v hv
    simp only [commB, mem_filter, mem_univ, true_and] at hu hv
    rw [hu, hv]
  have hlabAB : ∀ u ∈ commA m, ∀ v ∈ commB m, stdLabelling m u ≠ stdLabelling m v := by
    intro u hu v hv
    simp only [commA, commB, mem_filter, mem_univ, true_and] at hu hv
    rw [hu, hv]; exact Bool.noConfusion
  have hSin : ∀ x ∈ S, x.1 < x.2 ∧ stdLabelling m x.1 = stdLabelling m x.2 := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨hlt, a, ha, b, hb, hiff⟩ := ub_pairsOf_lt_and_label d1 (stdLabelling m) hx
      exact ⟨hlt, hiff.2 (hlab a (hA ha) b (mem_sdiff.1 hb).1)⟩
    · obtain ⟨hlt, a, ha, b, hb, hiff⟩ := ub_pairsOf_lt_and_label d2 (stdLabelling m) hx
      exact ⟨hlt, hiff.2 (hlabB a (hB ha) b (mem_sdiff.1 hb).1)⟩
  have hTout : ∀ x ∈ T, x.1 < x.2 ∧ stdLabelling m x.1 ≠ stdLabelling m x.2 := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨hlt, a, ha, b, hb, hiff⟩ := ub_pairsOf_lt_and_label d3 (stdLabelling m) hx
      exact ⟨hlt, fun e => hlabAB a (hA ha) b (mem_sdiff.1 hb).1 (hiff.1 e)⟩
    · obtain ⟨hlt, a, ha, b, hb, hiff⟩ := ub_pairsOf_lt_and_label d4 (stdLabelling m) hx
      exact ⟨hlt, fun e => hlabAB b (mem_sdiff.1 hb).1 a (hB ha) (hiff.1 e).symm⟩
  have hST : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    exact (hTout x hxT).2 (hSin x hxS).2
  have hcA : #(commA m \ Aw) = m - k := by
    rw [card_sdiff_of_subset hA, ub_card_commA, hAk]
  have hcB : #(commB m \ Bw) = m - k := by
    rw [card_sdiff_of_subset hB, ub_card_commB, hBk]
  have hcS : #S = 2 * k * (m - k) := by
    rw [hS, card_union_of_disjoint dS, ub_card_pairsOf d1, ub_card_pairsOf d2, hAk, hBk, hcA,
      hcB]; ring
  have hcT : #T = 2 * k * (m - k) := by
    rw [hT, card_union_of_disjoint dT, ub_card_pairsOf d3, ub_card_pairsOf d4, hAk, hBk, hcA,
      hcB]; ring
  have hev : EventSwap Aw Bw = fun G => (fun a b => a ≤ b) #{x ∈ S | G.Adj x.1 x.2}
      #{x ∈ T | G.Adj x.1 x.2} := by
    funext G
    simp only [EventSwap, hS, hT, ub_edges_union G dS, ub_edges_union G dT,
      ub_edges_pairsOf G d1, ub_edges_pairsOf G d2, ub_edges_pairsOf G d3,
      ub_edges_pairsOf G d4]
  unfold stdProb
  rw [hev, condProb_counts (edgeProb_mem_Icc hα _) (edgeProb_mem_Icc hβ _) (stdLabelling m) S T
    hST hSin hTout, hcS, hcT]
  unfold tailT tailTgen
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  apply propext
  rw [sub_nonneg]
  exact_mod_cast Iff.rfl

/-- A positive `edgeProb c n` has a positive constant `c`. -/
theorem ub_pos_of_edgeProb_pos {c : ℝ} {n : ℕ} (h : 0 < edgeProb c n) : 0 < c := by
  by_contra hc
  push Not at hc
  have : c * Real.log n / n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (Real.log_natCast_nonneg n))
      (Nat.cast_nonneg n)
  exact absurd h (not_lt.2 ((min_le_right _ _).trans this))

/-- **Eq. (12)** (`eq:pF_unionbound_ITub`): `P(F) ≤ ∑_{k=1}^{n/4} C(n/2, k)² P_n^{(k)}`, for
`0 < q < p < 1`. -/
theorem eq12 {α β : ℝ} (m : ℕ) (hq : 0 < edgeProb β (2 * m))
    (hqp : edgeProb β (2 * m) < edgeProb α (2 * m)) (hp : edgeProb α (2 * m) < 1) :
    stdProb α β m (EventF α β m) ≤
      ∑ k ∈ Icc 1 (2 * m / 4), (m.choose k : ℝ) ^ 2 *
        tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 := by
  classical
  have hβ : 0 ≤ β := (ub_pos_of_edgeProb_pos hq).le
  have hα : 0 ≤ α := (ub_pos_of_edgeProb_pos (hq.trans hqp)).le
  have hpI := edgeProb_mem_Icc hα (2 * m)
  have hqI := edgeProb_mem_Icc hβ (2 * m)
  -- the choices of `k`, `A_w` and `B_w`
  set s := (Icc 1 (2 * m / 4)).sigma fun k =>
    (powersetCard k (commA m)) ×ˢ (powersetCard k (commB m)) with hs
  have himp : ∀ G, EventF α β m G → ∃ i ∈ s, EventSwap i.2.1 i.2.2 G := by
    intro G hF
    obtain ⟨τ, hτ, hne, hcut⟩ := (mlFails_std_iff hq hqp hp G).1 hF
    obtain ⟨k, hk1, hk4, Aw, hAw, Bw, hBw, hAk, hBk, hev⟩ := lemma5 G τ hτ hne hcut
    refine ⟨⟨k, (Aw, Bw)⟩, ?_, hev⟩
    simp only [hs, mem_sigma, mem_Icc, mem_product, mem_powersetCard]
    exact ⟨⟨hk1, by omega⟩, ⟨hAw, hAk⟩, ⟨hBw, hBk⟩⟩
  calc stdProb α β m (EventF α β m)
      ≤ stdProb α β m (fun G => ∃ i ∈ s, EventSwap i.2.1 i.2.2 G) :=
        condProb_mono hpI hqI _ himp
    _ ≤ ∑ i ∈ s, stdProb α β m (EventSwap i.2.1 i.2.2) := condProb_exists_le hpI hqI _ s _
    _ = _ := by
        rw [hs, sum_sigma]
        refine sum_congr rfl fun k _ => ?_
        have hterm : ∀ x ∈ (powersetCard k (commA m)) ×ˢ (powersetCard k (commB m)),
            stdProb α β m (EventSwap x.1 x.2) =
              tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 := by
          intro x hx
          obtain ⟨h1, h2⟩ := mem_product.1 hx
          exact eq11 α β hα hβ x.1 x.2 (mem_powersetCard.1 h1).1 (mem_powersetCard.1 h2).1
            (mem_powersetCard.1 h1).2 (mem_powersetCard.1 h2).2
        rw [sum_congr rfl hterm, sum_const, card_product, card_powersetCard, card_powersetCard,
          ub_card_commA, ub_card_commB, nsmul_eq_mul]
        push_cast
        ring

/-- `T(N, p, q, x) ≥ 0` for `p, q ∈ [0, 1]`. -/
theorem ub_tailT_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) (x : ℝ) : 0 ≤ tailT N p q x := by
  unfold tailT tailTgen binPMF
  refine sum_nonneg fun k _ => sum_nonneg fun l _ => ?_
  split_ifs
  · have h1 : 0 ≤ 1 - p := by linarith [hp.2]
    have h2 : 0 ≤ 1 - q := by linarith [hq.2]
    have := hp.1
    have := hq.1
    positivity
  · exact le_rfl

/-- `log n / n → 0`. -/
theorem ub_tendsto_log_div : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simp only [pow_one, one_mul, add_zero] at h
  exact h

/-- "For sufficiently large `n`, `1 ≤ k ≤ n/4`: `log 2k - (2k/n) log n ≥ (1/3) log(2k)`" (proof of
Theorem 2). -/
theorem log_two_mul_sub_ge :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 4 * k ≤ n →
      1 / 3 * log (2 * k) ≤ log (2 * k) - 2 * k / n * log n := by
  have hl2 : 0 < log 2 / 3 := by have := Real.log_pos one_lt_two; positivity
  filter_upwards [eventually_ge_atTop 16, ub_tendsto_log_div.eventually (gt_mem_nhds hl2)]
    with n hn16 hsmall k hk1 hk4
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hLn : 0 ≤ log n / n := div_nonneg (Real.log_natCast_nonneg n) hn0.le
  -- `x ↦ (2/3) log x - (log n / n) x` is concave, so its minimum on `[2, n/2]` is at an end
  set F : ℝ → ℝ := (fun x => (2 / 3 : ℝ) • log x) - fun x => (log n / n) • x with hF
  have hconc : ConcaveOn ℝ (Set.Ioi 0) F :=
    (strictConcaveOn_log_Ioi.concaveOn.smul (by norm_num)).sub
      ((convexOn_id (convex_Ioi 0)).smul hLn)
  have hz : 2 * (k : ℝ) ∈ Set.Icc (2 : ℝ) ((n : ℝ) / 2) := by
    constructor
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · have : (4 * k : ℝ) ≤ n := by exact_mod_cast hk4
      linarith
  have hmin := hconc.min_le_of_mem_Icc (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by simp only [Set.mem_Ioi]; linarith : (n : ℝ) / 2 ∈ Set.Ioi (0 : ℝ)) hz
  -- the value at `2`
  have hF2 : 0 ≤ F 2 := by
    simp only [hF, Pi.sub_apply, smul_eq_mul]
    linarith
  -- the value at `n/2`, for `n ≥ 16`
  have hFn : 0 ≤ F (n / 2) := by
    simp only [hF, Pi.sub_apply, smul_eq_mul]
    have h16 : log 16 ≤ log n := Real.log_le_log (by norm_num) hnR
    have h16' : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [log_div hn0.ne' two_ne_zero, div_mul_div_comm, mul_comm (log n) n,
      mul_div_mul_left _ _ hn0.ne']
    linarith
  have hFz := (le_min hF2 hFn).trans hmin
  simp only [hF, Pi.sub_apply, smul_eq_mul] at hFz
  have : 2 * k / n * log n = log n / n * (2 * k) := by ring
  rw [this]
  linarith

/-- `exp(-(2/3) k (log 2k - 3)) ≤ exp(-k)` for `k ≥ 365`, where `log 2k ≥ 6`. -/
theorem ub_exp_term_le {k : ℕ} (hk : 365 ≤ k) :
    exp (-(2 / 3) * k * (log (2 * k) - 3)) ≤ exp (-k) := by
  have hkR : (365 : ℝ) ≤ k := by exact_mod_cast hk
  have h6 : 6 ≤ log (2 * k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : exp 1 ^ 6 ≤ 3 ^ 6 :=
      pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_three.le 6
    rw [Real.exp_one_pow] at h3
    push_cast at h3
    linarith
  apply exp_le_exp.2
  nlinarith

/-- "`∑_{k=1}^{n/4} exp[-(2/3) k (log 2k - 3)] = O(1)`" (proof of Theorem 2): the partial sums are
bounded. -/
theorem sum_exp_bounded :
    ∃ B : ℝ, ∀ K : ℕ, ∑ k ∈ Icc 1 K, exp (-(2 / 3) * k * (log (2 * k) - 3)) ≤ B := by
  have hsum : Summable fun k : ℕ => exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
    refine Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat ?_
    filter_upwards [eventually_ge_atTop 365] with k hk
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact ub_exp_term_le hk
  exact ⟨_, fun K => hsum.sum_le_tsum _ fun k _ => (exp_pos _).le⟩

/-- For `0 < β < α` and `n` large, `0 < q < p < 1`. -/
theorem ub_edgeProb_eventually {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∀ᶠ n : ℕ in atTop, 0 < edgeProb β n ∧ edgeProb β n < edgeProb α n ∧ edgeProb α n < 1 := by
  have h0 : Tendsto (fun n : ℕ => α * (log n / n)) atTop (𝓝 0) := by
    simpa using ub_tendsto_log_div.const_mul α
  filter_upwards [edgeProb_eventually_eq α, edgeProb_eventually_eq β, eventually_ge_atTop 2,
    h0.eventually (gt_mem_nhds zero_lt_one)] with n hα' hβ' hn hs
  rw [hα', hβ']
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log n := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨by positivity, div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hβα hlog) hn0, ?_⟩
  rwa [mul_div_assoc]

/-- `m ↦ 2m` tends to infinity. -/
theorem ub_tendsto_two_mul : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
  tendsto_atTop_mono (fun m => show id m ≤ 2 * m by simp only [id]; omega) tendsto_id

/-- `(ne/(2k))^{2k} = exp(2k(log n - log 2k + 1))` for `n = 2m`, the bound of `C(n/2, k)²` in
Eq. (14). -/
theorem ub_mul_exp_div_pow_sq {m k : ℕ} (hm : (0 : ℝ) < m) (hk : (0 : ℝ) < k) :
    ((m * exp 1 / k : ℝ) ^ k) ^ 2 = exp (2 * k * (log (2 * m) - log (2 * k) + 1)) := by
  have hx : 0 < (m : ℝ) * exp 1 / k := by positivity
  rw [← exp_log hx, ← exp_natCast_mul, ← exp_natCast_mul]
  congr 1
  rw [log_div (by positivity) hk.ne', log_mul hm.ne' (exp_pos 1).ne', log_exp,
    log_mul two_ne_zero hm.ne', log_mul two_ne_zero hk.ne']
  push_cast
  ring

/-- **Eq. (14)** (`eq:outsidelemmaboundpf5_IT_ub`): combining (12) and (13) with
`C(n, k) ≤ (ne/k)^k`, for `n = 2m` sufficiently large,
`P(F) ≤ ∑_{k=1}^{n/4} exp[2k(log n - log 2k + 1 - (1 - 2k/n) f(α, β) log n)]`. -/
theorem eq14 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∀ᶠ m : ℕ in atTop, stdProb α β m (EventF α β m) ≤
      ∑ k ∈ Icc 1 (2 * m / 4), exp (2 * k * (log (2 * m) - log (2 * k) + 1 -
        (1 - 2 * k / (2 * m)) * thresholdF α β * log (2 * m))) := by
  have hα : 0 < α := hβ.trans hβα
  have hsmall : ∀ᶠ m : ℕ in atTop, α * log (2 * m) / (2 * m) ≤ 1 := by
    have h0 : Tendsto (fun n : ℕ => α * (log n / n)) atTop (𝓝 0) := by
      simpa using ub_tendsto_log_div.const_mul α
    filter_upwards [ub_tendsto_two_mul.eventually (h0.eventually (gt_mem_nhds zero_lt_one))]
      with m hm
    push_cast at hm
    rw [mul_div_assoc]
    exact hm.le
  filter_upwards [hsmall, ub_tendsto_two_mul.eventually (ub_edgeProb_eventually hβ hβα),
    eventually_ge_atTop 1] with m h8 hpq hm
  obtain ⟨hq, hqp, hp⟩ := hpq
  refine (eq12 m hq hqp hp).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hk1, hk4⟩ := mem_Icc.1 hk
  have hkm : k ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have h13 := eq13 hβ.le hβα.le m k hkm h8
  have hT0 := ub_tailT_nonneg (edgeProb_mem_Icc hα.le (2 * m)) (edgeProb_mem_Icc hβ.le (2 * m))
    (2 * k * (m - k)) 0
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.choose_le_mul_exp_div_pow m k) 2)
    h13 hT0 (by positivity)).trans (le_of_eq ?_)
  rw [ub_mul_exp_div_pow_sq hmR hkR, ← exp_add]
  congr 1
  rw [Nat.cast_sub hkm]
  field_simp
  ring

/-- Eq. (14) as Lemma 8 gives it (`eq:outsidelemmaboundpf5_IT_ub`): for every `η > 0` and `n = 2m`
sufficiently large,
`P(F) ≤ ∑_{k=1}^{n/4} exp[2k(log n - log 2k + 1 - (1 - 2k/n) (f(α, β) - η) log n)]`.

Lemma 8, from which the paper takes (13), has an `o(1)` in the exponent that (13) and (14) drop.
This is the bound with that `o(1)`, and the proof of Theorem 2 uses it, so that it rests on Lemma 8
as in the paper. The bound without it, `eq14`, rests on `eq13`, which is proved by the Chernoff
bound. -/
theorem eq14_of_lemma8 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, stdProb α β m (EventF α β m) ≤
      ∑ k ∈ Icc 1 (2 * m / 4), exp (2 * k * (log (2 * m) - log (2 * k) + 1 -
        (1 - 2 * k / (2 * m)) * (thresholdF α β - η) * log (2 * m))) := by
  have hα : 0 < α := hβ.trans hβα
  filter_upwards [lemma8 hβ hβα hη,
    ub_tendsto_two_mul.eventually (ub_edgeProb_eventually hβ hβα), eventually_ge_atTop 1]
    with m h8 hpq hm
  obtain ⟨hq, hqp, hp⟩ := hpq
  refine (eq12 m hq hqp hp).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hk1, hk4⟩ := mem_Icc.1 hk
  have hkm : k ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have h13 := h8 k hk1 (by omega)
  have hT0 := ub_tailT_nonneg (edgeProb_mem_Icc hα.le (2 * m)) (edgeProb_mem_Icc hβ.le (2 * m))
    (2 * k * (m - k)) 0
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.choose_le_mul_exp_div_pow m k) 2)
    h13 hT0 (by positivity)).trans (le_of_eq ?_)
  rw [ub_mul_exp_div_pow_sq hmR hkR, ← exp_add]
  congr 1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm]
  push_cast
  field_simp
  ring

/-- The bound of the proof of Theorem 2 (`eq:with14epsilon_14`), under the hypothesis (15): if
`(α + β)/2 - √(αβ) ≥ 1 + ε`, there is `c > 0` with `P(F) ≤ c n^{-ε/4}` for `n` sufficiently large.
The `o(1)` of Lemma 8 is at most `ε/2` for `n` large, and the factor `1/2 - k/n ≥ 1/4` leaves the
exponent `ε/4` of the paper. -/
theorem upperBound_rate {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {ε : ℝ} (hε : 0 < ε)
    (h : 1 + ε ≤ thresholdF α β) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      stdProb α β m (EventF α β m) ≤ c * (2 * m : ℝ) ^ (-(ε / 4)) := by
  obtain ⟨B, hB⟩ := sum_exp_bounded
  have hB0 : 0 ≤ B := by simpa using hB 0
  refine ⟨B + 1, by linarith, ?_⟩
  filter_upwards [ub_tendsto_two_mul.eventually log_two_mul_sub_ge,
    eq14_of_lemma8 hβ hβα (half_pos hε), eventually_ge_atTop 1] with m hlog h14 hm
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set L := log (2 * m : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set F := thresholdF α β - ε / 2 with hF
  have hF1 : 1 + ε / 2 ≤ F := by linarith
  refine h14.trans ?_
  have hterm : ∀ k ∈ Icc 1 (2 * m / 4), exp (2 * k * (L - log (2 * k) + 1 -
      (1 - 2 * k / (2 * m)) * F * L)) ≤
        exp (-(ε / 4) * L) * exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
    intro k hk
    obtain ⟨hk1, hk4⟩ := mem_Icc.1 hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk4R : (4 * k : ℝ) ≤ 2 * m := by exact_mod_cast (show 4 * k ≤ 2 * m by omega)
    have h13 := hlog k hk1 (by omega)
    push_cast at h13
    rw [← hL] at h13
    set t := 2 * (k : ℝ) / (2 * m) with ht
    have ht2 : t ≤ 1 / 2 := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have ht0 : 0 ≤ t := by positivity
    rw [← exp_add]
    apply exp_le_exp.2
    have hc : (1 - t) * L + ε / 8 * L ≤ (1 - t) * F * L := by
      have h2 : (1 - t) * (1 + ε / 2) * L ≤ (1 - t) * F * L := by
        have := mul_le_mul_of_nonneg_left hF1 (mul_nonneg (by linarith : 0 ≤ 1 - t) hL0)
        nlinarith
      have h3 : ε / 8 * L ≤ (1 - t) * (ε / 2) * L :=
        mul_le_mul_of_nonneg_right (by nlinarith) hL0
      nlinarith
    have step1 : 2 * k * (L - log (2 * k) + 1 - (1 - t) * F * L) ≤
        -(k * ε / 4) * L - 2 * k * (log (2 * k) - t * L - 1) := by
      have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * k)
      nlinarith
    have step2 : -(2 * k) * (log (2 * k) - t * L - 1) ≤ -(2 / 3) * k * (log (2 * k) - 3) := by
      have := mul_le_mul_of_nonneg_left h13 (by positivity : (0 : ℝ) ≤ 2 * k)
      nlinarith
    have step3 : -(k * ε / 4) * L ≤ -(ε / 4) * L := by
      have : ε / 4 ≤ k * ε / 4 := by nlinarith
      nlinarith
    linarith
  calc _ ≤ ∑ k ∈ Icc 1 (2 * m / 4), exp (-(ε / 4) * L) *
          exp (-(2 / 3) * k * (log (2 * k) - 3)) := sum_le_sum hterm
    _ = exp (-(ε / 4) * L) * ∑ k ∈ Icc 1 (2 * m / 4), exp (-(2 / 3) * k * (log (2 * k) - 3)) := by
        rw [mul_sum]
    _ ≤ exp (-(ε / 4) * L) * (B + 1) :=
        mul_le_mul_of_nonneg_left ((hB _).trans (by linarith)) (exp_pos _).le
    _ = (B + 1) * (2 * m : ℝ) ^ (-(ε / 4)) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm, ← hL, mul_comm L]

section Connectivity

open External.ErdosRenyi1959 (erGraphProb erProb tendsto_erProb_connected)

/-- The probability of a graph in `G(N, p)` is its probability in the model with `p = q`. -/
theorem ub_erGraphProb_eq {N : ℕ} (p : ℝ) (σ : Fin N → Bool) (H : SimpleGraph (Fin N)) :
    erGraphProb p H = graphProb p p σ H := by
  unfold erGraphProb graphProb
  refine prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
  rw [ite_self]

/-- If `σ` is constant on the image of a strictly monotone map `e : Fin N → Fin n`, the graph
that `G` induces on that image, `G.comap e`, is a `G(N, p)` graph: its law under the model given
`σ` is that of `G(N, p)`. -/
theorem ub_condProb_comap {n N : ℕ} (p q : ℝ) (σ : Fin n → Bool) {e : Fin N → Fin n}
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
  -- the pairs outside `P` do not change the graph induced on the image of `e`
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
          ub_erGraphProb_eq p (fun _ => true), graphProb_graphOfPairs p p _ hb,
          card_image_of_injective _ hfinj, hP, card_image_of_injective _ hfinj]
        simp only [pairWeight, ite_self, prod_const, card_sdiff_of_subset hb]

/-- The vertices of `A`: `i ↦ i`. -/
def ub_embA (m : ℕ) : Fin m → Fin (2 * m) := fun i => ⟨i, by omega⟩

/-- The vertices of `B`: `i ↦ m + i`. -/
def ub_embB (m : ℕ) : Fin m → Fin (2 * m) := fun i => ⟨m + i, by omega⟩

/-- The vertices of `A` are in increasing order. -/
theorem ub_embA_strictMono (m : ℕ) : StrictMono (ub_embA m) := fun i j h => by
  simp only [ub_embA, Fin.mk_lt_mk]; exact h

/-- The vertices of `B` are in increasing order. -/
theorem ub_embB_strictMono (m : ℕ) : StrictMono (ub_embB m) := fun i j h => by
  simp only [ub_embB, Fin.mk_lt_mk]; exact Nat.add_lt_add_left h m

/-- The vertices of `A` are labelled `true`. -/
theorem ub_std_embA (m : ℕ) (i : Fin m) : stdLabelling m (ub_embA m i) = true := by
  simp [stdLabelling, ub_embA]

/-- The vertices of `B` are labelled `false`. -/
theorem ub_std_embB (m : ℕ) (i : Fin m) : stdLabelling m (ub_embB m i) = false := by
  simp [stdLabelling, ub_embB]

/-- A labelling that cuts no edge of `G` is constant on a set on which `G` is connected. -/
theorem ub_const_of_connected {n N : ℕ} {G : SimpleGraph (Fin n)} {e : Fin N → Fin n}
    {τ : Fin n → Bool} (hG : (G.comap e).Connected) (hτ : ∀ u v, G.Adj u v → τ u = τ v)
    (i j : Fin N) : τ (e i) = τ (e j) := by
  obtain ⟨w⟩ := hG.preconnected i j
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hτ _ _ h).trans ih

/-- With `q = 0`, a labelling of positive likelihood cuts no edge. -/
theorem ub_no_cut_of_graphProb_pos {n : ℕ} {p : ℝ} {τ : Fin n → Bool} {G : SimpleGraph (Fin n)}
    (h : 0 < graphProb p 0 τ G) : ∀ u v, G.Adj u v → τ u = τ v := by
  classical
  intro u v huv
  by_contra hne
  have hpos : 0 < edgesIn G (outPairs τ) := by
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

/-- The remark after Theorem 2, the deterministic step: with `β = 0` (`q = 0`), if both
communities are connected, maximum likelihood fails on no graph of positive probability, since
every other balanced partition cuts an edge inside a community. -/
theorem ub_not_connected_of_mlFails {m : ℕ} {p : ℝ} (G : SimpleGraph (Fin (2 * m)))
    (hpos : 0 < graphProb p 0 (stdLabelling m) G) (hF : MLFails p 0 (stdLabelling m) G) :
    ¬ (G.comap (ub_embA m)).Connected ∨ ¬ (G.comap (ub_embB m)).Connected := by
  obtain ⟨τ, hτ, hne, hle⟩ := hF
  have hcut := ub_no_cut_of_graphProb_pos (hpos.trans_le hle)
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨hA, hB⟩ := hc
  obtain ⟨i0⟩ := hA.nonempty
  have hm : 0 < m := Fin.pos i0
  -- `τ` is constant on `A` and on `B`
  have hτv : ∀ v : Fin (2 * m), τ v =
      if stdLabelling m v then τ (ub_embA m i0) else τ (ub_embB m i0) := by
    intro v
    by_cases hv : v.val < m
    · have hv' : v = ub_embA m ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hv', ub_std_embA, ite_eq_left rfl]
      exact ub_const_of_connected hA hcut _ _
    · have hv' : v = ub_embB m ⟨v.val - m, by omega⟩ := Fin.ext (by simp only [ub_embB]; omega)
      rw [hv', ub_std_embB]
      exact ub_const_of_connected hB hcut _ _
  generalize τ (ub_embA m i0) = a at hτv
  generalize τ (ub_embB m i0) = b at hτv
  have hcard := ub_card_true_of_balanced hτ
  apply hne
  cases a <;> cases b
  · exfalso
    have : ({v | τ v = true} : Finset (Fin (2 * m))) = ∅ := by
      ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, hτv v]
      cases stdLabelling m v <;> simp
    rw [this, card_empty] at hcard
    omega
  · right; funext v; rw [hτv v]; cases stdLabelling m v <;> rfl
  · left; funext v; rw [hτv v]; cases stdLabelling m v <;> rfl
  · exfalso
    have : ({v | τ v = true} : Finset (Fin (2 * m))) = univ := by
      ext v; simp only [mem_filter, mem_univ, true_and, iff_true, hτv v]
      cases stdLabelling m v <;> simp
    rw [this, card_univ, Fintype.card_fin] at hcard
    omega

/-- Monotonicity of probabilities up to the graphs of probability `0`. -/
theorem ub_condProb_le_of_imp {n : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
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

/-- `q = 0` when `β = 0`. -/
theorem ub_edgeProb_zero (n : ℕ) : edgeProb 0 n = 0 := by
  simp [edgeProb]

/-- The case `β = 0` of Theorem 2 (the paper's remark after the statement): `P(F)` is at most the
probability that `A` or `B` is not connected, and each community is a `G(n/2, α log n / n)`
graph, connected with high probability for `α > 2` (Erdős and Rényi). -/
theorem ub_theorem2_std_zero {α : ℝ} (h : 1 < thresholdF α 0) :
    Tendsto (fun m => stdProb α 0 m (EventF α 0 m)) atTop (𝓝 0) := by
  have hα2 : 2 < α := by
    simp only [thresholdF, mul_zero, Real.sqrt_zero, sub_zero, add_zero] at h
    linarith
  have hα : 0 ≤ α := by linarith
  set pr : ℕ → ℝ := fun N => edgeProb α (2 * N) with hpr
  -- `G(N, p_N)` is connected with high probability, with `p_N ≥ (α/2) log N / N`
  have hER : Tendsto (fun N => erProb N (pr N) fun H => H.Connected) atTop (𝓝 1) := by
    refine tendsto_erProb_connected (c := α / 2) (by linarith) (fun N => min_le_left _ _) ?_
    have h0 : Tendsto (fun N : ℕ => α / 2 * (log N / N)) atTop (𝓝 0) := by
      simpa using ub_tendsto_log_div.const_mul (α / 2)
    filter_upwards [h0.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with N hN hN1
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    simp only [hpr, edgeProb]
    refine le_min (by rw [mul_div_assoc]; exact hN.le) ?_
    push_cast
    have hlog : log N ≤ log (2 * N) := Real.log_le_log (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_left hlog (mul_nonneg hα (by linarith : (0 : ℝ) ≤ N))
    nlinarith
  -- `P(F) ≤ P(A not connected) + P(B not connected) = 2 (1 - P(G(n/2, p) connected))`
  have hle : ∀ m : ℕ, stdProb α 0 m (EventF α 0 m) ≤
      2 * (1 - erProb m (pr m) fun H => H.Connected) := by
    intro m
    have hpI := edgeProb_mem_Icc hα (2 * m)
    have hqI := edgeProb_mem_Icc (le_refl 0) (2 * m)
    have hcA := ub_condProb_comap (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (ub_embA_strictMono m) (fun i j => by rw [ub_std_embA, ub_std_embA])
      (fun H => H.Connected)
    have hcB := ub_condProb_comap (edgeProb α (2 * m)) (edgeProb 0 (2 * m)) (stdLabelling m)
      (ub_embB_strictMono m) (fun i j => by rw [ub_std_embB, ub_std_embB])
      (fun H => H.Connected)
    have hnA := condProb_add_condProb_not hpI hqI (stdLabelling m)
      (fun G => (G.comap (ub_embA m)).Connected)
    have hnB := condProb_add_condProb_not hpI hqI (stdLabelling m)
      (fun G => (G.comap (ub_embB m)).Connected)
    have hor := condProb_or_le hpI hqI (stdLabelling m)
      (fun G => ¬ (G.comap (ub_embA m)).Connected) (fun G => ¬ (G.comap (ub_embB m)).Connected)
    have himp : stdProb α 0 m (EventF α 0 m) ≤ condProb (edgeProb α (2 * m)) (edgeProb 0 (2 * m))
        (stdLabelling m) (fun G => ¬ (G.comap (ub_embA m)).Connected ∨
          ¬ (G.comap (ub_embB m)).Connected) := by
      refine ub_condProb_le_of_imp hpI hqI _ fun G hF hpos => ?_
      unfold EventF at hF
      rw [ub_edgeProb_zero] at hpos hF
      exact ub_not_connected_of_mlFails G hpos hF
    unfold stdProb at himp ⊢
    simp only [hpr]
    rw [hcA] at hnA
    rw [hcB] at hnB
    linarith
  have hlim : Tendsto (fun m : ℕ => 2 * (1 - erProb m (pr m) fun H => H.Connected)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hER).const_mul 2
  exact squeeze_zero (fun m => condProb_nonneg (edgeProb_mem_Icc hα (2 * m))
    (edgeProb_mem_Icc (le_refl 0) (2 * m)) _ _) hle hlim

end Connectivity

/-- **Theorem 2** (`theorem:main_upperbound_2`) given the standard labelling: for `α > β ≥ 0`
with `f(α, β) > 1`, `P(F) → 0`. For `β > 0` it is the bound `P(F) ≤ c n^{-ε/4}` with
`ε = f(α, β) - 1`; for `β = 0`, the paper's remark on the connectivity of Erdős–Rényi graphs. -/
theorem theorem2_std {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < thresholdF α β) :
    Tendsto (fun m => stdProb α β m (EventF α β m)) atTop (𝓝 0) := by
  rcases hβ.lt_or_eq with hβ0 | hβ0
  · -- `β > 0`: the bound under (15) with `ε = f(α, β) - 1`
    obtain ⟨c, _, hev⟩ := upperBound_rate hβ0 hβα (sub_pos.2 h) (by linarith)
    have h2m : Tendsto (fun m : ℕ => (2 * m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    have hlim : Tendsto (fun m : ℕ => c * (2 * m : ℝ) ^ (-((thresholdF α β - 1) / 4))) atTop
        (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < (thresholdF α β - 1) / 4)).comp
        h2m).const_mul c
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun m => condProb_nonneg
      (edgeProb_mem_Icc (by linarith) (2 * m)) (edgeProb_mem_Icc hβ (2 * m)) _ _) hev hlim
  · subst hβ0
    exact ub_theorem2_std_zero h

end Abbe2016
