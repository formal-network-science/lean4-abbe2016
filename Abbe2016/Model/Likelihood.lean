module

public import Abbe2016.Model.Basic

/-! # The likelihood of a labelling as a function of its cut

For a labelling `τ`, the probability of `G` (the likelihood of `τ` given `G`) is
`p^{e_in} (1 - p)^{W - e_in} q^{e_out} (1 - q)^{X - e_out}`, where `W` and `X` are the numbers of
pairs inside and across the communities of `τ`, and `e_in`, `e_out` the numbers of edges among them
(`graphProb_eq_pow`). For balanced labellings `W` and `X` do not depend on the labelling, and
`e_in + e_out` is the number of edges of `G`: the likelihood is a function of the cut, which does
not increase with the cut when `q ≤ p` (`graphProb_le_of_cut_le`). This is why maximum likelihood is
the minimum bisection (Section III). -/

@[expose] public section

namespace Abbe2016

open Finset

variable {n : ℕ}

open Classical in
/-- The pairs `u < v` inside the communities of `τ`. -/
noncomputable def inPairs (τ : Fin n → Bool) : Finset (Fin n × Fin n) :=
  {x ∈ pairs n | τ x.1 = τ x.2}

open Classical in
/-- The pairs `u < v` across the communities of `τ`. -/
noncomputable def outPairs (τ : Fin n → Bool) : Finset (Fin n × Fin n) :=
  {x ∈ pairs n | τ x.1 ≠ τ x.2}

open Classical in
/-- The edges among a set of pairs. -/
noncomputable def edgesIn (G : SimpleGraph (Fin n)) (P : Finset (Fin n × Fin n)) : ℕ :=
  #{x ∈ P | G.Adj x.1 x.2}

theorem edgesIn_le (G : SimpleGraph (Fin n)) (P : Finset (Fin n × Fin n)) : edgesIn G P ≤ #P := by
  classical
  exact card_filter_le _ _

open Classical in
/-- The likelihood of `τ`: `p^{e_in} (1 - p)^{W - e_in} q^{e_out} (1 - q)^{X - e_out}`. -/
theorem graphProb_eq_pow (p q : ℝ) (τ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    graphProb p q τ G =
      p ^ edgesIn G (inPairs τ) * (1 - p) ^ (#(inPairs τ) - edgesIn G (inPairs τ)) *
        (q ^ edgesIn G (outPairs τ) * (1 - q) ^ (#(outPairs τ) - edgesIn G (outPairs τ))) := by
  classical
  rw [graphProb_eq_prod_pairs, ← prod_filter_mul_prod_filter_not (pairs n)
    (fun x => τ x.1 = τ x.2)]
  congr 1
  · rw [prod_ite]
    have h1 : ∀ x ∈ filter (fun x => x ∈ edgePairs G) (filter (fun x => τ x.1 = τ x.2) (pairs n)),
        pairWeight p q τ x = p := fun x hx => by
      simp only [mem_filter] at hx; simp [pairWeight, hx.1.2]
    have h2 : ∀ x ∈ filter (fun x => ¬ x ∈ edgePairs G) (filter (fun x => τ x.1 = τ x.2) (pairs n)),
        1 - pairWeight p q τ x = 1 - p := fun x hx => by
      simp only [mem_filter] at hx; simp [pairWeight, hx.1.2]
    rw [prod_congr rfl h1, prod_congr rfl h2, prod_const, prod_const]
    congr 2
    · unfold edgesIn inPairs; congr 1; ext x; simp [mem_edgePairs, and_comm, and_assoc]
    · have hsplit := card_filter_add_card_filter_not (s := inPairs τ) (fun x => x ∈ edgePairs G)
      have he : #(filter (fun x => x ∈ edgePairs G) (inPairs τ)) = edgesIn G (inPairs τ) := by
        unfold edgesIn; congr 1; ext x
        simp only [mem_filter, inPairs, mem_edgePairs, mem_pairs]; tauto
      have hc : #(filter (fun x => ¬ x ∈ edgePairs G) (filter (fun x => τ x.1 = τ x.2) (pairs n)))
          = #(filter (fun x => ¬ x ∈ edgePairs G) (inPairs τ)) := by
        unfold inPairs; congr 1
      omega
  · rw [prod_ite]
    have h1 : ∀ x ∈ filter (fun x => x ∈ edgePairs G) (filter (fun x => ¬ τ x.1 = τ x.2) (pairs n)),
        pairWeight p q τ x = q := fun x hx => by
      simp only [mem_filter] at hx; simp [pairWeight, hx.1.2]
    have h2 : ∀ x ∈ filter (fun x => ¬ x ∈ edgePairs G)
        (filter (fun x => ¬ τ x.1 = τ x.2) (pairs n)), 1 - pairWeight p q τ x = 1 - q :=
      fun x hx => by simp only [mem_filter] at hx; simp [pairWeight, hx.1.2]
    rw [prod_congr rfl h1, prod_congr rfl h2, prod_const, prod_const]
    congr 2
    · unfold edgesIn outPairs; congr 1; ext x; simp [mem_edgePairs, and_comm, and_assoc]
    · have hsplit := card_filter_add_card_filter_not (s := outPairs τ) (fun x => x ∈ edgePairs G)
      have he : #(filter (fun x => x ∈ edgePairs G) (outPairs τ)) = edgesIn G (outPairs τ) := by
        unfold edgesIn; congr 1; ext x
        simp only [mem_filter, outPairs, mem_edgePairs, mem_pairs]; tauto
      have hc : #(filter (fun x => ¬ x ∈ edgePairs G)
          (filter (fun x => ¬ τ x.1 = τ x.2) (pairs n)))
          = #(filter (fun x => ¬ x ∈ edgePairs G) (outPairs τ)) := by
        unfold outPairs; congr 1
      omega

/-- The pair `(u, v)` ordered so that its first vertex is in the community `true` of `τ`. -/
def orientPair (τ : Fin n → Bool) (x : Fin n × Fin n) : Fin n × Fin n :=
  if τ x.1 then x else (x.2, x.1)

/-- The cut of `τ`, `E(Z_A, Z_B)`, is the number of edges among the pairs across the communities
of `τ`. -/
theorem cutSize_eq_edgesIn (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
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

/-- There are `|A| |B|` pairs across the communities `A`, `B` of `τ`: it is the cut of the complete
graph. -/
theorem card_outPairs (τ : Fin n → Bool) :
    #(outPairs τ) = #{v | τ v = true} * #{v | τ v = false} := by
  classical
  have h := cutSize_eq_edgesIn (⊤ : SimpleGraph (Fin n)) τ
  have h1 : ∀ x ∈ ({v | τ v = true} : Finset (Fin n)) ×ˢ ({v | τ v = false} : Finset (Fin n)),
      (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2 := fun x hx he => by
    simp only [mem_product, mem_filter, mem_univ, true_and, he] at hx
    simp [hx.1] at hx
  have h2 : ∀ x ∈ outPairs τ, (⊤ : SimpleGraph (Fin n)).Adj x.1 x.2 := fun x hx he => by
    simp [outPairs, he] at hx
  rw [cutSize, edgesBetween, edgesIn,
    @filter_true_of_mem _ _ (fun _ => Classical.propDecidable _) _ h1,
    @filter_true_of_mem _ _ (fun _ => Classical.propDecidable _) _ h2, card_product] at h
  exact h.symm

open Classical in
/-- The number of pairs inside the communities of `τ`, plus the number across, is the number of
pairs. -/
theorem card_inPairs_add_card_outPairs (τ : Fin n → Bool) :
    #(inPairs τ) + #(outPairs τ) = #(pairs n) := by
  unfold inPairs outPairs
  exact card_filter_add_card_filter_not _

open Classical in
/-- The edges inside the communities of `τ` and across them are all the edges. -/
theorem edgesIn_inPairs_add_outPairs (G : SimpleGraph (Fin n)) (τ : Fin n → Bool) :
    edgesIn G (inPairs τ) + edgesIn G (outPairs τ) = edgesIn G (pairs n) := by
  unfold edgesIn inPairs outPairs
  rw [filter_filter, filter_filter]
  have := card_filter_add_card_filter_not (s := {x ∈ pairs n | G.Adj x.1 x.2})
    (fun x => τ x.1 = τ x.2)
  rw [filter_filter, filter_filter] at this
  rw [← this]
  congr 2 <;> ext x <;> simp [and_comm]

/-- Two balanced labellings have as many pairs across their communities. -/
theorem card_outPairs_of_balanced {σ τ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n)
    (hτ : τ ∈ balancedLabellings n) : #(outPairs σ) = #(outPairs τ) := by
  classical
  have key : ∀ ρ ∈ balancedLabellings n, #(outPairs ρ) = (n / 2) * (n / 2) := by
    intro ρ hρ
    simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hρ
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v => ρ v = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
    rw [card_outPairs]
    congr 1 <;> omega
  rw [key σ hσ, key τ hτ]

/-- Two balanced labellings have as many pairs inside their communities. -/
theorem card_inPairs_of_balanced {σ τ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n)
    (hτ : τ ∈ balancedLabellings n) : #(inPairs σ) = #(inPairs τ) := by
  have h1 := card_inPairs_add_card_outPairs σ
  have h2 := card_inPairs_add_card_outPairs τ
  have h3 := card_outPairs_of_balanced hσ hτ
  omega

/-- The likelihoods of two balanced labellings whose cuts differ by `d`: up to a common factor, they
are `((1 - p) q)^d` for the larger cut and `(p (1 - q))^d` for the smaller one. -/
private theorem graphProb_of_cut_add (p q : ℝ) {σ τ : Fin n → Bool}
    (hσ : σ ∈ balancedLabellings n) (hτ : τ ∈ balancedLabellings n) (G : SimpleGraph (Fin n))
    {d : ℕ}
    (hd : edgesIn G (outPairs σ) = edgesIn G (outPairs τ) + d) :
    ∃ a b c e : ℕ,
      graphProb p q σ G = p ^ a * (1 - p) ^ b * q ^ c * (1 - q) ^ e * ((1 - p) * q) ^ d ∧
      graphProb p q τ G = p ^ a * (1 - p) ^ b * q ^ c * (1 - q) ^ e * (p * (1 - q)) ^ d := by
  have hE := edgesIn_inPairs_add_outPairs G σ
  have hE' := edgesIn_inPairs_add_outPairs G τ
  have hN := edgesIn_le G (inPairs τ)
  have hX := edgesIn_le G (outPairs σ)
  have h1 := card_inPairs_of_balanced hσ hτ
  have h2 := card_outPairs_of_balanced hσ hτ
  refine ⟨edgesIn G (inPairs σ), #(inPairs τ) - edgesIn G (inPairs τ), edgesIn G (outPairs τ),
    #(outPairs σ) - edgesIn G (outPairs σ), ?_, ?_⟩
  · rw [graphProb_eq_pow, show #(inPairs σ) - edgesIn G (inPairs σ) =
      #(inPairs τ) - edgesIn G (inPairs τ) + d by omega, hd]
    simp only [mul_pow, pow_add]; ring
  · rw [graphProb_eq_pow, show #(outPairs τ) - edgesIn G (outPairs τ) =
      #(outPairs σ) - edgesIn G (outPairs σ) + d by omega,
      show edgesIn G (inPairs τ) = edgesIn G (inPairs σ) + d by omega]
    simp only [mul_pow, pow_add]; ring

/-- For balanced labellings and `0 ≤ q ≤ p ≤ 1`, a labelling whose cut is at most another's has a
likelihood at least as large. -/
theorem graphProb_le_of_cut_le {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    {σ τ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n) (hτ : τ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) (h : edgesIn G (outPairs τ) ≤ edgesIn G (outPairs σ)) :
    graphProb p q σ G ≤ graphProb p q τ G := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, b, c, e, h1, h2⟩ := graphProb_of_cut_add p q hσ hτ G hd
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hp0 : 0 ≤ p := hq.trans hqp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) d)
    (by positivity)

/-- The strict form of `graphProb_le_of_cut_le`: for balanced labellings and `0 < q < p < 1`, a
labelling that cuts strictly more edges than another has a strictly smaller likelihood. -/
theorem graphProb_lt_of_cut_lt {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    {σ τ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n) (hτ : τ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) (h : edgesIn G (outPairs τ) < edgesIn G (outPairs σ)) :
    graphProb p q σ G < graphProb p q τ G := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.le
  obtain ⟨a, b, c, e, h1, h2⟩ := graphProb_of_cut_add p q hσ hτ G hd
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hp0 : 0 < p := hq.trans hqp
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega))
    (by positivity)

/-- The complement of a balanced labelling is balanced. -/
theorem compl_mem_balanced {τ : Fin n → Bool} (hτ : τ ∈ balancedLabellings n) :
    (fun v => !τ v) ∈ balancedLabellings n := by
  classical
  simp only [balancedLabellings, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hτ ⊢
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => τ v = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
  omega

/-- Relabelling preserves balance. -/
theorem comp_symm_mem_balanced {n : ℕ} (ς : Equiv.Perm (Fin n)) {τ : Fin n → Bool} :
    τ ∘ ς.symm ∈ balancedLabellings n ↔ τ ∈ balancedLabellings n := by
  classical
  simp only [balancedLabellings, mem_filter, mem_univ, true_and, Function.comp_apply]
  have : #{v | τ (ς.symm v) = true} = #{v | τ v = true} := by
    refine Finset.card_bij' (fun v _ => ς.symm v) (fun v _ => ς v) ?_ ?_ ?_ ?_ <;> simp
  rw [this]

/-- Maximum likelihood fails on a relabelled graph exactly when it fails on the graph. -/
theorem mlFails_perm {n : ℕ} (p q : ℝ) (ς : Equiv.Perm (Fin n)) (σ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    MLFails p q (σ ∘ ς.symm) (G.map ς.toEmbedding) ↔ MLFails p q σ G := by
  constructor
  · rintro ⟨τ, hτ, hne, hle⟩
    refine ⟨τ ∘ ς, ?_, ?_, ?_⟩
    · rw [← comp_symm_mem_balanced ς]
      simpa [Function.comp_assoc] using hτ
    · rintro (h | h)
      · apply hne; left; rw [← h]; funext v; simp
      · apply hne; right; funext v; have := congrFun h (ς.symm v); simpa using this
    · have h1 := graphProb_perm p q σ ς G
      have h2 := graphProb_perm p q (τ ∘ ς) ς G
      have e : (τ ∘ ς) ∘ ς.symm = τ := by funext v; simp
      rw [e] at h2
      rw [← h1, ← h2]; exact hle
  · rintro ⟨τ, hτ, hne, hle⟩
    refine ⟨τ ∘ ς.symm, (comp_symm_mem_balanced ς).2 hτ, ?_, ?_⟩
    · rintro (h | h)
      · apply hne; left; funext v; have := congrFun h (ς v); simpa using this
      · apply hne; right; funext v; have := congrFun h (ς v); simpa using this
    · rw [graphProb_perm, graphProb_perm]; exact hle

end Abbe2016
