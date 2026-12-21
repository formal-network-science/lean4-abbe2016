module

public import Abbe2016.SDP.Lemma6
public import Abbe2016.LowerBound.Events
public import Abbe2016.Model.Measure
public import Abbe2016.External.Tropp2012.MatrixBernstein

/-! # The decomposition of the certificate matrix

The proof of Theorem 3 writes the certificate matrix `2 L_SBM + 11ᵀ` as a sum over the pairs of
deterministic matrices `Δ⁺_{ij} = (e_i - e_j)(e_i - e_j)ᵀ` and `Δ⁻_{ij} = -(e_i + e_j)(e_i + e_j)ᵀ`
with random signs `α⁺_{ij}`, `α⁻_{ij}` (`1` for an edge, `-1` otherwise) (`certMatrix_eq_sum`), and
splits it into its expectation `C` and the centred part `Γ`: `2 L_SBM + 11ᵀ = C - Γ`. The
eigenvectors of `C` are `1`, `g` and their orthogonal complement (`cMatrix_eigen`). Condition (18)
of Lemma 6 is condition (21) on `C - Γ` (`condition21_iff`), and `Γ^1` and `Γ^{⊥1}` are the
projections of `Γ` on `1` and on its orthogonal complement (`gammaOne`, `gammaPerpOne`). -/

@[expose] public section

namespace Abbe2016

open Finset Matrix Filter Topology Real

variable {n : ℕ}

open Classical in
/-- The sign `α⁺_{ij}` or `α⁻_{ij}` of the pair `{i, j}`: `1` for an edge, `-1` otherwise. -/
noncomputable def pairSign (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else -1

/-- `Δ⁺_{ij} = (e_i - e_j)(e_i - e_j)ᵀ`. -/
noncomputable def deltaPlus (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)

/-- `Δ⁻_{ij} = -(e_i + e_j)(e_i + e_j)ᵀ`. -/
noncomputable def deltaMinus (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  -vecMulVec (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)

/-- The entries of `∑_{i<j} c_{ij}`, where `c_{ij}` is `a_{ij} Δ⁺_{ij}` inside a community and
`b_{ij} Δ⁻_{ij}` across, for symmetric `a` and `b`: `-a_{kl}` or `-b_{kl}` off the diagonal, and
`Σ_{j ≠ k} ±(a_{kj}` or `b_{kj})` on it. -/
private lemma sdp_sum_delta_apply (σ : Fin n → Bool) (a b : Fin n → Fin n → ℝ)
    (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i) (k l : Fin n) :
    (∑ i, ∑ j ∈ Ioi i, if σ i = σ j then a i j • deltaPlus i j else b i j • deltaMinus i j) k l =
      if k = l then ∑ j, (if j = k then 0 else if σ k = σ j then a k j else -b k j)
      else if σ k = σ l then -a k l else -b k l := by
  classical
  set u : Fin n → Fin n → ℝ := fun i j => if σ i = σ j then a i j else -b i j with hu
  set w : Fin n → Fin n → ℝ := fun i j => if σ i = σ j then a i j else b i j with hw
  have husymm : ∀ i j, u i j = u j i := fun i j => by
    simp only [hu, eq_comm (a := σ i), ha i j, hb i j]
  have hwsymm : ∀ i j, w i j = w j i := fun i j => by
    simp only [hw, eq_comm (a := σ i), ha i j, hb i j]
  set δ : Fin n → Fin n → ℝ := fun k i => if k = i then 1 else 0 with hδ
  -- the entry `(k, l)` of the term of the pair `{i, j}`
  set F : Fin n → Fin n → ℝ := fun i j =>
    u i j * (δ k i * δ l i + δ k j * δ l j) - w i j * (δ k i * δ l j + δ k j * δ l i) with hFdef
  have hF : ∀ i j,
      (if σ i = σ j then a i j • deltaPlus i j else b i j • deltaMinus i j) k l = F i j := by
    intro i j
    by_cases hs : σ i = σ j
    · simp only [hs, ite_true, hFdef, hu, hw, hδ, Matrix.smul_apply, smul_eq_mul, deltaPlus,
        vecMulVec_apply, Pi.sub_apply, Pi.single_apply, eq_comm (a := k), eq_comm (a := l)]
      ring
    · simp only [hs, ite_false, hFdef, hu, hw, hδ, Matrix.smul_apply, smul_eq_mul, deltaMinus,
        Matrix.neg_apply, vecMulVec_apply, Pi.add_apply, Pi.single_apply, eq_comm (a := k),
        eq_comm (a := l)]
      ring
  have hFsymm : ∀ i j, F i j = F j i := fun i j => by
    simp only [hFdef, husymm i j, hwsymm i j]; ring
  have hFdiag : ∀ i, F i i = 0 := fun i => by
    simp only [hFdef, hu, hw, ite_true]; ring
  -- the sum over all ordered pairs
  have hfull : ∑ i, ∑ j, F i j =
      2 * ((if k = l then ∑ j, u k j else 0) - w k l) := by
    have h1 : ∑ i, ∑ j, u i j * (δ k i * δ l i) = if k = l then ∑ j, u k j else 0 := by
      simp only [hδ, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq,
        mem_univ, ite_true]
      split_ifs <;> simp_all
    have h2 : ∑ i, ∑ j, u i j * (δ k j * δ l j) = if k = l then ∑ j, u k j else 0 := by
      rw [Finset.sum_comm]
      simp only [hδ, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq,
        mem_univ, ite_true]
      split_ifs <;> simp_all
    have h3 : ∑ i, ∑ j, w i j * (δ k i * δ l j) = w k l := by
      simp only [hδ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have h4 : ∑ i, ∑ j, w i j * (δ k j * δ l i) = w k l := by
      simp only [hδ, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq,
        mem_univ, ite_true]
      exact hwsymm l k
    simp only [hFdef, mul_add, sum_sub_distrib, sum_add_distrib, h1, h2, h3, h4]
    ring
  have hsym := sdp_sum_sum_eq F hFsymm
  simp only [hFdiag, sum_const_zero, zero_add, nsmul_eq_mul, Nat.cast_ofNat, hfull] at hsym
  simp only [Matrix.sum_apply, hF]
  have hsum : ∑ i, ∑ j ∈ Ioi i, F i j = (if k = l then ∑ j, u k j else 0) - w k l := by
    linarith
  rw [hsum]
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true, hw, hu]
    rw [← Finset.sum_erase_add _ _ (mem_univ k), ← Finset.sum_erase_add _ _ (mem_univ k)]
    simp only [ite_true, add_zero]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  · simp only [hkl, ite_false, zero_sub, hw]
    split_ifs <;> rfl

/-- The decomposition of the proof of Theorem 3:
`2 L_SBM + 11ᵀ = ∑_{i<j, j ∈ S(i)} α⁺_{ij} Δ⁺_{ij} + ∑_{i<j, j ∉ S(i)} α⁻_{ij} Δ⁻_{ij}`
(printed with `+ I_n`, as in Lemma 6).

Entrywise: off the diagonal both sides are `-α_{kl}`, and on the diagonal the sum is
`Σ_{j ≠ k} B_{kj} g_k g_j = (B g gᵀ)_{kk}`, which is `2((D⁺)_{kk} - (D⁻)_{kk}) + 1` by (20). -/
theorem certMatrix_eq_sum (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n)
    (G : SimpleGraph (Fin n)) :
    certMatrix σ G =
      ∑ i, ∑ j ∈ Ioi i, if σ i = σ j then pairSign G i j • deltaPlus i j
        else pairSign G i j • deltaMinus i j := by
  classical
  have hsymm : ∀ i j, pairSign G i j = pairSign G j i := fun i j => by
    simp only [pairSign, G.adj_comm i j]
  ext k l
  rw [sdp_sum_delta_apply σ _ _ hsymm hsymm k l, certMatrix_eq, sdp_dualCertificate_eq,
    Matrix.sub_apply, diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true, sdpMatrix, sub_zero]
    rw [← eq20 σ hσ G k, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp [sdpMatrix]
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hkj, ite_false, vecMulVec_apply, signVector, pairSign, sdpMatrix]
      by_cases ha : G.Adj k j <;> cases hk : σ k <;> cases hj : σ j <;> simp [ha]
  · simp only [hkl, ite_false, zero_sub, sdpMatrix, pairSign]
    split_ifs <;> rfl

/-- The expectation
`C = ∑_{i<j, j ∈ S(i)} (2p - 1) Δ⁺_{ij} + ∑_{i<j, j ∉ S(i)} (2q - 1) Δ⁻_{ij}`. -/
noncomputable def cMatrix (σ : Fin n → Bool) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, ∑ j ∈ Ioi i, if σ i = σ j then (2 * p - 1) • deltaPlus i j else (2 * q - 1) • deltaMinus i j

/-- The centred part `Γ = C - (2 L_SBM + 11ᵀ)`. -/
noncomputable def gammaMatrix (σ : Fin n → Bool) (p q : ℝ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  cMatrix σ p q - certMatrix σ G

/-- `E[α⁺_{ij}] = 2p - 1` and `E[α⁻_{ij}] = 2q - 1` (proof of Theorem 3). -/
theorem expectation_pairSign {p q : ℝ} (σ : Fin n → Bool) (i j : Fin n) (hij : i < j) :
    ∑ G : SimpleGraph (Fin n), graphProb p q σ G * pairSign G i j =
      if σ i = σ j then 2 * p - 1 else 2 * q - 1 := by
  classical
  -- `P(i ~ j)` is `p` or `q`: the edges of the single pair `(i, j)` are `Bin(1, p)` or `Bin(1, q)`
  have hcount : ∀ G : SimpleGraph (Fin n),
      #{x ∈ ({(i, j)} : Finset (Fin n × Fin n)) | G.Adj x.1 x.2} = 1 ↔ G.Adj i j := by
    intro G
    rw [filter_singleton]
    split_ifs with h <;> simp [h]
  have hP : condProb p q σ (fun G => G.Adj i j) = if σ i = σ j then p else q := by
    by_cases hs : σ i = σ j
    · have h := condProb_counts (p := p) (q := q) σ {(i, j)} ∅ (disjoint_empty_right _)
        (fun x hx => by rw [mem_singleton] at hx; subst hx; exact ⟨hij, hs⟩)
        (fun x hx => absurd hx (notMem_empty x)) (fun k _ => k = 1)
      have hev : condProb p q σ (fun G => G.Adj i j) = condProb p q σ (fun G =>
          (fun k (_ : ℕ) => k = 1) #{x ∈ ({(i, j)} : Finset (Fin n × Fin n)) | G.Adj x.1 x.2}
            #{x ∈ (∅ : Finset (Fin n × Fin n)) | G.Adj x.1 x.2}) := by
        congr 1; funext G; simp only [hcount]
      rw [hev, h, ite_eq_left hs]
      simp [binPMF]
    · have h := condProb_counts (p := p) (q := q) σ ∅ {(i, j)} (disjoint_empty_left _)
        (fun x hx => absurd hx (notMem_empty x))
        (fun x hx => by rw [mem_singleton] at hx; subst hx; exact ⟨hij, hs⟩) (fun _ l => l = 1)
      have hev : condProb p q σ (fun G => G.Adj i j) = condProb p q σ (fun G =>
          (fun (_ : ℕ) l => l = 1) #{x ∈ (∅ : Finset (Fin n × Fin n)) | G.Adj x.1 x.2}
            #{x ∈ ({(i, j)} : Finset (Fin n × Fin n)) | G.Adj x.1 x.2}) := by
        congr 1; funext G; simp only [hcount]
      rw [hev, h, ite_eq_right hs]
      simp [binPMF]
  -- `E[α] = P(i ~ j) - P(i ≁ j) = 2 P(i ~ j) - 1`
  have hsplit : ∑ G : SimpleGraph (Fin n), graphProb p q σ G * pairSign G i j =
      2 * condProb p q σ (fun G => G.Adj i j) - ∑ G, graphProb p q σ G := by
    unfold condProb
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold pairSign
    split_ifs <;> ring
  rw [hsplit, sum_graphProb, hP]
  split_ifs <;> ring

/-- `E[Γ] = 0` (proof of Theorem 3): `C` is the expectation of `2 L_SBM + 11ᵀ`. -/
theorem expectation_gammaMatrix {p q : ℝ}
    (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) :
    ∑ G : SimpleGraph (Fin n), graphProb p q σ G • gammaMatrix σ p q G = 0 := by
  classical
  -- the expectation of each term of the decomposition
  have hterm : ∀ i j, i < j → ∑ G : SimpleGraph (Fin n), graphProb p q σ G •
      (if σ i = σ j then pairSign G i j • deltaPlus i j else pairSign G i j • deltaMinus i j) =
      if σ i = σ j then (2 * p - 1) • deltaPlus i j else (2 * q - 1) • deltaMinus i j := by
    intro i j hij
    have hE := expectation_pairSign (p := p) (q := q) σ i j hij
    by_cases hs : σ i = σ j
    · simp only [hs, ite_true] at hE ⊢
      rw [← hE, sum_smul]
      simp only [smul_smul]
    · simp only [hs, ite_false] at hE ⊢
      rw [← hE, sum_smul]
      simp only [smul_smul]
  have hC : ∑ G : SimpleGraph (Fin n), graphProb p q σ G • certMatrix σ G = cMatrix σ p q := by
    simp only [certMatrix_eq_sum σ hσ, smul_sum]
    rw [sum_comm]
    unfold cMatrix
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j hj => hterm i j (mem_Ioi.1 hj)
  simp only [gammaMatrix, smul_sub, sum_sub_distrib, ← sum_smul, sum_graphProb σ, one_smul,
    hC, sub_self]

/-- The entries of `C` (proof of Lemma 11): `d = n(p - q) - 2p + 1` on the diagonal,
`a = -2p + 1` inside a community and `b = -2q + 1` across, for a balanced labelling. -/
theorem cMatrix_apply (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ) (i j : Fin n) :
    cMatrix σ p q i j =
      if i = j then n * (p - q) - 2 * p + 1 else if σ i = σ j then -2 * p + 1 else -2 * q + 1 := by
  classical
  have h := sdp_sum_delta_apply σ (fun _ _ => 2 * p - 1) (fun _ _ => 2 * q - 1)
    (fun _ _ => rfl) (fun _ _ => rfl) i j
  rw [cMatrix, h]
  by_cases hij : i = j
  · subst hij
    obtain ⟨hs, hd⟩ := sdp_card_same σ hσ i
    have hs' : (2 : ℝ) * #{j | σ i = σ j} = n := by exact_mod_cast hs
    have hd' : (2 : ℝ) * #{j | σ i ≠ σ j} = n := by exact_mod_cast hd
    have hl : ∀ l, (if l = i then 0 else if σ i = σ l then 2 * p - 1 else -(2 * q - 1)) =
        (2 * p - 1) * (if σ i = σ l then 1 else 0) - (2 * q - 1) * (if σ i ≠ σ l then 1 else 0) -
          (2 * p - 1) * (if l = i then 1 else 0) := by
      intro l
      by_cases hli : l = i
      · subst hli; simp
      · by_cases hsl : σ i = σ l <;> simp [hli, hsl]
    simp only [ite_true]
    rw [sum_congr rfl fun l _ => hl l]
    simp only [sum_sub_distrib, ← mul_sum, sum_boole, filter_eq', mem_univ, ite_true,
      card_singleton, Nat.cast_one, mul_one]
    linear_combination (p - 1 / 2) * hs' - (q - 1 / 2) * hd'
  · simp only [hij, ite_false]
    split_ifs <;> ring

/-- The eigenvalues of `C` (proof of Lemma 11), for a balanced labelling: `λ₁ = n - 2β log n` on
`1`, `λ₂ = 0` on `g`, and `λ₃ = (α - β) log n` on the orthogonal complement of `1` and `g`; here
`n - 2β log n = n(1 - 2q)` and `(α - β) log n = n(p - q)`. -/
theorem cMatrix_eigen (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ) :
    cMatrix σ p q *ᵥ (fun _ => 1) = (n * (1 - 2 * q)) • (fun _ => 1) ∧
      cMatrix σ p q *ᵥ signVector σ = 0 ∧
      ∀ v : Fin n → ℝ, (fun _ => (1 : ℝ)) ⬝ᵥ v = 0 → signVector σ ⬝ᵥ v = 0 →
        cMatrix σ p q *ᵥ v = (n * (p - q)) • v := by
  classical
  -- `C = n(p - q) I + a 11ᵀ` on each community and `b 11ᵀ` across
  have hC : ∀ (v : Fin n → ℝ) (k : Fin n), (cMatrix σ p q *ᵥ v) k =
      n * (p - q) * v k + (-2 * p + 1) * ∑ l, (if σ k = σ l then v l else 0) +
        (-2 * q + 1) * ∑ l, (if σ k = σ l then 0 else v l) := by
    intro v k
    have hl : ∀ l, cMatrix σ p q k l * v l = n * (p - q) * (if k = l then v l else 0) +
        (-2 * p + 1) * (if σ k = σ l then v l else 0) +
          (-2 * q + 1) * (if σ k = σ l then 0 else v l) := by
      intro l
      rw [cMatrix_apply σ hσ]
      by_cases hkl : k = l
      · subst hkl; simp; ring
      · by_cases hs : σ k = σ l <;> simp [hkl, hs]
    simp only [Matrix.mulVec, dotProduct, hl, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ,
      ite_true]
  have hsg : ∀ k l, signVector σ k * signVector σ l = if σ k = σ l then 1 else -1 := by
    intro k l
    unfold signVector
    cases σ k <;> cases σ l <;> simp
  refine ⟨?_, ?_, ?_⟩
  · ext k
    obtain ⟨hs, hd⟩ := sdp_card_same σ hσ k
    have hs' : (2 : ℝ) * #{j | σ k = σ j} = n := by exact_mod_cast hs
    have hd' : (2 : ℝ) * #{j | σ k ≠ σ j} = n := by exact_mod_cast hd
    rw [hC]
    have h1 : ∑ l, (if σ k = σ l then (1 : ℝ) else 0) = #{j | σ k = σ j} := by
      rw [sum_boole]
    have h2 : ∑ l, (if σ k = σ l then (0 : ℝ) else 1) = #{j | σ k ≠ σ j} := by
      rw [← sum_boole]
      exact sum_congr rfl fun l _ => by by_cases h : σ k = σ l <;> simp [h]
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    linear_combination (-2 * p + 1) / 2 * hs' + (-2 * q + 1) / 2 * hd'
  · ext k
    obtain ⟨hs, hd⟩ := sdp_card_same σ hσ k
    have hs' : (2 : ℝ) * #{j | σ k = σ j} = n := by exact_mod_cast hs
    have hd' : (2 : ℝ) * #{j | σ k ≠ σ j} = n := by exact_mod_cast hd
    rw [hC]
    have h1 : ∑ l, (if σ k = σ l then signVector σ l else 0) =
        signVector σ k * #{j | σ k = σ j} := by
      rw [← sum_boole, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : σ k = σ l
      · simp [h, signVector]
      · simp [h]
    have h2 : ∑ l, (if σ k = σ l then 0 else signVector σ l) =
        -signVector σ k * #{j | σ k ≠ σ j} := by
      rw [← sum_boole, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases h : σ k = σ l
      · simp [h]
      · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true, mul_one]
        unfold signVector
        cases hk : σ k <;> cases hl : σ l <;> simp_all
    rw [h1, h2, Pi.zero_apply]
    linear_combination signVector σ k * ((-2 * p + 1) / 2 * hs' - (-2 * q + 1) / 2 * hd')
  · intro v h1 hg
    ext k
    rw [hC]
    -- the sums of `v` over the two communities vanish
    have hsame : ∀ l, (if σ k = σ l then v l else 0) =
        (v l + signVector σ k * (signVector σ l * v l)) / 2 := by
      intro l
      rw [← mul_assoc, hsg]
      by_cases h : σ k = σ l <;> simp [h]
    have hdiff : ∀ l, (if σ k = σ l then 0 else v l) =
        (v l - signVector σ k * (signVector σ l * v l)) / 2 := by
      intro l
      rw [← mul_assoc, hsg]
      by_cases h : σ k = σ l <;> simp [h]
    have hv : ∑ l, v l = 0 := by simpa [dotProduct] using h1
    have hgv : ∑ l, signVector σ l * v l = 0 := by simpa [dotProduct] using hg
    simp only [hsame, hdiff, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, hv, hgv,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- "`g` is also an eigenvector for `Γ` corresponding to eigenvalue `0`" (proof of Lemma 11). -/
theorem gammaMatrix_signVector (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (p q : ℝ)
    (G : SimpleGraph (Fin n)) : gammaMatrix σ p q G *ᵥ signVector σ = 0 := by
  rw [gammaMatrix, sub_mulVec, (cMatrix_eigen σ hσ p q).2.1,
    sdp_certMatrix_mulVec_signVector σ hσ G, sub_zero]

/-- The projection `Q = 11ᵀ/n` onto the line of `1`. -/
noncomputable def projOne (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • onesMatrix n

/-- The projection `P = I_n - 11ᵀ/n` onto the orthogonal complement of `1`. -/
noncomputable def projPerpOne (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - projOne n

/-- Condition (21): `C - Γ ⪰ 0`, and `C - Γ` is positive definite on the orthogonal complement
of `g` (`λ_min(C^{⊥g} - Γ^{⊥g}) > 0`). -/
def Condition21 (σ : Fin n → Bool) (p q : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  (cMatrix σ p q - gammaMatrix σ p q G).PosSemidef ∧
    ∀ x : Fin n → ℝ, x ≠ 0 → signVector σ ⬝ᵥ x = 0 →
      0 < x ⬝ᵥ ((cMatrix σ p q - gammaMatrix σ p q G) *ᵥ x)

/-- "Condition (18) is then equivalent to (21)" (proof of Theorem 3), for a balanced labelling
with `n ≥ 2`. -/
theorem condition21_iff (σ : Fin n → Bool) (hσ : σ ∈ balancedLabellings n) (hn : 2 ≤ n)
    (p q : ℝ) (G : SimpleGraph (Fin n)) :
    Condition21 σ p q G ↔ ∃ hpsd : (certMatrix σ G).PosSemidef,
      0 < lambda2 (certMatrix σ G) hpsd.isHermitian hn := by
  classical
  have hCG : cMatrix σ p q - gammaMatrix σ p q G = certMatrix σ G := by
    rw [gammaMatrix, sub_sub_cancel]
  unfold Condition21
  rw [hCG]
  have hMg := sdp_certMatrix_mulVec_signVector σ hσ G
  have hgg : signVector σ ⬝ᵥ signVector σ = n := by
    simp [dotProduct, sdp_signVector_mul_self]
  have hg0 : signVector σ ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hgg
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact this hgg.symm
  constructor
  · rintro ⟨hpsd, hpos⟩
    refine ⟨hpsd, ?_⟩
    by_contra hle
    push Not at hle
    -- the kernel has dimension at least two, so it meets the orthogonal complement of `g`
    have h2 := sdp_two_le_finrank_ker _ hpsd hn hle
    let φ : LinearMap.ker (certMatrix σ G).mulVecLin →ₗ[ℝ] ℝ :=
      { toFun := fun x => signVector σ ⬝ᵥ (x : Fin n → ℝ)
        map_add' := fun x y => by simp [dotProduct_add]
        map_smul' := fun c x => by simp [dotProduct_smul] }
    have hker : LinearMap.ker φ ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; omega)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hxv : certMatrix σ G *ᵥ (x : Fin n → ℝ) = 0 := by
      have := LinearMap.mem_ker.1 x.2
      rwa [Matrix.mulVecLin_apply] at this
    have := hpos x (fun h => hx0 (Subtype.ext h)) (LinearMap.mem_ker.1 hx)
    rw [hxv, dotProduct_zero] at this
    exact lt_irrefl _ this
  · rintro ⟨hpsd, hlam⟩
    refine ⟨hpsd, fun x hx0 hgx => ?_⟩
    have hnn : 0 ≤ x ⬝ᵥ (certMatrix σ G *ᵥ x) := by
      simpa using hpsd.dotProduct_mulVec_nonneg x
    refine lt_of_le_of_ne hnn fun h0 => hx0 ?_
    -- `xᵀ (C - Γ) x = 0` puts `x` in the kernel, spanned by `g`; `gᵀ x = 0` gives `x = 0`
    have hMx : certMatrix σ G *ᵥ x = 0 :=
      hpsd.dotProduct_mulVec_zero_iff.1 (by simpa using h0.symm)
    obtain ⟨c, hc⟩ := sdp_exists_smul_of_mulVec_eq_zero _ hpsd.isHermitian hn hlam hg0 hMg hMx
    rw [← hc, dotProduct_smul, hgg, smul_eq_mul] at hgx
    have hc0 : c = 0 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact (mul_eq_zero.1 hgx).resolve_right this
    rw [← hc, hc0, zero_smul]

/-- "While this implies that the SDP achieves exact recovery it is not necessary"
(`rt:sdp-not-necessary`, caption of Fig. 4, on condition (21)): on four vertices with the
communities `{0, 1}` and `{2, 3}` and the single edge `{0, 1}`, `g gᵀ` is the unique solution of the
SDP and condition (21) fails, since `C - Γ` also vanishes on `(0, 0, 1, -1)`. -/
theorem condition21_not_necessary :
    ∃ (σ : Fin 4 → Bool) (G : SimpleGraph (Fin 4)), σ ∈ balancedLabellings 4 ∧
      SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)) ∧
      ∀ p q : ℝ, ¬ Condition21 σ p q G := by
  classical
  set σ : Fin 4 → Bool := ![true, true, false, false] with hσ
  set G : SimpleGraph (Fin 4) := SimpleGraph.edge 0 1 with hG
  have hadj : ∀ i j : Fin 4, G.Adj i j ↔ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) := by
    intro i j
    rw [hG, SimpleGraph.edge_adj]
    revert i j
    decide
  have hB : sdpMatrix G = !![0, 1, -1, -1; 1, 0, -1, -1; -1, -1, 0, -1; -1, -1, -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sdpMatrix, hadj]
  refine ⟨σ, G, by decide, ⟨?_, fun X hX hne => ?_⟩, fun p q h => ?_⟩
  · exact (sdp_relaxation (sdpMatrix G) (signVector σ) fun i => by
      simp only [signVector]; split <;> simp).1
  · by_contra hle
    push Not at hle
    obtain ⟨hpsd, hdiag⟩ := hX
    have hsym : ∀ i j, X i j = X j i := fun i j => by
      simpa using (hpsd.isHermitian.apply i j).symm
    -- `Tr(B X) = 4 X₀₁ + 4 - 1ᵀ X 1`, where `X₀₁ ≤ 1` and `1ᵀ X 1 ≥ 0`
    have h1 := hpsd.dotProduct_mulVec_nonneg ![1, -1, 0, 0]
    have h2 := hpsd.dotProduct_mulVec_nonneg ![1, 1, 1, 1]
    have e1 : star ![(1 : ℝ), -1, 0, 0] ⬝ᵥ (X *ᵥ ![1, -1, 0, 0]) = 2 - 2 * X 0 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hdiag, hsym 1 0]
      ring
    have e2 : star ![(1 : ℝ), 1, 1, 1] ⬝ᵥ (X *ᵥ ![1, 1, 1, 1]) =
        4 + 2 * (X 0 1 + X 0 2 + X 0 3 + X 1 2 + X 1 3 + X 2 3) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hdiag, hsym 1 0, hsym 2 0, hsym 2 1,
        hsym 3 0, hsym 3 1, hsym 3 2]
      ring
    have htr : ∀ Y : Matrix (Fin 4) (Fin 4) ℝ,
        (sdpMatrix G * Y).trace = ∑ i, ∑ j, sdpMatrix G i j * Y j i := fun Y => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hT : (sdpMatrix G * X).trace =
        2 * (X 0 1 - X 0 2 - X 0 3 - X 1 2 - X 1 3 - X 2 3) := by
      rw [htr, hB]
      simp [Fin.sum_univ_four, hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2]
      ring
    have hT0 : (sdpMatrix G * vecMulVec (signVector σ) (signVector σ)).trace = 8 := by
      rw [htr, hB]
      simp [Fin.sum_univ_four, vecMulVec_apply, signVector, hσ]
      norm_num
    rw [hT, hT0] at hle
    rw [e1] at h1
    rw [e2] at h2
    -- equality puts `(1, -1, 0, 0)` and `1` in the kernel of `X`
    have k1 := hpsd.dotProduct_mulVec_zero_iff.1 (e1.trans (by linarith))
    have k2 := hpsd.dotProduct_mulVec_zero_iff.1 (e2.trans (by linarith))
    have r1 : ∀ i, X i 0 = X i 1 := fun i => by
      have := congrFun k1 i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this
      linarith
    have r2 : ∀ i, X i 0 + X i 1 + X i 2 + X i 3 = 0 := fun i => by
      have := congrFun k2 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
    refine hne (Matrix.ext fun i j => ?_)
    have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3
    have a0 := r1 0; have a1 := r1 1; have a2 := r1 2; have a3 := r1 3
    have b0 := r2 0; have b1 := r2 1; have b2 := r2 2; have b3 := r2 3
    have s1 := hsym 0 1; have s2 := hsym 0 2; have s3 := hsym 0 3
    have s4 := hsym 1 2; have s5 := hsym 1 3; have s6 := hsym 2 3
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, signVector, hσ] <;> linarith
  · have := h.2 ![0, 0, 1, -1] (fun h0 => by simpa using congrFun h0 2)
      (by simp [dotProduct, Fin.sum_univ_four, signVector, hσ])
    have hentry : ∀ i j : Fin 4, 2 ≤ i → 2 ≤ j → certMatrix σ G i j = 1 := by
      intro i j hi hj
      have h0 : ∀ v, ¬ G.Adj i v := fun v => by rw [hadj]; revert i v; decide
      have hL : sbmLaplacian σ G i j = 0 := by
        simp only [sbmLaplacian, degPlus, degMinus, adjMatrix, Matrix.sub_apply,
          Matrix.diagonal_apply, Matrix.of_apply]
        simp [h0]
      rw [certMatrix, Matrix.add_apply, Matrix.smul_apply, hL]
      simp [onesMatrix]
    rw [gammaMatrix, sub_sub_cancel] at this
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hentry 2 2, hentry 2 3, hentry 3 2,
      hentry 3 3] at this

/-- `X₀` is the unique solution of (17) for `B` exactly when `X₀` permuted is the unique solution
for `B` permuted: the feasible set, and the trace of `B X`, are invariant under a simultaneous
permutation of the rows and columns. -/
private lemma sdp_sdpUniqueSolution_submatrix (e : Fin n ≃ Fin n)
    (B X₀ : Matrix (Fin n) (Fin n) ℝ) (h : SDPUniqueSolution B X₀) :
    SDPUniqueSolution (B.submatrix e e) (X₀.submatrix e e) := by
  have hfeas : ∀ X : Matrix (Fin n) (Fin n) ℝ, SDPFeasible (X.submatrix e e) ↔ SDPFeasible X := by
    intro X
    simp only [SDPFeasible, posSemidef_submatrix_equiv, submatrix_apply]
    exact and_congr Iff.rfl ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩
  have htr : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (B.submatrix e e * X.submatrix e e).trace = (B * X).trace := by
    intro X
    rw [submatrix_mul_equiv]
    simp only [Matrix.trace, Matrix.diag, submatrix_apply]
    exact Equiv.sum_comp e (fun i => (B * X) i i)
  refine ⟨(hfeas X₀).2 h.1, fun X hX hne => ?_⟩
  set Y := X.submatrix e.symm e.symm with hY
  have hXe : Y.submatrix e e = X := by simp [hY, submatrix_submatrix]
  have hYf : SDPFeasible Y := (hfeas Y).1 (by rw [hXe]; exact hX)
  have hYne : Y ≠ X₀ := fun heq => hne (by rw [← hXe, heq])
  calc (B.submatrix e e * X).trace = (B.submatrix e e * Y.submatrix e e).trace := by rw [hXe]
    _ = (B * Y).trace := htr Y
    _ < (B * X₀).trace := h.2 Y hYf hYne
    _ = _ := (htr X₀).symm

/-- Invariance under relabelling of the event of Theorem 3: relabelling the vertices by a
permutation `e` permutes the rows and columns of `B` and of `g gᵀ` together, and the SDP (17) is
invariant under such a permutation. This is the hypothesis of `sbmProb_eq_condProb_std`. -/
theorem sdp_sdpUnique_perm (e : Equiv.Perm (Fin n)) (σ : Fin n → Bool)
    (G : SimpleGraph (Fin n)) :
    SDPUniqueSolution (sdpMatrix (G.map e.toEmbedding))
        (vecMulVec (signVector (σ ∘ e.symm)) (signVector (σ ∘ e.symm))) ↔
      SDPUniqueSolution (sdpMatrix G) (vecMulVec (signVector σ) (signVector σ)) := by
  classical
  have hB : sdpMatrix (G.map e.toEmbedding) = (sdpMatrix G).submatrix e.symm e.symm := by
    ext i j
    have hadj : (G.map e.toEmbedding).Adj i j ↔ G.Adj (e.symm i) (e.symm j) := by
      conv_lhs => rw [← e.apply_symm_apply i, ← e.apply_symm_apply j]
      exact SimpleGraph.map_adj_apply
    simp only [sdpMatrix, submatrix_apply, hadj, e.symm.injective.eq_iff]
  have hX : vecMulVec (signVector (σ ∘ e.symm)) (signVector (σ ∘ e.symm)) =
      (vecMulVec (signVector σ) (signVector σ)).submatrix e.symm e.symm := by
    ext i j
    simp [vecMulVec_apply, signVector]
  rw [hB, hX]
  refine ⟨fun h => ?_, sdp_sdpUniqueSolution_submatrix _ _ _⟩
  have := sdp_sdpUniqueSolution_submatrix e _ _ h
  simpa [submatrix_submatrix] using this

/-- `Γ^1 = Q Γ Q`, the projection of `Γ` on the line of `1`, given the standard labelling. -/
noncomputable def gammaOne (α β : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  projOne (2 * m) * gammaMatrix (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m)) G *
    projOne (2 * m)

/-- `Γ^{⊥1} = P Γ P`, the projection of `Γ` on the orthogonal complement of `1`, given the
standard labelling. -/
noncomputable def gammaPerpOne (α β : ℝ) (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  projPerpOne (2 * m) * gammaMatrix (stdLabelling m) (edgeProb α (2 * m)) (edgeProb β (2 * m)) G *
    projPerpOne (2 * m)

end Abbe2016
