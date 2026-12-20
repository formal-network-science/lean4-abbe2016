module

public import Abbe2016.Tail.Lemma7
public import Abbe2016.External.BoucheronLugosiMassart2013.Bernstein

/-! # Eq. (27), Lemma 8 and Eq. (13): upper bounds on `T(m, p, q, 0)`

Lemma 8 bounds `T(m, p, q, 0)` for `m = 2k(n/2 - k)`, `1 ≤ k ≤ n/4`, by
`exp(-(2m/n)(f(α, β) + o(1)) log n)`. The proof of Theorem 2 sums this bound over `k`, so the
`o(1)` is uniform in `k`, as the proof of Lemma 8 gives it. Eq. (13), which the paper attributes
to Lemma 8, is the same bound without the `o(1)`.

Eq. (27) is the order of `T(n/2, p, q, 0)`, which the paper states without proof. The theorems take
`n = 2m`, so that `n/2 = m`.

The steps of the proof of Lemma 8 that a later proof uses are stated too: the dominant-term bound
of Eq. (48), and the Bernstein bound of Eq. (51), which the proof of Lemma 9 uses again.

Eq. (13) and the upper bound of Eq. (27) come from the Chernoff bound
`T(M, p, q, 0) ≤ exp(-M (√p - √q)²)` (`l8_chernoff`). Bernstein's inequality, which the proof of
Lemma 8 applies to sums of centred Bernoulli variables, is
`External.BoucheronLugosiMassart2013.bernstein` transported to the closed form `tailT` through
`tailT_eq_measure` (`l8_bernstein`). -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- `P(Bin(N, p) = k) ≥ 0` for `p ∈ [0, 1]`. -/
theorem l8_binPMF_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binPMF N p k := by
  have : 0 ≤ 1 - p := by linarith
  unfold binPMF
  positivity

/-- `P(Bin(N, p) = k) = 0` for `k > N`. -/
theorem l8_binPMF_of_lt {N : ℕ} {p : ℝ} {k : ℕ} (hk : N < k) : binPMF N p k = 0 := by
  simp [binPMF, Nat.choose_eq_zero_of_lt hk]

/-- `T(N, p, q, ε) ≥ 0`. -/
theorem l8_tailT_nonneg {N : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) : 0 ≤ tailT N p q ε := by
  unfold tailT tailTgen
  refine sum_nonneg fun k _ => sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (l8_binPMF_nonneg hp.1 hp.2 k) (l8_binPMF_nonneg hq.1 hq.2 l)
  · exact le_rfl

/-- Each term `P(W = k) P(Z = l)`, `l - k ≥ ε`, of `T(N, p, q, ε)` is at most `T(N, p, q, ε)`. -/
theorem l8_term_le_tailT {N : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N)
    (h : ε ≤ (l : ℝ) - k) : binPMF N p k * binPMF N q l ≤ tailT N p q ε := by
  have hnn : ∀ k' l' : ℕ,
      0 ≤ (if ε ≤ (l' : ℝ) - k' then binPMF N p k' * binPMF N q l' else 0) := fun k' l' => by
    split_ifs
    · exact mul_nonneg (l8_binPMF_nonneg hp.1 hp.2 k') (l8_binPMF_nonneg hq.1 hq.2 l')
    · exact le_rfl
  unfold tailT tailTgen
  calc binPMF N p k * binPMF N q l
      = (if ε ≤ (l : ℝ) - k then binPMF N p k * binPMF N q l else 0) := (ite_eq_left h).symm
    _ ≤ ∑ l' ∈ range (N + 1), (if ε ≤ (l' : ℝ) - k then binPMF N p k * binPMF N q l' else 0) :=
        single_le_sum (f := fun l' : ℕ => if ε ≤ (l' : ℝ) - k then binPMF N p k * binPMF N q l'
          else 0) (fun l' _ => hnn k l') (mem_range.2 (by omega))
    _ ≤ _ := single_le_sum (f := fun k' : ℕ => ∑ l' ∈ range (N + 1),
          (if ε ≤ (l' : ℝ) - k' then binPMF N p k' * binPMF N q l' else 0))
          (fun k' _ => sum_nonneg fun l' _ => hnn k' l') (mem_range.2 (by omega))

/-- `T(N, p, q, ε)` is antitone in `ε`. -/
theorem l8_tailT_anti {N : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {ε ε' : ℝ} (h : ε ≤ ε') : tailT N p q ε' ≤ tailT N p q ε := by
  unfold tailT tailTgen
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  have h0 := mul_nonneg (l8_binPMF_nonneg (N := N) hp.1 hp.2 k)
    (l8_binPMF_nonneg (N := N) hq.1 hq.2 l)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h.trans h1) h2
  · exact h0
  · exact le_rfl

/-- **Eq. (45)** (`start`): `T(m, p, q, δ) ≥ T*(m, p, q, δ)` for an integer `δ ≥ 0`: `T` is at
least each of its terms `P(W = k, Z = k + δ)`. -/
theorem eq45 {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m δ : ℕ) :
    dominantT m p q δ ≤ tailT m p q δ := by
  unfold dominantT
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hd : (0 : ℤ) ≤ (k : ℤ) + (δ : ℤ) := by positivity
  rw [ite_eq_left hd, show ((k : ℤ) + (δ : ℤ)).toNat = k + δ by omega]
  unfold termV
  by_cases hkm : k + δ ≤ m
  · exact l8_term_le_tailT hp hq (by omega) hkm (by push_cast; linarith)
  · rw [l8_binPMF_of_lt (N := m) (p := q) (k := k + δ) (by omega), mul_zero]
    exact l8_tailT_nonneg hp hq _

/-- For `k ≤ l ≤ N` and `q ≤ p`: `P(W = k) P(Z = l) ≤ P(W = l) P(Z = k)`, where
`W ∼ Bin(N, p)` and `Z ∼ Bin(N, q)`: the ratio of the two sides is
`((1 - p) q / (p (1 - q)))^(l - k) ≤ 1`. -/
theorem l8_swap {N : ℕ} {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) {k l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ N) :
    binPMF N p k * binPMF N q l ≤ binPMF N p l * binPMF N q k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have hmk : N - k = (N - (k + d)) + d := by omega
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hp0 : 0 ≤ p := hq.trans hqp
  set K := (N.choose k : ℝ) * (N.choose (k + d)) * p ^ k * q ^ k * (1 - p) ^ (N - (k + d)) *
    (1 - q) ^ (N - (k + d)) with hK
  have hK0 : 0 ≤ K := by positivity
  have e1 : binPMF N p k * binPMF N q (k + d) = K * ((1 - p) * q) ^ d := by
    simp only [binPMF, hK, hmk, pow_add, mul_pow]; ring
  have e2 : binPMF N p (k + d) * binPMF N q k = K * (p * (1 - q)) ^ d := by
    simp only [binPMF, hK, hmk, pow_add, mul_pow]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) d) hK0

/-- The diagonal term `P(W = k) P(Z = k)`, `k ≤ m`, is at most `T*(m, p, q, 0)`. -/
theorem l8_diag_le_dominantT {m : ℕ} {p q : ℝ} {k : ℕ} (hk : k ≤ m) :
    binPMF m p k * binPMF m q k ≤ dominantT m p q 0 := by
  unfold dominantT
  refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (mem_range.2 (Nat.lt_succ_of_le hk)))
  simp [termV]

/-- `T*(m, p, q, 0) ≥ 0`. -/
theorem l8_dominantT_nonneg {m : ℕ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ dominantT m p q 0 :=
  le_trans (mul_nonneg (l8_binPMF_nonneg hp.1 hp.2 0) (l8_binPMF_nonneg hq.1 hq.2 0))
    (l8_diag_le_dominantT (Nat.zero_le m))

/-- The dominant-term bound of Eq. (48): for `k ≤ l` and `0 ≤ q ≤ p ≤ 1`,
`P(W = k) P(Z = l) ≤ T*(m, p, q, 0)`. By `l8_swap`, the square of the term is at most
`P(W = k) P(Z = k) · P(W = l) P(Z = l)`, a product of two terms of the maximum `T*`. -/
theorem l8_term_le_dominantT {m : ℕ} {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    {k l : ℕ} (hkl : k ≤ l) : binPMF m p k * binPMF m q l ≤ dominantT m p q 0 := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have hq1 : q ≤ 1 := hqp.trans hp
  have hD0 : 0 ≤ dominantT m p q 0 := l8_dominantT_nonneg ⟨hp0, hp⟩ ⟨hq, hq1⟩
  by_cases hl : l ≤ m
  · have hs := l8_swap hq hqp hp hkl hl
    have h1 := l8_diag_le_dominantT (p := p) (q := q) (hkl.trans hl)
    have h2 := l8_diag_le_dominantT (p := p) (q := q) hl
    have hx : 0 ≤ binPMF m p k * binPMF m q l :=
      mul_nonneg (l8_binPMF_nonneg hp0 hp k) (l8_binPMF_nonneg hq hq1 l)
    have hl0 : 0 ≤ binPMF m p l * binPMF m q l :=
      mul_nonneg (l8_binPMF_nonneg hp0 hp l) (l8_binPMF_nonneg hq hq1 l)
    have hsq : (binPMF m p k * binPMF m q l) ^ 2 ≤ dominantT m p q 0 ^ 2 := by
      calc (binPMF m p k * binPMF m q l) ^ 2
          ≤ (binPMF m p k * binPMF m q l) * (binPMF m p l * binPMF m q k) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hs hx
        _ = (binPMF m p k * binPMF m q k) * (binPMF m p l * binPMF m q l) := by ring
        _ ≤ dominantT m p q 0 * dominantT m p q 0 := mul_le_mul h1 h2 hl0 hD0
        _ = _ := (sq _).symm
    exact le_of_pow_le_pow_left₀ two_ne_zero hD0 hsq
  · rw [l8_binPMF_of_lt (by omega : m < l), mul_zero]
    exact hD0

/-- The number of pairs `k ≤ l` in `{0, …, m}²`, doubled, is `(m + 1)(m + 2)`. -/
theorem l8_count (m : ℕ) :
    (∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1), if k ≤ l then 1 else 0 : ℕ) * 2 =
      (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun k => ∑ l ∈ range (m + 1 + 1), if k ≤ l then 1 else 0)]
    have h1 : ∀ k ∈ range (m + 1), (∑ l ∈ range (m + 1 + 1), if k ≤ l then 1 else 0) =
        (∑ l ∈ range (m + 1), if k ≤ l then 1 else 0) + 1 := by
      intro k hk
      rw [Finset.sum_range_succ, ite_eq_left (by simp at hk; omega)]
    have h2 : (∑ l ∈ range (m + 1 + 1), if m + 1 ≤ l then 1 else 0) = 1 := by
      rw [Finset.sum_range_succ, ite_eq_left le_rfl,
        sum_eq_zero (fun l hl => ite_eq_right (by simp at hl; omega))]
    rw [sum_congr rfl h1, sum_add_distrib, h2]
    simp only [sum_const, card_range, smul_eq_mul, mul_one]
    nlinarith [ih]

/-- **Eq. (48)** (`eq:48`): in the first case of the proof of Lemma 8, each term
`P(Z = k₂) P(W = k₁)`, `k₁ ≤ k₂`, of `T(m, p, q, 0)` is at most `T*(m, p, q, 0)`, so
`T(m, p, q, 0) ≤ m² T*(m, p, q, 0)` (for `m ≥ 3`, which the case `m ≥ n log log n` ensures),
when `0 ≤ q ≤ p ≤ 1`.

Each term is at most `T*` by `l8_term_le_dominantT`. There are `(m + 1)(m + 2)/2` terms, at most
`m²` for `m ≥ 4`; for `m = 3` there are ten, and the terms `(k₁, k₂) = (0, 2)` and `(1, 3)` are
at most `T*/3`, since `3 P(W = k) P(Z = k + 2) ≤ P(W = k + 1) P(Z = k + 1)` there. -/
theorem eq48 {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) {m : ℕ} (hm : 3 ≤ m) :
    tailT m p q 0 ≤ (m : ℝ) ^ 2 * dominantT m p q 0 := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have hq1 : q ≤ 1 := hqp.trans hp
  have hD0 : 0 ≤ dominantT m p q 0 := l8_dominantT_nonneg ⟨hp0, hp⟩ ⟨hq, hq1⟩
  have hT : ∀ k l, k ≤ l → binPMF m p k * binPMF m q l ≤ dominantT m p q 0 :=
    fun k l h => l8_term_le_dominantT hq hqp hp h
  rcases (show m = 3 ∨ 4 ≤ m by omega) with rfl | hm4
  · -- `m = 3`: the ten terms; the terms `(0, 2)` and `(1, 3)` are at most `T*/3`
    have h1p : 0 ≤ 1 - p := by linarith
    have h1q : 0 ≤ 1 - q := by linarith
    have k02 : binPMF 3 p 1 * binPMF 3 q 1 - 3 * (binPMF 3 p 0 * binPMF 3 q 2) =
        9 * ((1 - p) ^ 2 * q * (1 - q) * (p - q)) := by
      simp only [binPMF]; norm_num [Nat.choose]; ring
    have k13 : binPMF 3 p 2 * binPMF 3 q 2 - 3 * (binPMF 3 p 1 * binPMF 3 q 3) =
        9 * (p * (1 - p) * q ^ 2 * (p - q)) := by
      simp only [binPMF]; norm_num [Nat.choose]; ring
    have n02 : 0 ≤ (1 - p) ^ 2 * q * (1 - q) * (p - q) :=
      mul_nonneg (by positivity) (by linarith)
    have n13 : 0 ≤ p * (1 - p) * q ^ 2 * (p - q) := mul_nonneg (by positivity) (by linarith)
    simp only [tailT, tailTgen, sum_range_succ, sum_range_zero, zero_add]
    norm_num
    linarith [hT 0 0 le_rfl, hT 0 1 (by norm_num), hT 0 3 (by norm_num), hT 1 1 le_rfl,
      hT 1 2 (by norm_num), hT 2 2 le_rfl, hT 2 3 (by norm_num), hT 3 3 le_rfl,
      hT 1 1 le_rfl, hT 2 2 le_rfl]
  · have hcount := l8_count m
    have hle : (∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1), if k ≤ l then 1 else 0 : ℕ) ≤ m ^ 2 := by
      nlinarith
    calc tailT m p q 0
        ≤ ∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1), (if k ≤ l then dominantT m p q 0 else 0) := by
          unfold tailT tailTgen
          refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
          by_cases hkl : k ≤ l
          · rw [ite_eq_left (by rw [sub_nonneg]; exact_mod_cast hkl), ite_eq_left hkl]
            exact hT k l hkl
          · rw [ite_eq_right (by rw [sub_nonneg]; exact_mod_cast hkl), ite_eq_right hkl]
      _ = ((∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1), if k ≤ l then 1 else 0 : ℕ) : ℝ) *
            dominantT m p q 0 := by
          push_cast
          simp only [sum_mul, ite_mul, one_mul, zero_mul]
      _ ≤ (m : ℝ) ^ 2 * dominantT m p q 0 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hD0

/-- **Eq. (52)** (`smallsum`), with the factors that the paper's two steps give: for
`0 ≤ q ≤ p ≤ 1` and an integer `L`,
`P(0 ≤ Z - W ≤ L) ≤ (L + 1)² T*(m, p, q, 0) + (L + 1) P(Z ≥ L) P(W ≥ L)`. The paper writes
`log⁴ n T* + log² n P(Z ≥ log² n) P(W ≥ log² n)` with `L = log² n`, after replacing the term
`P(Z = k₁ + k₂)` of the first sum by `P(Z = k₂)`; the bound follows from the dominant-term argument
of Eq. (48) instead. -/
theorem eq52 {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (m L : ℕ) :
    tailT m p q 0 - tailT m p q (L + 1) ≤
      ((L : ℝ) + 1) ^ 2 * dominantT m p q 0 +
        ((L : ℝ) + 1) * ((∑ l ∈ Icc L m, binPMF m q l) * (∑ k ∈ Icc L m, binPMF m p k)) := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have hq1 : q ≤ 1 := hqp.trans hp
  set D := dominantT m p q 0 with hD
  set B := ∑ l ∈ Icc L m, binPMF m q l with hB
  have hD0 : 0 ≤ D := l8_dominantT_nonneg ⟨hp0, hp⟩ ⟨hq, hq1⟩
  have ha : ∀ k, 0 ≤ binPMF m p k := l8_binPMF_nonneg hp0 hp
  have hb : ∀ l, 0 ≤ binPMF m q l := l8_binPMF_nonneg hq hq1
  have hB0 : 0 ≤ B := sum_nonneg fun l _ => hb l
  -- the difference is the sum over the pairs `k ≤ l ≤ k + L`
  have hdiff : tailT m p q 0 - tailT m p q (L + 1) =
      ∑ k ∈ range (m + 1), ∑ l ∈ range (m + 1),
        if k ≤ l ∧ l ≤ k + L then binPMF m p k * binPMF m q l else 0 := by
    unfold tailT tailTgen
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    have c1 : (0 : ℝ) ≤ (l : ℝ) - k ↔ k ≤ l := by rw [sub_nonneg]; exact Nat.cast_le
    have c2 : ((L : ℝ) + 1) ≤ (l : ℝ) - k ↔ k + L + 1 ≤ l := by
      rw [le_sub_iff_add_le]; norm_cast; omega
    by_cases h1 : k ≤ l
    · by_cases h2 : l ≤ k + L
      · rw [ite_eq_left (c1.2 h1), ite_eq_right (fun h => by have := c2.1 h; omega),
          ite_eq_left ⟨h1, h2⟩, sub_zero]
      · rw [ite_eq_left (c1.2 h1), ite_eq_left (c2.2 (by omega)),
          ite_eq_right (fun h => h2 h.2), sub_self]
    · rw [ite_eq_right (fun h => h1 (c1.1 h)), ite_eq_right (fun h => by have := c2.1 h; omega),
        ite_eq_right (fun h => h1 h.1), sub_self]
  -- the row `k` has at most `L + 1` terms, each at most `T*` if `k < L` (Eq. (48)) and at most
  -- `P(W = k) P(Z ≥ L)` if `k ≥ L`
  have hrow : ∀ k ∈ range (m + 1),
      (∑ l ∈ range (m + 1), if k ≤ l ∧ l ≤ k + L then binPMF m p k * binPMF m q l else 0) ≤
        ((L : ℝ) + 1) * (if k < L then D else 0) +
          ((L : ℝ) + 1) * (if L ≤ k then binPMF m p k else 0) * B := by
    intro k _
    have hcard : (((range (m + 1)).filter (fun l => k ≤ l ∧ l ≤ k + L)).card : ℝ) ≤ L + 1 := by
      have hsub : (range (m + 1)).filter (fun l => k ≤ l ∧ l ≤ k + L) ⊆ Icc k (k + L) := by
        intro l hl
        simp only [mem_filter, mem_range] at hl
        exact mem_Icc.2 hl.2
      have h := card_le_card hsub
      rw [Nat.card_Icc] at h
      exact_mod_cast (by omega : _ ≤ L + 1)
    have hterm : ∀ l ∈ range (m + 1), k ≤ l → binPMF m p k * binPMF m q l ≤
        (if k < L then D else 0) + (if L ≤ k then binPMF m p k else 0) * B := by
      intro l hl hkl
      by_cases hkL : k < L
      · rw [ite_eq_left hkL, ite_eq_right (by omega), zero_mul, add_zero]
        exact l8_term_le_dominantT hq hqp hp hkl
      · rw [ite_eq_right hkL, ite_eq_left (by omega), zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (ha k)
        exact single_le_sum (f := fun l => binPMF m q l) (fun l _ => hb l)
          (mem_Icc.2 ⟨by omega, by simp only [mem_range] at hl; omega⟩)
    have hnn : 0 ≤ (if k < L then D else 0) + (if L ≤ k then binPMF m p k else 0) * B := by
      refine add_nonneg ?_ (mul_nonneg ?_ hB0)
      · split_ifs
        · exact hD0
        · exact le_rfl
      · split_ifs
        · exact ha k
        · exact le_rfl
    calc (∑ l ∈ range (m + 1), if k ≤ l ∧ l ≤ k + L then binPMF m p k * binPMF m q l else 0)
        ≤ ∑ l ∈ range (m + 1), if k ≤ l ∧ l ≤ k + L then
            ((if k < L then D else 0) + (if L ≤ k then binPMF m p k else 0) * B) else 0 := by
          refine sum_le_sum fun l hl => ?_
          by_cases h : k ≤ l ∧ l ≤ k + L
          · rw [ite_eq_left h, ite_eq_left h]
            exact hterm l hl h.1
          · rw [ite_eq_right h, ite_eq_right h]
      _ = (((range (m + 1)).filter (fun l => k ≤ l ∧ l ≤ k + L)).card : ℝ) *
            ((if k < L then D else 0) + (if L ≤ k then binPMF m p k else 0) * B) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ((L : ℝ) + 1) * ((if k < L then D else 0) + (if L ≤ k then binPMF m p k else 0) * B) :=
          mul_le_mul_of_nonneg_right hcard hnn
      _ = _ := by ring
  have hcardL : (((range (m + 1)).filter (fun k => k < L)).card : ℝ) ≤ L + 1 := by
    have hsub : (range (m + 1)).filter (fun k => k < L) ⊆ range L := by
      intro k hk
      simp only [mem_filter] at hk
      exact mem_range.2 hk.2
    have h := card_le_card hsub
    rw [card_range] at h
    exact_mod_cast (by omega : _ ≤ L + 1)
  have hIcc : ∑ k ∈ range (m + 1), (if L ≤ k then binPMF m p k else 0) =
      ∑ k ∈ Icc L m, binPMF m p k := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hdiff]
  calc _ ≤ ∑ k ∈ range (m + 1), (((L : ℝ) + 1) * (if k < L then D else 0) +
          ((L : ℝ) + 1) * (if L ≤ k then binPMF m p k else 0) * B) := sum_le_sum hrow
    _ = ((L : ℝ) + 1) * ((((range (m + 1)).filter (fun k => k < L)).card : ℝ) * D) +
          ((L : ℝ) + 1) * (∑ k ∈ Icc L m, binPMF m p k) * B := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← hIcc, ← sum_filter, sum_const,
          nsmul_eq_mul]
    _ ≤ ((L : ℝ) + 1) * (((L : ℝ) + 1) * D) +
          ((L : ℝ) + 1) * (∑ k ∈ Icc L m, binPMF m p k) * B := by
        gcongr
    _ = _ := by ring

/-- The Chernoff bound `T(M, p, q, 0) ≤ E e^{t(Z - W)} ≤ exp(-M (√p - √q)²)` for
`0 ≤ q ≤ p ≤ 1`, with `e^t = √(p/q)` (for `q = 0`, `T = P(W = 0) = (1 - p)^M`):
`E e^{t(Z - W)} = ((1 - q + q e^t)(1 - p + p e^{-t}))^M` and
`(1 - q + √(pq))(1 - p + √(pq)) = 1 - (√p - √q)² (1 + √(pq))`. -/
theorem l8_chernoff {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (M : ℕ) :
    tailT M p q 0 ≤ exp (-(M * (√p - √q) ^ 2)) := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have hq1 : q ≤ 1 := hqp.trans hp
  rcases hq.eq_or_lt with hq0 | hq0
  · subst hq0
    have hb : ∀ l, binPMF M 0 l = if l = 0 then 1 else 0 := by
      intro l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp [binPMF]
      · simp [binPMF, hl.ne', zero_pow hl.ne']
    have hT : tailT M p 0 0 = (1 - p) ^ M := by
      unfold tailT tailTgen
      rw [sum_eq_single 0]
      · rw [sum_eq_single 0]
        · simp [binPMF]
        · intro l _ hl
          rw [hb l, ite_eq_right hl, mul_zero]
          simp
        · intro h; simp at h
      · intro k _ hk
        refine sum_eq_zero fun l _ => ?_
        rw [hb l]
        split_ifs with h1 h2
        · subst h2
          have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
          push_cast at h1
          linarith
        · rw [mul_zero]
        · rfl
      · intro h; simp at h
    rw [hT, Real.sqrt_zero, sub_zero, Real.sq_sqrt hp0]
    calc (1 - p) ^ M ≤ exp (-p) ^ M :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) M
      _ = exp (-(M * p)) := by rw [← Real.exp_natCast_mul]; ring_nf
  · set a := √p with ha_def
    set b := √q with hb_def
    have ha : 0 < a := Real.sqrt_pos.2 (hq0.trans_le hqp)
    have hb : 0 < b := Real.sqrt_pos.2 hq0
    have hba : b ≤ a := Real.sqrt_le_sqrt hqp
    have hpa : p = a ^ 2 := (Real.sq_sqrt hp0).symm
    have hqb : q = b ^ 2 := (Real.sq_sqrt hq).symm
    set r := a / b with hr
    have hr0 : 0 < r := div_pos ha hb
    have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hb]; linarith
    have h1 : tailT M p q 0 ≤ ∑ k ∈ range (M + 1), ∑ l ∈ range (M + 1),
        binPMF M p k * binPMF M q l * (r ^ l * r⁻¹ ^ k) := by
      unfold tailT tailTgen
      refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
      have h0 : 0 ≤ binPMF M p k * binPMF M q l :=
        mul_nonneg (l8_binPMF_nonneg hp0 hp k) (l8_binPMF_nonneg hq hq1 l)
      split_ifs with h
      · have hkl : k ≤ l := by exact_mod_cast sub_nonneg.1 h
        have hge : 1 ≤ r ^ l * r⁻¹ ^ k := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
          have : r ^ (k + d) * r⁻¹ ^ k = r ^ d := by
            rw [pow_add, mul_comm (r ^ k), mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow,
              mul_one]
          rw [this]
          exact one_le_pow₀ hr1
        exact le_mul_of_one_le_right h0 hge
      · positivity
    have h2 : ∑ k ∈ range (M + 1), ∑ l ∈ range (M + 1),
        binPMF M p k * binPMF M q l * (r ^ l * r⁻¹ ^ k) =
          (p * r⁻¹ + (1 - p)) ^ M * (q * r + (1 - q)) ^ M := by
      rw [add_pow, add_pow, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      simp only [binPMF, mul_pow]
      ring
    have e1 : p * r⁻¹ = a * b := by
      rw [hr, hpa, inv_div]; field_simp
    have e2 : q * r = a * b := by
      rw [hr, hqb]; field_simp
    have hprod : (a * b + (1 - p)) * (a * b + (1 - q)) = 1 - (a - b) ^ 2 - a * b * (a - b) ^ 2 := by
      rw [hpa, hqb]; ring
    have hnn1 : 0 ≤ a * b + (1 - p) := by nlinarith
    have hnn2 : 0 ≤ a * b + (1 - q) := by nlinarith
    calc tailT M p q 0 ≤ _ := h1
      _ = ((a * b + (1 - p)) * (a * b + (1 - q))) ^ M := by rw [h2, e1, e2, mul_pow]
      _ ≤ exp (-(a - b) ^ 2) ^ M := by
          refine pow_le_pow_left₀ (mul_nonneg hnn1 hnn2) ?_ M
          rw [hprod]
          nlinarith [Real.add_one_le_exp (-(a - b) ^ 2), mul_nonneg (mul_nonneg ha.le hb.le)
            (sq_nonneg (a - b))]
      _ = exp (-(M * (a - b) ^ 2)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- With `p = α c` and `q = β c`, `c ≥ 0`: `(√p - √q)² = c · 2 f(α, β)`. -/
theorem l8_sqrt_sub_sq {α β c : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (hc : 0 ≤ c) :
    (√(α * c) - √(β * c)) ^ 2 = c * (2 * thresholdF α β) := by
  have hα : 0 ≤ α := hβ.trans hβα
  rw [Real.sqrt_mul hα, Real.sqrt_mul hβ, thresholdF, Real.sqrt_mul hα β]
  have h : (√α * √c - √β * √c) ^ 2 = √c ^ 2 * (√α ^ 2 + √β ^ 2 - 2 * (√α * √β)) := by ring
  rw [h, Real.sq_sqrt hα, Real.sq_sqrt hβ, Real.sq_sqrt hc]
  ring

/-- `edgeProb γ (2m) = γ log(2m)/(2m)` when `γ log(2m)/(2m) ≤ 1`. -/
theorem l8_edgeProb_two_mul {γ : ℝ} {m : ℕ} (h : γ * log (2 * m) / (2 * m) ≤ 1) :
    edgeProb γ (2 * m) = γ * (log (2 * m) / (2 * m)) := by
  unfold edgeProb
  push_cast
  rw [min_eq_right h, mul_div_assoc]

/-- `0 ≤ log(2m)/(2m)`. -/
theorem l8_logdiv_nonneg (m : ℕ) : 0 ≤ log (2 * (m : ℝ)) / (2 * m) := by
  have := Real.log_natCast_nonneg (2 * m)
  push_cast at this
  positivity

/-- The Chernoff bound with `p = α log(2m)/(2m) ≤ 1` and `q = β log(2m)/(2m)`:
`T(M, p, q, 0) ≤ exp(-M (log(2m)/(2m)) 2 f(α, β))`. -/
theorem l8_tailT_le_edge {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) {m : ℕ}
    (hp : α * log (2 * m) / (2 * m) ≤ 1) (M : ℕ) :
    tailT M (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
      exp (-(M * (log (2 * m) / (2 * m) * (2 * thresholdF α β)))) := by
  have hc := l8_logdiv_nonneg m
  have hq' : β * log (2 * m) / (2 * m) ≤ 1 := by
    refine le_trans ?_ hp
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hβα hc
  rw [l8_edgeProb_two_mul hp, l8_edgeProb_two_mul hq', ← l8_sqrt_sub_sq hβ hβα hc]
  refine l8_chernoff (mul_nonneg hβ hc) (mul_le_mul_of_nonneg_right hβα hc) ?_ M
  rw [← mul_div_assoc]
  exact hp

/-- **Eq. (13)** (`eq:comesfromBernstein`): `P_n^{(k)} = T(2k(n/2 - k), p, q, 0) ≤
exp(-(log n / n) · 4k(n/2 - k) · f(α, β))`, for every `n = 2m` with `α log n / n ≤ 1` and every
`k ≤ n/2`.

Departure from the paper: the paper derives (13) from Lemma 8, whose `o(1)` it drops; proved by
the Chernoff bound `T(M, p, q, 0) ≤ E e^{t(Z - W)}` with `e^t = √(p/q)`, which gives
`exp(-M (√p - √q)²)` (`l8_chernoff`). -/
theorem eq13 {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (m k : ℕ) (hk : k ≤ m)
    (hp : α * log (2 * m) / (2 * m) ≤ 1) :
    tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
      exp (-(log (2 * m) / (2 * m)) * (4 * k * (m - k : ℕ)) * thresholdF α β) := by
  refine (l8_tailT_le_edge hβ hβα hp _).trans (le_of_eq ?_)
  congr 1
  push_cast [Nat.cast_sub hk]
  ring

/-- **Eq. (27)** (`behaviorT`): `T(n/2, α log n / n, β log n / n, 0) = exp(-(f(α, β) + o(1)) log n)`
("It can be shown that", without a proof in the paper).

The lower bound: `T ≥ T*` (Eq. (45)) and Eq. (30) of Lemma 7 with `m = n/2` and `ε = 0`. The upper
bound: the Chernoff bound of Eq. (13) with `M = n/2`. -/
theorem eq27 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      exp (-(thresholdF α β + η) * log (2 * m)) ≤
          tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ∧
        tailT m (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
          exp (-(thresholdF α β - η) * log (2 * m)) := by
  have hα : 0 < α := hβ.trans hβα
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  have hU := h2m.eventually (lemma7_upper hα hβ (c := 1 / 2) (c' := 1) (by norm_num) one_pos 0
    (η := 2 * η) (by positivity))
  have hE := h2m.eventually (edgeProb_eventually_eq α)
  filter_upwards [hU, hE, eventually_ge_atTop 1] with m hU hE hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 ≤ log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hp : α * log (2 * m) / (2 * m) ≤ 1 := by
    have h1 : edgeProb α (2 * m) ≤ 1 := min_le_left _ _
    rw [hE] at h1
    push_cast at h1
    exact h1
  constructor
  · have hlt : (m : ℝ) < 1 * ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      have h2 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
      have h3 := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rw [Real.rpow_one] at h3
      push_cast at h3 ⊢
      linarith
    have h := hU m (by push_cast; linarith) hlt 0 (by simp)
    have h45 := eq45 (edgeProb_mem_Icc hα.le (2 * m)) (edgeProb_mem_Icc hβ.le (2 * m)) m 0
    simp only [Nat.cast_zero] at h45
    refine le_trans (le_of_eq ?_) (h.trans h45)
    congr 1
    rw [Int.cast_zero, zero_div, gFun_zero α β hα.le hβ.le]
    push_cast
    field_simp
  · refine (l8_tailT_le_edge hβ.le hβα.le hp m).trans (exp_le_exp.2 ?_)
    have : (m : ℝ) * (log (2 * m) / (2 * m) * (2 * thresholdF α β)) =
        thresholdF α β * log (2 * m) := by
      field_simp
    nlinarith [mul_nonneg hη.le hx0]

/-- `f(α, β) ≥ 0` for `0 ≤ β ≤ α`: `2 f(α, β) = (√α - √β)²`. -/
theorem l8_thresholdF_nonneg {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) : 0 ≤ thresholdF α β := by
  have h := l8_sqrt_sub_sq hβ hβα zero_le_one
  simp only [mul_one, one_mul] at h
  nlinarith [sq_nonneg (√α - √β)]

/-- `P(Bin(M, 0) = l)` is `1` at `l = 0` and `0` elsewhere. -/
theorem l8_binPMF_zero (M l : ℕ) : binPMF M 0 l = if l = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [binPMF]
  · simp [binPMF, hl.ne', zero_pow hl.ne']

/-- `P(Bin(M, g) ≥ L) = T(M, 0, g, L)`: with `p = 0` the `W`-sum vanishes. -/
theorem l8_sum_Icc_eq_tailT (M L : ℕ) (g : ℝ) :
    ∑ l ∈ Icc L M, binPMF M g l = tailT M 0 g L := by
  unfold tailT tailTgen
  symm
  rw [sum_eq_single 0]
  · simp only [l8_binPMF_zero, ite_true, one_mul, Nat.cast_zero, sub_zero]
    rw [← sum_filter]
    congr 1
    ext l
    simp only [mem_Icc, mem_filter, mem_range, Nat.cast_le]
    omega
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    rw [l8_binPMF_zero, ite_eq_right hk, zero_mul]
    split_ifs <;> rfl
  · intro h
    simp at h

open MeasureTheory ProbabilityTheory unitInterval in
/-- A property that holds at `0` and at `1` holds almost surely under `Ber(1, 0, r)`. -/
theorem l8_ae_ber (r : I) {P : ℝ → Prop} (hP : MeasurableSet {x | P x}) (h1 : P 1) (h0 : P 0) :
    ∀ᵐ x ∂Ber((1 : ℝ), 0, r), P x := by
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem r hP.compl (fun h => h h1) (fun h => h h0)

open MeasureTheory ProbabilityTheory unitInterval in
/-- The closed form of Bernstein's inequality for `T`: for `t ≥ 0`,
`P(Z - W ≥ N(q - p) + t) ≤ exp(-(t²/2)/(N(p(1 - p) + q(1 - q)) + t/3))`, the inequality
`External.BoucheronLugosiMassart2013.bernstein` for the `2N` centred variables `Z_i - q` and
`p - W_i`, bounded by `1`, whose variances add up to `N(p(1 - p) + q(1 - q))`. -/
theorem l8_bernstein (N : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    tailT N p q (N * (q - p) + t) ≤
      exp (-(t ^ 2 / 2) / (N * (p * (1 - p) + q * (1 - q)) + t / 3)) := by
  set p' : I := ⟨p, hp⟩ with hp'
  set q' : I := ⟨q, hq⟩ with hq'
  set ε := (N : ℝ) * (q - p) + t with hε
  have hT : tailT N p q ε =
      ((Measure.pi fun _ : Fin N => Ber((1 : ℝ), 0, q')).prod
          (Measure.pi fun _ : Fin N => Ber((1 : ℝ), 0, p'))).real
        {x | ε ≤ ∑ i, (x.1 i - x.2 i)} := tailT_eq_measure N p' q' ε
  rw [hT]
  -- the product of the `2N` Bernoulli laws, indexed by `Fin N ⊕ Fin N`
  set ν : Fin N ⊕ Fin N → Measure ℝ :=
    Sum.elim (fun _ => Ber((1 : ℝ), 0, q')) (fun _ => Ber((1 : ℝ), 0, p')) with hν
  have hνP : ∀ s, IsProbabilityMeasure (ν s) := by
    rintro (i | i)
    · simp only [hν, Sum.elim_inl]; infer_instance
    · simp only [hν, Sum.elim_inr]; infer_instance
  set μ := Measure.pi ν with hμ
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin N ⊕ Fin N => ℝ) ν
  set S := {x : (Fin N → ℝ) × (Fin N → ℝ) | ε ≤ ∑ i, (x.1 i - x.2 i)} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hpre := hmp.measureReal_preimage hSm.nullMeasurableSet
  -- the centred variables `Z_i - q` and `p - W_i`
  set g : Fin N ⊕ Fin N → ℝ → ℝ := Sum.elim (fun _ x => x - q) (fun _ x => p - x) with hg
  have hgm : ∀ s, Measurable (g s) := by
    rintro (i | i)
    · simp only [hg, Sum.elim_inl]; fun_prop
    · simp only [hg, Sum.elim_inr]; fun_prop
  set e : Fin N ⊕ Fin N ≃ Fin (N + N) := finSumFinEquiv with he
  set X : Fin (N + N) → (Fin N ⊕ Fin N → ℝ) → ℝ := fun j ω => g (e.symm j) (ω (e.symm j))
    with hX
  have hind0 : iIndepFun (fun s (ω : Fin N ⊕ Fin N → ℝ) => g s (ω s)) μ :=
    iIndepFun_pi (fun s => (hgm s).aemeasurable)
  have hind : iIndepFun X μ := hind0.precomp e.symm.injective
  have hXm : ∀ j, Measurable (X j) := fun j => (hgm _).comp (measurable_pi_apply _)
  -- the laws of the coordinates
  have hev : ∀ s, MeasurePreserving (Function.eval s) μ (ν s) := fun s => measurePreserving_eval ν s
  have hint_s : ∀ s (F : ℝ → ℝ), Integrable F (ν s) := by
    rintro (i | i) F
    · exact integrable_bernoulliMeasure _ _ _ F
    · exact integrable_bernoulliMeasure _ _ _ F
  have hint_eval : ∀ s (F : ℝ → ℝ), Measurable F →
      ∫ ω, F (ω s) ∂μ = ∫ x, F x ∂(ν s) := by
    intro s F hF
    rw [← (hev s).map_eq, integral_map (measurable_pi_apply s).aemeasurable
      hF.aestronglyMeasurable]
  have hbound : ∀ j, ∀ᵐ ω ∂μ, X j ω ≤ 1 := by
    intro j
    have hs : ∀ s, ∀ᵐ x ∂(ν s), g s x ≤ 1 := by
      rintro (i | i)
      · simp only [hν, hg, Sum.elim_inl]
        exact l8_ae_ber q' (measurableSet_le (by fun_prop) measurable_const)
          (by linarith [hq.1]) (by linarith [hq.1])
      · simp only [hν, hg, Sum.elim_inr]
        exact l8_ae_ber p' (measurableSet_le (by fun_prop) measurable_const)
          (by linarith [hp.2]) (by linarith [hp.2])
    exact (Measure.tendsto_eval_ae_ae (i := e.symm j)).eventually (hs (e.symm j))
  have hint : ∀ j, Integrable (fun ω => X j ω ^ 2) μ := by
    intro j
    exact (hev (e.symm j)).integrable_comp_of_integrable
      (hint_s (e.symm j) (fun x => g (e.symm j) x ^ 2))
  have hcent : ∀ j, ∫ ω, X j ω ∂μ = 0 := by
    intro j
    rw [show (fun ω => X j ω) = fun ω => g (e.symm j) (ω (e.symm j)) from rfl,
      hint_eval _ _ (hgm _)]
    rcases e.symm j with i | i
    · simp only [hν, hg, Sum.elim_inl]
      rw [integral_bernoulliMeasure]
      simp [hq']
      ring
    · simp only [hν, hg, Sum.elim_inr]
      rw [integral_bernoulliMeasure]
      simp [hp']
      ring
  have hvar : ∀ s, ∫ ω, g s (ω s) ^ 2 ∂μ =
      Sum.elim (fun _ => q * (1 - q)) (fun _ => p * (1 - p)) s := by
    intro s
    rw [hint_eval s (fun x => g s x ^ 2) ((hgm s).pow_const 2)]
    rcases s with i | i
    · simp only [hν, hg, Sum.elim_inl]
      rw [integral_bernoulliMeasure]
      simp [hq']
      ring
    · simp only [hν, hg, Sum.elim_inr]
      rw [integral_bernoulliMeasure]
      simp [hp']
      ring
  have hv : ∑ j, ∫ ω, X j ω ^ 2 ∂μ ≤ N * (p * (1 - p) + q * (1 - q)) := by
    refine le_of_eq ?_
    rw [show (∑ j, ∫ ω, X j ω ^ 2 ∂μ) = ∑ j, ∫ ω, g (e.symm j) (ω (e.symm j)) ^ 2 ∂μ from rfl,
      Equiv.sum_comp e.symm (fun s => ∫ ω, g s (ω s) ^ 2 ∂μ), Fintype.sum_sum_type]
    simp only [hvar, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hB := External.BoucheronLugosiMassart2013.bernstein X hXm hind zero_le_one hbound hint
    hcent hv ht
  rw [one_mul] at hB
  refine le_trans (le_of_eq ?_) hB
  -- the event `{t ≤ ∑ X_j}` is the preimage of `{ε ≤ Z - W}`
  have hset : {ω | t ≤ ∑ j, X j ω} = MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS, MeasurableEquiv.coe_sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi_apply]
    rw [show (∑ j, X j ω) = ∑ j, g (e.symm j) (ω (e.symm j)) from rfl,
      Equiv.sum_comp e.symm (fun s => g s (ω s)), Fintype.sum_sum_type]
    simp only [hg, Sum.elim_inl, Sum.elim_inr, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hε]
    constructor <;> intro h <;> linarith
  rw [hset, hpre]
  rfl

/-- The exponent of Bernstein's inequality: `(t²/2)/(v + t/3) ≥ 3t/8` for `0 ≤ v ≤ t`. -/
theorem l8_bern_exp {v t : ℝ} (hv0 : 0 ≤ v) (hvt : v ≤ t) (ht : 0 < t) :
    3 * t / 8 ≤ t ^ 2 / 2 / (v + t / 3) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `(log x)² ≤ δ x` for `x` large. -/
theorem l8_log_sq_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, log x ^ 2 ≤ δ * x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  filter_upwards [h.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with x hx hx0
  simp only [one_mul, add_zero] at hx
  rw [div_lt_iff₀ hx0] at hx
  linarith

/-- `1 ≤ log x ≤ δ x` for `x` large. -/
theorem l8_log_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, 1 ≤ log x ∧ log x ≤ δ * x := by
  filter_upwards [l8_log_sq_le hδ, tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
  exact ⟨h2, by nlinarith⟩

/-- `log n → ∞`. -/
theorem l8_tendsto_log_nat : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `x ≥ 2` when `x ≥ 0` and `log x ≥ 1`. -/
theorem l8_two_le_of_one_le_log {x : ℝ} (hx : 0 ≤ x) (h : 1 ≤ log x) : 2 ≤ x := by
  have hx0 : 0 < x := by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, log_zero] at h; linarith
    · exact h0
  linarith [log_le_sub_one_of_pos hx0]

/-- **Eq. (51)** (`Bst1`): when `m < n log log n`,
`P(Z - W ≥ log² n) ≤ exp(-Ω(1) log² n / log log n)`, by Bernstein's inequality; `Ω(1)` is a
constant `κ > 0` that depends on `α` and `β` only.

Bernstein's inequality (`l8_bernstein`) for the `2m` centred variables `Z_j - q` and `p - W_j`,
with `t = m(p - q) + log² n`. Since `m < n log log n`, their variances add up to at most
`m(p + q) ≤ (α + β) log n log log n ≤ log² n ≤ t` for `n` large, and then the exponent
`(t²/2)/(v + t/3)` is at least `3t/8 ≥ (3/8) log² n ≥ (3/8) log² n / log log n`. -/
theorem eq51 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) < n * log (log n) →
      tailT m (edgeProb α n) (edgeProb β n) (log n ^ 2) ≤ exp (-κ * log n ^ 2 / log (log n)) := by
  have hα : 0 < α := hβ.trans hβα
  refine ⟨3 / 8, by norm_num, ?_⟩
  filter_upwards [l8_tendsto_log_nat.eventually (l8_log_le (δ := 1 / (α + β + 1)) (by positivity)),
    eventually_ge_atTop 1] with n hlog hn1
  intro M hM
  obtain ⟨hy1, hyx⟩ := hlog
  set x := log (n : ℝ) with hx
  set y := log x with hy
  set p := edgeProb α n with hp_def
  set q := edgeProb β n with hq_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx0 : 0 ≤ x := Real.log_natCast_nonneg n
  have hx2 : 2 ≤ x := l8_two_le_of_one_le_log hx0 hy1
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hα.le n
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hβ.le n
  have hqp : q ≤ p := edgeProb_mono_of_le hβ.le hβα.le n
  have hpx : p ≤ α * x / n := min_le_right _ _
  have hqx : q ≤ β * x / n := min_le_right _ _
  have hMn : (M : ℝ) / n ≤ y := by rw [div_le_iff₀ hn0]; linarith
  -- `(α + β) log log n ≤ log n`
  have hyx' : (α + β) * y ≤ x := by
    have h1 : (α + β) * y ≤ (α + β) * (1 / (α + β + 1) * x) :=
      mul_le_mul_of_nonneg_left hyx (by positivity)
    have h2 : (α + β) * (1 / (α + β + 1) * x) ≤ x := by
      rw [← mul_assoc, mul_one_div]
      exact mul_le_of_le_one_left hx0 (by rw [div_le_one (by positivity)]; linarith)
    linarith
  set t := (M : ℝ) * (p - q) + x ^ 2 with ht
  have htx : x ^ 2 ≤ t := by
    have : 0 ≤ (M : ℝ) * (p - q) := mul_nonneg (Nat.cast_nonneg M) (by linarith)
    linarith
  set v := (M : ℝ) * (p * (1 - p) + q * (1 - q)) with hv
  have hv0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg M)
    (add_nonneg (mul_nonneg hp.1 (by linarith [hp.2])) (mul_nonneg hq.1 (by linarith [hq.2])))
  have hvt : v ≤ t := by
    have h1 : v ≤ (M : ℝ) * (p + q) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
      nlinarith [hp.1, hq.1]
    have h2 : (M : ℝ) * (p + q) ≤ (α + β) * x * ((M : ℝ) / n) := by
      have : p + q ≤ (α + β) * x / n := by
        have := add_le_add hpx hqx
        rw [← add_div, ← add_mul] at this
        exact this
      calc (M : ℝ) * (p + q) ≤ (M : ℝ) * ((α + β) * x / n) :=
            mul_le_mul_of_nonneg_left this (Nat.cast_nonneg M)
        _ = _ := by ring
    have h3 : (α + β) * x * ((M : ℝ) / n) ≤ (α + β) * x * y :=
      mul_le_mul_of_nonneg_left hMn (by positivity)
    nlinarith
  have hB := l8_bernstein M hp hq (t := t) (by nlinarith)
  rw [show (M : ℝ) * (q - p) + t = x ^ 2 by rw [ht]; ring] at hB
  refine hB.trans (exp_le_exp.2 ?_)
  have hE := l8_bern_exp hv0 hvt (by nlinarith)
  have hy0 : 0 < y := by linarith
  have h1 : 3 / 8 * x ^ 2 / y ≤ 3 / 8 * x ^ 2 := by
    rw [div_le_iff₀ hy0]; nlinarith
  rw [neg_div, neg_mul, neg_div]
  linarith

/-- Eqs. (53) and (54) (`Bst2`, `Bst3`) of the proof of Lemma 8: when `m < n log log n`,
`P(Bin(m, γ log n / n) ≥ log² n) ≤ exp(-Ω(1) log² n / log log n)`, by Bernstein's inequality as
in Eq. (51), with `L = ⌊log² n⌋`: for the centred variables `X_i - g`, `g = γ log n / n`, and
`t = L - m g ≥ log² n / 2` for `n` large, the variance sum `m g(1 - g) ≤ γ log n log log n` is at
most `t`, and the exponent is at least `3t/8 ≥ (3/16) log² n`. -/
theorem l8_bst {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (M : ℝ) < n * log (log n) →
      ∑ l ∈ Icc ⌊log n ^ 2⌋₊ M, binPMF M (edgeProb γ n) l ≤
        exp (-κ * log n ^ 2 / log (log n)) := by
  refine ⟨3 / 16, by norm_num, ?_⟩
  filter_upwards [l8_tendsto_log_nat.eventually (l8_log_le (δ := 1 / (4 * γ + 1)) (by positivity)),
    eventually_ge_atTop 1] with n hlog hn1
  intro M hM
  obtain ⟨hy1, hyx⟩ := hlog
  set x := log (n : ℝ) with hx
  set y := log x with hy
  set g := edgeProb γ n with hg_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx0 : 0 ≤ x := Real.log_natCast_nonneg n
  have hx2 : 2 ≤ x := l8_two_le_of_one_le_log hx0 hy1
  have hg : g ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hγ n
  have hgx : g ≤ γ * x / n := min_le_right _ _
  have hMn : (M : ℝ) / n ≤ y := by rw [div_le_iff₀ hn0]; linarith
  have hMg : (M : ℝ) * g ≤ γ * x * y := by
    calc (M : ℝ) * g ≤ (M : ℝ) * (γ * x / n) := mul_le_mul_of_nonneg_left hgx (Nat.cast_nonneg M)
      _ = γ * x * ((M : ℝ) / n) := by ring
      _ ≤ γ * x * y := mul_le_mul_of_nonneg_left hMn (by positivity)
  have hγxy : γ * x * y ≤ x ^ 2 / 4 := by
    have h1 : 4 * γ * y ≤ 4 * γ * (1 / (4 * γ + 1) * x) :=
      mul_le_mul_of_nonneg_left hyx (by positivity)
    have h2 : 4 * γ * (1 / (4 * γ + 1) * x) ≤ x := by
      rw [← mul_assoc, mul_one_div]
      exact mul_le_of_le_one_left hx0 (by rw [div_le_one (by positivity)]; linarith)
    nlinarith
  set L := ⌊x ^ 2⌋₊ with hL_def
  have hL : x ^ 2 < L + 1 := Nat.lt_floor_add_one _
  set t := (L : ℝ) - M * g with ht
  have htx : x ^ 2 / 2 ≤ t := by nlinarith
  set v := (M : ℝ) * (0 * (1 - 0) + g * (1 - g)) with hv
  have hv0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg M) (by nlinarith [hg.1, hg.2])
  have hvt : v ≤ t := by
    have : v ≤ (M : ℝ) * g := by
      rw [hv]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
      nlinarith [hg.1, hg.2]
    nlinarith
  have hB := l8_bernstein M (p := 0) (q := g) ⟨le_rfl, zero_le_one⟩ hg (t := t) (by nlinarith)
  rw [show (M : ℝ) * (g - 0) + t = L by rw [ht]; ring,
    show (M : ℝ) * (0 * (1 - 0) + g * (1 - g)) = v by rw [hv]] at hB
  rw [l8_sum_Icc_eq_tailT]
  refine hB.trans (exp_le_exp.2 ?_)
  have hE := l8_bern_exp hv0 hvt (by nlinarith)
  have hy0 : 0 < y := by linarith
  have h1 : 3 / 16 * x ^ 2 / y ≤ 3 / 16 * x ^ 2 := by
    rw [div_le_iff₀ hy0]; nlinarith
  rw [neg_div, neg_mul, neg_div]
  linarith

/-- The growth facts on `x = log n` that the second case of the proof of Lemma 8 uses: for `x`
large, `log x ≥ 1`, `log x ≥ 4/η`, `3(x² + 1)² ≤ e^{xη/2}` and
`3(x² + 1) e^{-κ x²/log x} ≤ e^{-2 f x log x}`. -/
theorem l8_asymp {f η κ : ℝ} (hf : 0 ≤ f) (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ log x ∧ 4 / η ≤ log x ∧ 3 * (x ^ 2 + 1) ^ 2 ≤ exp (x * η / 2) ∧
      3 * (x ^ 2 + 1) * exp (-κ * x ^ 2 / log x) ≤ exp (-(2 * f * x * log x)) := by
  set c := log 6 + 2 + 2 * f with hc
  have hl6 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have hc0 : 0 < c := by positivity
  filter_upwards [l8_log_le (δ := η / 16) (by positivity),
    l8_log_sq_le (δ := κ / c) (by positivity),
    tendsto_log_atTop.eventually_ge_atTop (4 / η), eventually_ge_atTop (max 1 (4 * log 12 / η))]
    with x hlog hy2 hy3 hx
  obtain ⟨hy1, hyx⟩ := hlog
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx12 : 4 * log 12 / η ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  set y := log x with hy
  refine ⟨hy1, hy3, ?_, ?_⟩
  · have e : 12 * x ^ 4 = exp (log 12 + 4 * y) := by
      rw [exp_add, exp_log (by norm_num), show (4 : ℝ) * y = ((4 : ℕ) : ℝ) * y by norm_num,
        Real.exp_natCast_mul, hy, exp_log hx0]
    have h1 : 3 * (x ^ 2 + 1) ^ 2 ≤ 12 * x ^ 4 := by
      have h : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith
      calc 3 * (x ^ 2 + 1) ^ 2 ≤ 3 * (2 * x ^ 2) ^ 2 := by gcongr
        _ = 12 * x ^ 4 := by ring
    have h2 : log 12 + 4 * y ≤ x * η / 2 := by
      have : log 12 ≤ x * η / 4 := by rw [div_le_iff₀ hη] at hx12; linarith
      nlinarith
    calc _ ≤ 12 * x ^ 4 := h1
      _ = _ := e
      _ ≤ _ := exp_le_exp.2 h2
  · have hy0 : 0 < y := by linarith
    have e : 6 * x ^ 2 = exp (log 6 + 2 * y) := by
      rw [exp_add, exp_log (by norm_num), show (2 : ℝ) * y = ((2 : ℕ) : ℝ) * y by norm_num,
        Real.exp_natCast_mul, hy, exp_log hx0]
    have h1 : 3 * (x ^ 2 + 1) ≤ 6 * x ^ 2 := by nlinarith
    have hkey : log 6 + 2 * y + 2 * f * x * y ≤ κ * x ^ 2 / y := by
      rw [le_div_iff₀ hy0]
      have a1 : y ≤ x * y ^ 2 := by nlinarith
      have a2 : y ^ 2 ≤ x * y ^ 2 := by nlinarith
      have a3 := mul_le_mul_of_nonneg_left a1 hl6
      calc (log 6 + 2 * y + 2 * f * x * y) * y ≤ c * x * y ^ 2 := by rw [hc]; nlinarith
        _ ≤ c * x * (κ / c * x) := by gcongr
        _ = κ * x ^ 2 := by field_simp
    calc 3 * (x ^ 2 + 1) * exp (-κ * x ^ 2 / y) ≤ 6 * x ^ 2 * exp (-κ * x ^ 2 / y) := by gcongr
      _ = exp (log 6 + 2 * y + -κ * x ^ 2 / y) := by rw [e, ← exp_add]
      _ ≤ exp (-(2 * f * x * y)) := exp_le_exp.2 (by rw [neg_mul, neg_div]; linarith)

/-- **Lemma 8** (`lemma:pnk_fromCLT_ITub`): for `n` sufficiently large and `1 ≤ k ≤ n/4`,
`T(m, α log n / n, β log n / n, 0) ≤ exp(-(2m/n)(f(α, β) + o(1)) log n)` with `m = 2k(n/2 - k)`,
the `o(1)` uniform in `k`.

The paper's two cases, with `n = 2m`, `M = 2k(m - k)`, `x = log n` and `r = M/n ≥ 1/2`.
If `M ≥ n log log n`: `T ≤ M² T*` (Eq. (48)), `T* ≤ exp(-r x (2f - η))` (Eq. (29)), and
`M² ≤ n⁴ = e^{4x}` is absorbed since `r η ≥ η log log n ≥ 4`. If `M < n log log n`:
`T = P(0 ≤ Z - W ≤ L) + P(Z - W ≥ L + 1)` with `L = ⌊log² n⌋`; the first term is bounded by
Eq. (52), with `T*` bounded by Eq. (29) and `P(Z ≥ L)`, `P(W ≥ L)` by Eqs. (53), (54)
(`l8_bst`), the second by Eq. (51); the three error terms are each at most a third of
`exp(-r x (2f - 2η))`, since `log² n / log log n` grows faster than `log n log log n ≥ r x`. -/
theorem lemma8 {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → 4 * k ≤ 2 * m →
      tailT (2 * k * (m - k)) (edgeProb α (2 * m)) (edgeProb β (2 * m)) 0 ≤
        exp (-(2 * (2 * k * (m - k) : ℕ) / (2 * m : ℝ)) * (thresholdF α β - η) * log (2 * m)) := by
  have hα : 0 < α := hβ.trans hβα
  have hf : 0 ≤ thresholdF α β := l8_thresholdF_nonneg hβ.le hβα.le
  obtain ⟨κ, hκ, h51⟩ := eq51 hβ hβα
  obtain ⟨κZ, hκZ, hZ⟩ := l8_bst hβ.le
  obtain ⟨κW, hκW, hW⟩ := l8_bst hα.le
  have hκ₀ : 0 < min κ (κZ + κW) := lt_min hκ (by linarith)
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)
  filter_upwards [h2m.eventually h51, h2m.eventually hZ, h2m.eventually hW,
    h2m.eventually (lemma7_lower hα hβ 0 hη),
    h2m.eventually (l8_tendsto_log_nat.eventually (l8_asymp hf hη hκ₀)),
    eventually_ge_atTop 2] with m h51 hZ hW h7 hA hm2
  intro k hk1 hk2
  obtain ⟨hy1, hyη, hA1, hA2⟩ := hA
  have hkm : k ≤ m := by omega
  have hcast : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  set f := thresholdF α β with hf_def
  set κ₀ := min κ (κZ + κW) with hκ₀_def
  set n : ℕ := 2 * m with hn
  set M : ℕ := 2 * k * (m - k) with hM
  set x : ℝ := log (n : ℝ) with hx
  set y : ℝ := log x with hy
  set p := edgeProb α n with hp_def
  set q := edgeProb β n with hq_def
  have hn4 : 4 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 ≤ x := Real.log_natCast_nonneg n
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hα.le n
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := edgeProb_mem_Icc hβ.le n
  have hqp : q ≤ p := edgeProb_mono_of_le hβ.le hβα.le n
  -- `n/2 ≤ M ≤ n²`
  have hMm : m ≤ M := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkm
    have hjk : m - k = j := by omega
    rw [hM, hjk]
    nlinarith
  have hMn2 : M ≤ n ^ 2 := by
    have : M ≤ 2 * m * m := by
      rw [hM]
      exact Nat.mul_le_mul (by omega) (Nat.sub_le m k)
    rw [hn]
    nlinarith
  set r : ℝ := (M : ℝ) / n with hr
  have hr2 : 1 / 2 ≤ r := by
    rw [hr, le_div_iff₀ hn0]
    have : (m : ℝ) ≤ M := by exact_mod_cast hMm
    have : (n : ℝ) = 2 * m := by rw [hn]; push_cast; ring
    linarith
  have hr0 : 0 ≤ r := by linarith
  -- the target is `exp(-r x (2f - 2η))`
  have hRe : -(2 * (M : ℝ) / n) * (f - η) * x = -(r * x * (2 * f - 2 * η)) := by
    rw [hr]; ring
  rw [hRe]
  -- Eq. (29) with `ε = 0`
  have hD : dominantT M p q 0 ≤ exp (-(r * x * (2 * f - η))) := by
    have h := h7 M 0 (by simp)
    rw [Int.cast_zero, zero_div, gFun_zero α β hα.le hβ.le] at h
    exact h
  by_cases hcase : (n : ℝ) * y ≤ M
  · -- first case: `M ≥ n log log n`
    have hry : y ≤ r := by rw [hr, le_div_iff₀ hn0]; linarith
    have hM3 : 3 ≤ M := by
      have : (4 : ℝ) ≤ M := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        nlinarith
      exact_mod_cast (show (3 : ℝ) ≤ M by linarith)
    have h48 := eq48 hq.1 hqp hp.2 hM3
    have hM2 : (M : ℝ) ^ 2 ≤ exp (4 * x) := by
      have h1 : (M : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hMn2
      have h2 : exp (4 * x) = (n : ℝ) ^ 4 := by
        rw [show (4 : ℝ) * x = ((4 : ℕ) : ℝ) * x by norm_num, Real.exp_natCast_mul, hx,
          exp_log hn0]
      rw [h2]
      calc (M : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    have hrη : 4 ≤ r * η := by
      have := hyη.trans hry
      rw [div_le_iff₀ hη] at this
      exact this
    calc tailT M p q 0 ≤ (M : ℝ) ^ 2 * dominantT M p q 0 := h48
      _ ≤ exp (4 * x) * exp (-(r * x * (2 * f - η))) :=
          mul_le_mul hM2 hD (l8_dominantT_nonneg hp hq) (exp_pos _).le
      _ = exp (4 * x - r * x * (2 * f - η)) := by rw [← exp_add]; ring_nf
      _ ≤ exp (-(r * x * (2 * f - 2 * η))) := by
          apply exp_le_exp.2
          nlinarith [mul_le_mul_of_nonneg_left hrη hx0]
  · -- second case: `M < n log log n`
    push Not at hcase
    set L := ⌊x ^ 2⌋₊ with hL_def
    have hL1 : x ^ 2 < L + 1 := Nat.lt_floor_add_one _
    have hLx : (L : ℝ) + 1 ≤ x ^ 2 + 1 := by
      have := Nat.floor_le (sq_nonneg x); linarith
    have h52 := eq52 hq.1 hqp hp.2 M L
    have hT2 : tailT M p q (L + 1) ≤ tailT M p q (x ^ 2) := l8_tailT_anti hp hq hL1.le
    have h51' := h51 M hcase
    have hZ' := hZ M hcase
    have hW' := hW M hcase
    set R := exp (-(r * x * (2 * f - 2 * η))) with hR_def
    set E := exp (-κ₀ * x ^ 2 / y) with hE_def
    have hy0 : 0 < y := by linarith
    have hE0 : 0 ≤ E := (exp_pos _).le
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    -- `R ≥ e^{-2 f x y}`, since `r < log log n`
    have hR : exp (-(2 * f * x * y)) ≤ R := by
      apply exp_le_exp.2
      have hry : r ≤ y := by rw [hr, div_le_iff₀ hn0]; linarith
      have h1 : r * x * (2 * f) ≤ y * x * (2 * f) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hry hx0) (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hr0 hx0) hη.le]
    have hEκ : ∀ c, κ₀ ≤ c → exp (-c * x ^ 2 / y) ≤ E := by
      intro c hc
      apply exp_le_exp.2
      rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx2) hy0.le
    -- the three terms
    have t1 : ((L : ℝ) + 1) ^ 2 * dominantT M p q 0 ≤ R / 3 := by
      have hxe : (x ^ 2 + 1) ^ 2 * exp (-(x * η / 2)) ≤ 1 / 3 := by
        have := mul_le_mul_of_nonneg_right hA1 (exp_pos (-(x * η / 2))).le
        rw [← exp_add, add_neg_cancel, exp_zero] at this
        linarith
      have he : exp (-(r * x * (2 * f - η))) = R * exp (-(r * x * η)) := by
        rw [hR_def, ← exp_add]; ring_nf
      have hrx : exp (-(r * x * η)) ≤ exp (-(x * η / 2)) := by
        apply exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hr2 (mul_nonneg hx0 hη.le)
        linarith
      have hR0 : 0 ≤ R := (exp_pos _).le
      calc ((L : ℝ) + 1) ^ 2 * dominantT M p q 0
          ≤ (x ^ 2 + 1) ^ 2 * exp (-(r * x * (2 * f - η))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hLx 2) hD (l8_dominantT_nonneg hp hq)
              (by positivity)
        _ = R * ((x ^ 2 + 1) ^ 2 * exp (-(r * x * η))) := by rw [he]; ring
        _ ≤ R * ((x ^ 2 + 1) ^ 2 * exp (-(x * η / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrx (by positivity)) hR0
        _ ≤ R * (1 / 3) := mul_le_mul_of_nonneg_left hxe hR0
        _ = R / 3 := by ring
    have t2 : ((L : ℝ) + 1) * ((∑ l ∈ Icc L M, binPMF M q l) * (∑ k ∈ Icc L M, binPMF M p k)) ≤
        R / 3 := by
      have hZW : (∑ l ∈ Icc L M, binPMF M q l) * (∑ k ∈ Icc L M, binPMF M p k) ≤ E := by
        calc _ ≤ exp (-κZ * x ^ 2 / y) * exp (-κW * x ^ 2 / y) :=
              mul_le_mul hZ' hW' (sum_nonneg fun k _ => l8_binPMF_nonneg hp.1 hp.2 k)
                (exp_pos _).le
          _ = exp (-(κZ + κW) * x ^ 2 / y) := by rw [← exp_add]; ring_nf
          _ ≤ E := hEκ _ (min_le_right _ _)
      calc _ ≤ (x ^ 2 + 1) * E :=
            mul_le_mul hLx hZW (mul_nonneg (sum_nonneg fun l _ => l8_binPMF_nonneg hq.1 hq.2 l)
              (sum_nonneg fun k _ => l8_binPMF_nonneg hp.1 hp.2 k)) (by positivity)
        _ ≤ exp (-(2 * f * x * y)) / 3 := by linarith
        _ ≤ R / 3 := by linarith
    have t3 : tailT M p q (L + 1) ≤ R / 3 := by
      have : exp (-κ * x ^ 2 / y) ≤ E := hEκ _ (min_le_left _ _)
      have : E ≤ (x ^ 2 + 1) * E := le_mul_of_one_le_left hE0 (by linarith)
      linarith
    linarith

end Abbe2016
