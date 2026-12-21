module

public import Abbe2016.Defs

/-! # Section VII-B: the trimmed spectral partition

Section VII-B takes from the literature a procedure that recovers all but a fraction `δ(C) → 0` of
the vertices of the sparse model with parameters `(C α, C β)`. This module defines such a
procedure, `spectralPartition`, and proves its deterministic analysis;
`Abbe2016.FullRecovery.PartialRecovery` adds the probability and the guarantee.

The algorithm is the spectral partition of P. Chin, A. Rao, V. Vu, *Stochastic block model and
community detection in sparse graphs: a spectral algorithm with optimal rate of recovery*, COLT
2015, <https://arxiv.org/abs/1501.05021> (Figure 1), in a form that computes with integers only.
Like theirs, it discards the vertices of degree larger than `D` (theirs: `20` times the mean
degree), takes a vector that separates the communities, and puts the `n / 2` vertices of the largest
coordinates in one community. Their vector is the unit vector, in the span of the top two
eigenvectors of the trimmed adjacency matrix, that is orthogonal to the projection of the all-ones
vector on that span. Here the constant `a / n`, with `a` about `n (p + q) / 2`, is subtracted from
the entries, so that the vector is the leading eigenvector of the integer matrix `N`
(`spectralMatrix`), and a column of the power `N ^ (2 n)` stands for it: the column of the largest
diagonal entry, the pivot (`IsSpectralPivot`). `topHalf` is the rounding. The second stage of their
algorithm, which corrects the partition with edges kept apart, is not used.

The analysis, for a labelling `σ` with sign vector `g` and the set `S` of the vertices kept:

- `N / n` is `λ u uᵀ + E` with `u = g_S / √|S|`, `λ = (p - q) |S| / 2` and
  `‖E‖ ≤ ‖(A - E A)_S‖ + 2` (in the proof of `pr_errors_le`);
- for a symmetric matrix `λ u uᵀ + E` with `‖E‖ ≤ λ / 100`, the pivot column of the power `2 n` is
  close to a multiple of `u` (`pr_column_close`);
- the rounding of a vector whose signs are those of `g` outside a set `B` differs from `g` on at
  most `2 |B|` vertices (`pr_card_topHalf_ne_le`);
- the number of errors is therefore at most `2 |Sᶜ|` plus `n` times a constant multiple of
  `(‖E‖ / λ)²` (`pr_errors_le`). -/

@[expose] public section

namespace Abbe2016

open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ### The algorithm -/

open Classical in
/-- The integer matrix `N` of the spectral partition. Its entry `(i, j)` is `n [i ~ j] - a` when `i`
and `j` have degree at most `D`, and `0` otherwise. In the model with edge probabilities `p` and
`q`, with `a` close to `n (p + q) / 2`, it is `n` times the trimmed adjacency matrix with the mean
edge probability subtracted. -/
noncomputable def spectralMatrix (a D : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if #{u | G.Adj i u} ≤ D ∧ #{u | G.Adj j u} ≤ D
    then (if G.Adj i j then (n : ℤ) else 0) - a else 0

/-- The index `c` is the pivot of `W`: the least index of a largest diagonal entry. -/
def IsSpectralPivot (W : Matrix (Fin n) (Fin n) ℤ) (c : Fin n) : Prop :=
  (∀ i, W i i ≤ W c c) ∧ ∀ i < c, W i i < W c c

/-- Finding the pivot is a finite comparison of integers. -/
instance (W : Matrix (Fin n) (Fin n) ℤ) : DecidablePred (IsSpectralPivot W) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The rounding of an integer vector `x`: the vertex `v` is labelled `true` when fewer than `n / 2`
vertices precede it in the decreasing order of the values of `x`, ties broken by the index. -/
def topHalf (x : Fin n → ℤ) (v : Fin n) : Bool :=
  decide (#{u | x v < x u ∨ x u = x v ∧ u < v} < n / 2)

/-- The trimmed spectral partition with parameters `a` and `D`: the top half of the pivot column of
`N ^ (2 n)`, where `N` is `spectralMatrix a D G`. Every step is a finite computation with
integers. -/
noncomputable def spectralPartition (a D n : ℕ) (G : SimpleGraph (Fin n)) : Fin n → Bool :=
  fun v => decide (∃ c, IsSpectralPivot (spectralMatrix a D G ^ (2 * n)) c ∧
    topHalf (fun u => (spectralMatrix a D G ^ (2 * n)) u c) v = true)

/-- A matrix on a nonempty set of indices has a pivot. -/
theorem exists_isSpectralPivot (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℤ) :
    ∃ c, IsSpectralPivot W c := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun i => W i i) univ_nonempty
  set S : Finset (Fin n) := {i | ∀ j, W j j ≤ W i i} with hS
  have hSne : S.Nonempty := ⟨k, by simpa [hS] using fun j => hk j (mem_univ _)⟩
  have hmin : ∀ j, W j j ≤ W (S.min' hSne) (S.min' hSne) := by
    have := S.min'_mem hSne
    simpa [hS] using this
  refine ⟨S.min' hSne, hmin, fun i hi => lt_of_le_of_ne (hmin i) fun h => ?_⟩
  have hiS : i ∈ S := by simpa [hS, h] using hmin
  exact absurd hi (not_lt.2 (S.min'_le i hiS))

/-- The pivot is unique. -/
theorem IsSpectralPivot.unique {W : Matrix (Fin n) (Fin n) ℤ} {c c' : Fin n}
    (h : IsSpectralPivot W c) (h' : IsSpectralPivot W c') : c = c' := by
  rcases lt_trichotomy c c' with hlt | heq | hlt
  · exact absurd (h.1 c') (not_le.2 (h'.2 c hlt))
  · exact heq
  · exact absurd (h'.1 c) (not_le.2 (h.2 c' hlt))

/-- The spectral partition is the rounding of the column of the pivot. -/
theorem spectralPartition_eq_topHalf {a D : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n}
    (hc : IsSpectralPivot (spectralMatrix a D G ^ (2 * n)) c) :
    spectralPartition a D n G = topHalf fun u => (spectralMatrix a D G ^ (2 * n)) u c := by
  funext v
  rw [spectralPartition, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨fun ⟨c', hc', h⟩ => hc.unique hc' ▸ h, fun h => ⟨c, hc, h⟩⟩

/-! ### The rounding -/

/-- The number of vertices that precede a vertex increases along the order of the rounding. -/
private theorem pr_rank_lt {x : Fin n → ℤ} {u v : Fin n} (h : x v < x u ∨ x u = x v ∧ u < v) :
    #{w | x u < x w ∨ x w = x u ∧ w < u} < #{w | x v < x w ∨ x w = x v ∧ w < v} := by
  refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨u, by simpa using h, by simp⟩)
  intro w hw
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  rcases h with h | ⟨h, h'⟩ <;> rcases hw with hw | ⟨hw, hw'⟩
  · exact Or.inl (h.trans hw)
  · exact Or.inl (hw ▸ h)
  · exact Or.inl (h ▸ hw)
  · exact Or.inr ⟨hw.trans h, hw'.trans h'⟩

/-- A vertex that precedes a vertex of the top half is in the top half. -/
private theorem pr_topHalf_of_before {x : Fin n → ℤ} {u v : Fin n}
    (h : x v < x u ∨ x u = x v ∧ u < v) (hv : topHalf x v = true) : topHalf x u = true := by
  rw [topHalf, decide_eq_true_eq] at hv ⊢
  exact (pr_rank_lt h).trans hv

/-- The top half has `n / 2` vertices: the number of vertices that precede `v` is a bijection from
the vertices to `0, …, n - 1`. -/
private theorem pr_card_topHalf (x : Fin n → ℤ) : #{v | topHalf x v = true} = n / 2 := by
  classical
  have hlt : ∀ v : Fin n, #{u | x v < x u ∨ x u = x v ∧ u < v} < n := by
    intro v
    refine (card_lt_card (filter_ssubset.2 ⟨v, mem_univ _, by simp⟩)).trans_le ?_
    simp
  let r : Fin n → Fin n := fun v => ⟨_, hlt v⟩
  have hinj : Function.Injective r := by
    intro u v huv
    have huv' := congrArg Fin.val huv
    by_contra hne
    rcases lt_trichotomy (x u) (x v) with h | h | h
    · exact absurd huv' (pr_rank_lt (Or.inl h)).ne'
    · rcases lt_or_gt_of_ne hne with h' | h'
      · exact absurd huv' (pr_rank_lt (Or.inr ⟨h, h'⟩)).ne
      · exact absurd huv' (pr_rank_lt (Or.inr ⟨h.symm, h'⟩)).ne'
    · exact absurd huv' (pr_rank_lt (Or.inl h)).ne
  have hbij := Finite.injective_iff_bijective.1 hinj
  have h1 : #{v | topHalf x v = true} = #{k : Fin n | k.val < n / 2} := by
    refine card_nbij r ?_ hinj.injOn ?_
    · intro v hv
      simpa [topHalf, r] using hv
    · intro k hk
      obtain ⟨v, rfl⟩ := hbij.2 k
      exact ⟨v, by simpa [topHalf, r] using hk, rfl⟩
  rw [h1, Fin.card_filter_val_lt]
  omega

/-- For `n` even, the rounding is a balanced labelling. -/
theorem pr_topHalf_mem {x : Fin n → ℤ} (hn : Even n) : topHalf x ∈ balancedLabellings n := by
  simp only [balancedLabellings, mem_filter, mem_univ, true_and]
  rw [pr_card_topHalf]
  exact Nat.two_mul_div_two_of_even hn

/-- The errors of the rounding. If the signs of `x` are those of a balanced labelling `σ` outside
`B`, then the top half of `x` differs from `σ` on at most `2 |B|` vertices: if it contains a vertex
outside `B` with the label `false`, then it contains all the vertices outside `B` with the label
`true`, which precede it, so at most `|B|` vertices of the label `true` are missed; and the numbers
of errors of the two kinds agree, since both labellings are balanced. -/
theorem pr_card_topHalf_ne_le {x : Fin n → ℤ} {σ : Fin n → Bool} (hσ : σ ∈ balancedLabellings n)
    {B : Finset (Fin n)} (hpos : ∀ i ∉ B, σ i = true → 0 < x i)
    (hneg : ∀ i ∉ B, σ i = false → x i < 0) : #{v | topHalf x v ≠ σ v} ≤ 2 * #B := by
  classical
  simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ
  set P : Finset (Fin n) := {v | σ v = true} with hP
  set Q : Finset (Fin n) := {v | topHalf x v = true} with hQ
  have hQP : #Q = #P := by rw [hQ, pr_card_topHalf]; omega
  have h1 : #(Q \ P) = #(P \ Q) := by
    have h2 := card_sdiff_add_card_inter Q P
    have h3 := card_sdiff_add_card_inter P Q
    rw [inter_comm] at h3
    omega
  have h2 : #(Q \ P) ≤ #B := by
    by_cases h : Q \ P ⊆ B
    · exact card_le_card h
    · obtain ⟨v, hv, hvB⟩ := not_subset.1 h
      simp only [hP, hQ, mem_sdiff, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hv
      rw [h1]
      refine card_le_card fun u hu => ?_
      by_contra huB
      simp only [hP, hQ, mem_sdiff, mem_filter, mem_univ, true_and] at hu
      exact hu.2 (pr_topHalf_of_before
        (Or.inl ((hneg v hvB hv.2).trans (hpos u huB hu.1))) hv.1)
  have h3 : ({v | topHalf x v ≠ σ v} : Finset (Fin n)) ⊆ (Q \ P) ∪ (P \ Q) := by
    intro v hv
    simp only [hP, hQ, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hv ⊢
    cases h : topHalf x v <;> cases h' : σ v <;> simp_all
  calc _ ≤ #((Q \ P) ∪ (P \ Q)) := card_le_card h3
    _ ≤ #(Q \ P) + #(P \ Q) := card_union_le _ _
    _ ≤ 2 * #B := by omega

/-! ### The spectral analysis -/

/-- The Euclidean norm as a dot product. -/
private theorem pr_norm_toLp (z : Fin n → ℝ) : ‖WithLp.toLp 2 z‖ = √(z ⬝ᵥ z) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [sq]

/-- The bilinear form of a matrix is bounded by its operator norm. -/
private theorem pr_abs_dotProduct_mulVec_le (E : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    |x ⬝ᵥ E *ᵥ y| ≤ ‖E‖ * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  have h1 := inner_toEuclideanCLM E (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only at h1
  rw [← h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h2 := (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E).le_opNorm (WithLp.toLp 2 y)
  rw [l2_opNorm_toEuclideanCLM, pr_norm_toLp y] at h2
  rw [pr_norm_toLp]
  calc √(x ⬝ᵥ x) * ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E (WithLp.toLp 2 y)‖
      ≤ √(x ⬝ᵥ x) * (‖E‖ * √(y ⬝ᵥ y)) := by gcongr
    _ = _ := by ring

/-- The spectral theorem in coordinates: a real symmetric matrix has eigenvalues `μ j` and an
orthonormal basis `b j` of eigenvectors, and the entries of its powers are
`∑ j, μ j ^ N * b j i * b j l`. -/
theorem pr_spectral {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∃ (μ : Fin n → ℝ) (b : Fin n → Fin n → ℝ),
      (∀ j l, ∑ i, b j i * b l i = if j = l then 1 else 0) ∧
      (∀ i l, ∑ j, b j i * b j l = if i = l then 1 else 0) ∧
      ∀ (N : ℕ) i l, (M ^ N) i l = ∑ j, μ j ^ N * (b j i * b j l) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hUl : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUr : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hMeq : M = U * diagonal hM.eigenvalues * star U := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hpow : ∀ N : ℕ, M ^ N = U * diagonal (fun j => hM.eigenvalues j ^ N) * star U := by
    intro N
    induction N with
    | zero => simp [hUr]
    | succ N ih =>
      rw [pow_succ, ih]
      nth_rewrite 2 [hMeq]
      calc U * diagonal (fun j => hM.eigenvalues j ^ N) * star U *
            (U * diagonal hM.eigenvalues * star U)
          = U * diagonal (fun j => hM.eigenvalues j ^ N) * (star U * U) *
              diagonal hM.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hUl, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
            simp only [pow_succ]
  refine ⟨hM.eigenvalues, fun j i => U i j, ?_, ?_, ?_⟩
  · intro j l
    have := congrFun (congrFun hUl j) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · intro i l
    have := congrFun (congrFun hUr i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · intro N i l
    rw [hpow N, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [star_trivial]
    ring

/-- The pivot column of a power is close to a multiple of the planted vector. Let `M` be symmetric
and `M = λ u uᵀ + E` with `|u| = 1`, `‖E‖ ≤ e` and `100 e ≤ λ`, and let `c` be the index of a
largest diagonal entry of `M ^ (2 n)`. Then the column `c` of `M ^ (2 n)`, divided by some `κ ≠ 0`,
is at squared distance at most `4 (e / (λ - e))² + 4 n / 16 ^ n` from `u`.

Proof: the largest eigenvalue `μ` is at least `uᵀ M u ≥ λ - e`, and the component orthogonal to `u`
of its unit eigenvector `v` has norm at most `ρ = e / (λ - e)`. By Parseval's identity every other
eigenvector `w` of the basis has `⟨w, u⟩² ≤ ρ²`, so its eigenvalue is at most
`λ ρ² + e ≤ μ / 2` in absolute value, and `M ^ (2 n) = μ ^ (2 n) (v vᵀ + R)` with `‖R‖ ≤ 4 ^ (-n)`.
Some coordinate of `v` has square at least `1 / n`, so the pivot satisfies
`v_c² ≥ 1 / n - 4 ^ (-n) ≥ 1 / (2 n)`, and its column is `μ ^ (2 n) v_c (v + r)` with
`|r|² ≤ 2 n / 16 ^ n`, while `v` is at squared distance at most `2 ρ²` from `u` or `-u`. -/
theorem pr_column_close (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {u : Fin n → ℝ} (hu : ∑ i, u i ^ 2 = 1) {lam e : ℝ} (hlam : 0 < lam)
    (hE : ‖M - lam • vecMulVec u u‖ ≤ e) (he : 100 * e ≤ lam) {c : Fin n}
    (hc : ∀ i, (M ^ (2 * n)) i i ≤ (M ^ (2 * n)) c c) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∑ i, ((M ^ (2 * n)) i c / κ - u i) ^ 2 ≤
      4 * (e / (lam - e)) ^ 2 + 4 * n / 16 ^ n := by
  obtain ⟨μ, b, horth, hcomp, hpow⟩ := pr_spectral hM
  set E := M - lam • vecMulVec u u with hEdef
  have he0 : 0 ≤ e := (norm_nonneg _).trans hE
  have hle : 0 < lam - e := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the bilinear form of `M`
  have hform : ∀ x y : Fin n → ℝ,
      x ⬝ᵥ M *ᵥ y = lam * (x ⬝ᵥ u) * (y ⬝ᵥ u) + x ⬝ᵥ E *ᵥ y := by
    intro x y
    have hMe : M = lam • vecMulVec u u + E := by rw [hEdef]; abel
    conv_lhs => rw [hMe]
    rw [add_mulVec, dotProduct_add, smul_mulVec, vecMulVec_mulVec, dotProduct_smul]
    simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm u y]
    ring
  have hbil : ∀ x y : Fin n → ℝ, |x ⬝ᵥ E *ᵥ y| ≤ e * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := fun x y =>
    (pr_abs_dotProduct_mulVec_le E x y).trans (by gcongr)
  have huu : u ⬝ᵥ u = 1 := by rw [← hu]; exact sum_congr rfl fun i _ => (sq _).symm
  have hbb : ∀ j, b j ⬝ᵥ b j = 1 := fun j => (horth j j).trans (ite_eq_left rfl)
  -- the eigenvector equation
  have heig : ∀ j, M *ᵥ b j = μ j • b j := by
    intro j
    funext i
    have h1 := hpow 1 i
    simp only [pow_one] at h1
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, h1, sum_mul]
    rw [sum_comm]
    calc ∑ l, ∑ x, μ l * (b l i * b l x) * b j x
        = ∑ l, μ l * b l i * ∑ x, b l x * b j x := by
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = μ j * b j i := by simp [horth]
  set t : Fin n → ℝ := fun j => b j ⬝ᵥ u with ht
  -- Parseval's identity for `u`
  have hexp : ∀ i, ∑ j, t j * b j i = u i := by
    intro i
    simp only [ht, dotProduct, sum_mul]
    rw [sum_comm]
    calc ∑ x, ∑ j, b j x * u x * b j i = ∑ x, u x * ∑ j, b j x * b j i := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = u i := by simp [hcomp]
  have hpars : ∑ j, t j ^ 2 = 1 := by
    rw [← huu]
    calc ∑ j, t j ^ 2 = ∑ j, ∑ i, t j * b j i * u i := by
          refine sum_congr rfl fun j _ => ?_
          rw [sq]; nth_rewrite 2 [ht]
          simp only [dotProduct, mul_sum, mul_assoc]
      _ = ∑ i, (∑ j, t j * b j i) * u i := by
          rw [sum_comm]; simp only [sum_mul]
      _ = u ⬝ᵥ u := by simp only [hexp]; rfl
  -- the largest eigenvalue
  obtain ⟨k, -, hk⟩ := exists_max_image univ μ ⟨⟨0, hn⟩, mem_univ _⟩
  have hmuk : lam - e ≤ μ k := by
    have h1 : u ⬝ᵥ M *ᵥ u = ∑ j, μ j * t j ^ 2 := by
      have hu' : u = ∑ j, t j • b j := by funext i; simp [hexp]
      nth_rewrite 2 [hu']
      rw [mulVec_sum, dotProduct_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, heig, dotProduct_smul, dotProduct_smul, dotProduct_comm u]
      simp only [smul_eq_mul, ht]; ring
    have h2 : ∑ j, μ j * t j ^ 2 ≤ μ k := by
      calc ∑ j, μ j * t j ^ 2 ≤ ∑ j, μ k * t j ^ 2 :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk j (mem_univ _)) (sq_nonneg _)
        _ = μ k := by rw [← mul_sum, hpars, mul_one]
    have h3 := hform u u
    have h4 := hbil u u
    rw [huu, Real.sqrt_one] at h4
    rw [huu] at h3
    have h5 := neg_abs_le (u ⬝ᵥ E *ᵥ u)
    linarith
  have hmupos : 0 < μ k := hle.trans_le hmuk
  set ρ := e / (lam - e) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg he0 hle.le
  -- the component of the top eigenvector orthogonal to `u`
  have hperp : 1 - t k ^ 2 ≤ ρ ^ 2 := by
    set z : Fin n → ℝ := b k - t k • u with hz
    have hzu : z ⬝ᵥ u = 0 := by
      rw [hz, sub_dotProduct, smul_dotProduct, huu]; simp [ht]
    have hzb : z ⬝ᵥ b k = 1 - t k ^ 2 := by
      rw [hz, sub_dotProduct, smul_dotProduct, hbb, dotProduct_comm u, smul_eq_mul, sq]
    have hzz : z ⬝ᵥ z = 1 - t k ^ 2 := by
      nth_rewrite 2 [hz]
      rw [dotProduct_sub, dotProduct_smul, hzu, hzb]; simp
    have hnn : 0 ≤ 1 - t k ^ 2 := by
      rw [← hzz]; exact sum_nonneg fun i _ => mul_self_nonneg _
    have h1 := hform z (b k)
    rw [heig, dotProduct_smul, hzb, hzu, smul_eq_mul] at h1
    have h2 := hbil z (b k)
    rw [hbb, Real.sqrt_one, mul_one, hzz] at h2
    have h3 : μ k * (1 - t k ^ 2) ≤ e * √(1 - t k ^ 2) := by
      have := le_abs_self (z ⬝ᵥ E *ᵥ b k)
      linarith
    set s := √(1 - t k ^ 2) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = 1 - t k ^ 2 := Real.sq_sqrt hnn
    rw [← hss] at h3 ⊢
    refine pow_le_pow_left₀ hs0 ?_ 2
    rw [hρ, le_div_iff₀ hle]
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using he0
    · have h4 : μ k * s ≤ e := by
        refine le_of_mul_le_mul_right ?_ h0
        calc μ k * s * s = μ k * s ^ 2 := by ring
          _ ≤ e * s := h3
      nlinarith
  have hρle : ρ ≤ 1 / 99 := by
    rw [hρ, div_le_iff₀ hle]; linarith
  -- the other eigenvalues
  have hother : ∀ j, j ≠ k → |μ j| ≤ μ k / 2 := by
    intro j hj
    have h1 : t j ^ 2 ≤ ρ ^ 2 := by
      have h2 : t j ^ 2 + t k ^ 2 ≤ 1 := by
        rw [← hpars, ← sum_pair (f := fun j => t j ^ 2) hj]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
      linarith
    have h2 := hform (b j) (b j)
    rw [heig, dotProduct_smul, hbb, smul_eq_mul, mul_one] at h2
    have h3 := hbil (b j) (b j)
    rw [hbb, Real.sqrt_one, mul_one, mul_one] at h3
    have h4 : |μ j| ≤ lam * t j ^ 2 + e := by
      rw [h2]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) h3)
      rw [abs_of_nonneg]
      · simp only [ht]; ring
      · have : lam * (b j ⬝ᵥ u) * (b j ⬝ᵥ u) = lam * (b j ⬝ᵥ u) ^ 2 := by ring
        rw [this]; positivity
    have h5 : ρ ^ 2 ≤ 1 / 9801 := by nlinarith
    nlinarith
  have hodd : ∀ j, 0 ≤ μ j ^ (2 * n) := fun j => (even_two_mul n).pow_nonneg _
  have hKpos : 0 < μ k ^ (2 * n) := pow_pos hmupos _
  have h16 : (0 : ℝ) < 16 ^ n := by positivity
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  -- the ratios of the powers of the eigenvalues
  have hratio : ∀ j, j ≠ k → μ j ^ (2 * n) ≤ μ k ^ (2 * n) / 4 ^ n := by
    intro j hj
    calc μ j ^ (2 * n) = |μ j| ^ (2 * n) := ((even_two_mul n).pow_abs _).symm
      _ ≤ (μ k / 2) ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg _) (hother j hj) _
      _ = μ k ^ (2 * n) / 4 ^ n := by
          rw [div_pow]; congr 1; rw [pow_mul]; norm_num
  -- the pivot is a coordinate where the top eigenvector is not small
  have hpiv : 1 / (2 * n : ℝ) ≤ b k c ^ 2 := by
    have h1 : ∀ i, μ k ^ (2 * n) * b k i ^ 2 ≤ (M ^ (2 * n)) i i := by
      intro i
      rw [hpow]
      have := single_le_sum (f := fun j => μ j ^ (2 * n) * (b j i * b j i))
        (fun j _ => mul_nonneg (hodd j) (mul_self_nonneg _)) (mem_univ k)
      simpa only [← sq] using this
    have h2 : μ k ^ (2 * n) ≤ n * (M ^ (2 * n)) c c := by
      calc μ k ^ (2 * n) = ∑ i, μ k ^ (2 * n) * b k i ^ 2 := by
            rw [← mul_sum]
            have : ∑ i, b k i ^ 2 = 1 := by
              rw [← hbb k]; exact sum_congr rfl fun i _ => sq _
            rw [this, mul_one]
        _ ≤ ∑ _i : Fin n, (M ^ (2 * n)) c c := sum_le_sum fun i _ => (h1 i).trans (hc i)
        _ = n * (M ^ (2 * n)) c c := by simp
    have h3 : (M ^ (2 * n)) c c ≤ μ k ^ (2 * n) * (b k c ^ 2 + 1 / 4 ^ n) := by
      rw [hpow, ← add_sum_erase _ _ (mem_univ k)]
      have : ∑ j ∈ univ.erase k, μ j ^ (2 * n) * (b j c * b j c) ≤
          μ k ^ (2 * n) / 4 ^ n * 1 := by
        rw [← (hcomp c c).trans (ite_eq_left rfl), mul_sum]
        refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hratio j (ne_of_mem_erase hj))
          (mul_self_nonneg _)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
          mul_nonneg (by positivity) (mul_self_nonneg _)
      calc _ ≤ μ k ^ (2 * n) * (b k c * b k c) + μ k ^ (2 * n) / 4 ^ n * 1 := by gcongr
        _ = _ := by ring
    have h5 : 1 ≤ n * (b k c ^ 2 + 1 / 4 ^ n) := by
      refine le_of_mul_le_mul_left ?_ hKpos
      calc μ k ^ (2 * n) * 1 ≤ n * (M ^ (2 * n)) c c := by rw [mul_one]; exact h2
        _ ≤ n * (μ k ^ (2 * n) * (b k c ^ 2 + 1 / 4 ^ n)) := by gcongr
        _ = _ := by ring
    have h6 : (2 * n : ℝ) ≤ 4 ^ n := by
      have := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) n
      norm_num at this
      linarith
    have h7 : n * (1 / 4 ^ n : ℝ) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ h4]; linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbc : b k c ≠ 0 := by
    intro h0
    rw [h0] at hpiv
    have : (0 : ℝ) < 1 / (2 * n) := by positivity
    rw [zero_pow two_ne_zero] at hpiv
    linarith
  -- the sign that aligns the top eigenvector with `u`
  obtain ⟨s, hs2, hst⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * t k = |t k| := by
    rcases le_total 0 (t k) with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs2
  set a : Fin n → ℝ := fun j =>
    if j = k then 0 else μ j ^ (2 * n) / μ k ^ (2 * n) * b j c / b k c with ha
  refine ⟨s * (μ k ^ (2 * n) * b k c), mul_ne_zero hs0 (mul_ne_zero hKpos.ne' hbc), ?_⟩
  have hsplit : ∀ i, (M ^ (2 * n)) i c / (s * (μ k ^ (2 * n) * b k c)) - u i =
      (s * b k i - u i) + s * ∑ j, a j * b j i := by
    intro i
    have h1 : (M ^ (2 * n)) i c = μ k ^ (2 * n) * b k c * (b k i + ∑ j, a j * b j i) := by
      rw [hpow, ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun j => a j * b j i)
        (mem_univ k)]
      have h2 : a k = 0 := by simp [ha]
      rw [h2, zero_mul, zero_add, mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun j hj => ?_
        simp only [ha, ne_of_mem_erase hj, ite_false]
        field_simp
    have h3 : s⁻¹ = s := (eq_inv_of_mul_eq_one_left (by rw [← sq, hs2])).symm
    have hK0 := hKpos.ne'
    have h4 : μ k ^ (2 * n) * b k c * (b k i + ∑ j, a j * b j i) / (s * (μ k ^ (2 * n) * b k c)) =
        s⁻¹ * (b k i + ∑ j, a j * b j i) := by
      field_simp
    rw [h1, h4, h3]
    ring
  have hA : ∑ i, (s * b k i - u i) ^ 2 ≤ 2 * ρ ^ 2 := by
    have h1 : ∑ i, (s * b k i - u i) ^ 2 = 2 - 2 * |t k| := by
      calc ∑ i, (s * b k i - u i) ^ 2
          = s ^ 2 * (b k ⬝ᵥ b k) - 2 * (s * t k) + u ⬝ᵥ u := by
            simp only [ht, dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hs2, hbb, huu, hst]; ring
    have h2 : t k ^ 2 ≤ 1 := by
      rw [← hpars]; exact single_le_sum (fun j _ => sq_nonneg (t j)) (mem_univ k)
    have h3 : |t k| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h2
    have h4 : t k ^ 2 ≤ |t k| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (t k)]
    linarith
  have hB : ∑ i, (s * ∑ j, a j * b j i) ^ 2 ≤ 2 * n / 16 ^ n := by
    have h1 : ∑ i, (s * ∑ j, a j * b j i) ^ 2 = ∑ j, a j ^ 2 := by
      calc ∑ i, (s * ∑ j, a j * b j i) ^ 2
          = ∑ i, ∑ j, ∑ l, a j * a l * (b j i * b l i) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_pow, hs2, one_mul, sq, sum_mul_sum]
            exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
        _ = ∑ j, ∑ l, a j * a l * ∑ i, b j i * b l i := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun l _ => by rw [mul_sum]
        _ = ∑ j, a j ^ 2 := by simp [horth, sq]
    rw [h1]
    calc ∑ j, a j ^ 2 ≤ ∑ j, 2 * n / 16 ^ n * (b j c * b j c) := by
          refine sum_le_sum fun j _ => ?_
          by_cases hj : j = k
          · simp only [ha, hj, ite_true]
            rw [zero_pow two_ne_zero]
            exact mul_nonneg (by positivity) (mul_self_nonneg _)
          · simp only [ha, hj, ite_false]
            have h2 : (μ j ^ (2 * n) / μ k ^ (2 * n)) ^ 2 ≤ 1 / 16 ^ n := by
              have h3 : μ j ^ (2 * n) / μ k ^ (2 * n) ≤ 1 / 4 ^ n := by
                rw [div_le_iff₀ hKpos]; refine (hratio j hj).trans (le_of_eq (by ring))
              calc _ ≤ (1 / 4 ^ n : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (div_nonneg (hodd j) hKpos.le) h3 2
                _ = 1 / 16 ^ n := by
                    rw [div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
            have h3 : (b k c ^ 2)⁻¹ ≤ 2 * n := by
              rw [inv_le_comm₀ (by positivity) (by positivity)]
              simpa using hpiv
            calc (μ j ^ (2 * n) / μ k ^ (2 * n) * b j c / b k c) ^ 2
                = (μ j ^ (2 * n) / μ k ^ (2 * n)) ^ 2 * (b k c ^ 2)⁻¹ * (b j c * b j c) := by
                  rw [div_pow, mul_pow]; ring
              _ ≤ 1 / 16 ^ n * (2 * n) * (b j c * b j c) := by
                  have := mul_self_nonneg (b j c)
                  gcongr
              _ = _ := by ring
      _ = 2 * n / 16 ^ n := by rw [← mul_sum, (hcomp c c).trans (ite_eq_left rfl), mul_one]
  calc ∑ i, ((M ^ (2 * n)) i c / (s * (μ k ^ (2 * n) * b k c)) - u i) ^ 2
      ≤ ∑ i, (2 * (s * b k i - u i) ^ 2 + 2 * (s * ∑ j, a j * b j i) ^ 2) := by
        refine sum_le_sum fun i _ => ?_
        rw [hsplit]
        nlinarith [sq_nonneg ((s * b k i - u i) - s * ∑ j, a j * b j i)]
    _ = 2 * ∑ i, (s * b k i - u i) ^ 2 + 2 * ∑ i, (s * ∑ j, a j * b j i) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (2 * ρ ^ 2) + 2 * (2 * n / 16 ^ n) := by gcongr
    _ = _ := by ring

/-- The operator norm of `w wᵀ` is at most `|w|²`. -/
private theorem pr_norm_vecMulVec_self_le (w : Fin n → ℝ) : ‖vecMulVec w w‖ ≤ w ⬝ᵥ w := by
  have hw0 : 0 ≤ w ⬝ᵥ w := sum_nonneg fun i _ => mul_self_nonneg _
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hw0 fun y => ?_
  have h1 : toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (vecMulVec w w) y =
      (w ⬝ᵥ y.ofLp) • WithLp.toLp 2 w := by
    ext i
    simp [vecMulVec_mulVec, mul_comm]
  have h2 : |w ⬝ᵥ y.ofLp| ≤ ‖WithLp.toLp 2 w‖ * ‖y‖ := by
    have := abs_real_inner_le_norm (WithLp.toLp 2 w) y
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct_comm] using this
  rw [h1, norm_smul, Real.norm_eq_abs]
  calc |w ⬝ᵥ y.ofLp| * ‖WithLp.toLp 2 w‖
      ≤ ‖WithLp.toLp 2 w‖ * ‖y‖ * ‖WithLp.toLp 2 w‖ := by gcongr
    _ = (√(w ⬝ᵥ w)) ^ 2 * ‖y‖ := by rw [pr_norm_toLp]; ring
    _ = w ⬝ᵥ w * ‖y‖ := by rw [Real.sq_sqrt hw0]

open Classical in
/-- The errors of the spectral partition. Let `S` be the set of the vertices of degree at most `D`,
`σ` a balanced labelling, `|n (p + q) / 2 - a| ≤ 1`, and let `ε` bound the norm of the centred
adjacency matrix `(A - E A)_S` of the model with labelling `σ`. With `λ = (p - q) |S| / 2` and
`100 (ε + 2) ≤ λ`, the spectral partition is wrong, up to a global flip, on at most
`2 |Sᶜ| + 8 n (4 ((ε + 2) / (λ - (ε + 2)))² + 4 n / 16 ^ n)` vertices.

Proof: since `E A = ((p + q) / 2) 11ᵀ + ((p - q) / 2) g gᵀ - p I`, where `g` is the sign vector of
`σ`, the matrix `N / n` of the algorithm is `λ u uᵀ + E`, where `u = g_S / √|S|` and
`E = (A - E A)_S + ((p + q) / 2 - a / n) 1_S 1_Sᵀ - p I_S` has norm at most `ε + 2`. By
`pr_column_close` a multiple `x` of the pivot column is close to `u`. At most `4 |S| |x - u|²`
coordinates `i` of `S` have `|x_i - u_i| ≥ |u_i| / 2 = 1 / (2 √|S|)`, and at the others `x_i` has
the sign of `u_i`; `pr_card_topHalf_ne_le` concludes. The sign of the multiple only exchanges the
two halves. -/
theorem pr_errors_le (hn : 0 < n) (G : SimpleGraph (Fin n)) {σ : Fin n → Bool}
    (hσ : σ ∈ balancedLabellings n) (a D : ℕ) {p q ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ha : |(p + q) / 2 * n - a| ≤ 1) {S : Finset (Fin n)} (hS : ∀ i, i ∈ S ↔ #{u | G.Adj i u} ≤ D)
    (hE : ‖Matrix.of fun i j => if i ∈ S ∧ j ∈ S then (if G.Adj i j then (1 : ℝ) else 0) -
      (if i = j then 0 else if σ i = σ j then p else q) else 0‖ ≤ ε)
    (hpos : 0 < (p - q) / 2 * #S) (hlam : 100 * (ε + 2) ≤ (p - q) / 2 * #S) :
    (n : ℝ) - agreement σ (spectralPartition a D n G) ≤
      2 * #Sᶜ + 8 * n * (4 * ((ε + 2) / ((p - q) / 2 * #S - (ε + 2))) ^ 2 + 4 * n / 16 ^ n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set W := spectralMatrix a D G ^ (2 * n) with hW
  obtain ⟨c, hc⟩ := exists_isSpectralPivot hn W
  rw [spectralPartition_eq_topHalf hc]
  have hSpos : (0 : ℝ) < #S := by
    rcases (Nat.cast_nonneg (α := ℝ) #S).eq_or_lt with h | h
    · rw [← h] at hpos; simp at hpos
    · exact h
  have hSn : (#S : ℝ) ≤ n := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  set N : Matrix (Fin n) (Fin n) ℝ := (spectralMatrix a D G).map (Int.castRingHom ℝ) with hN
  have hNapp : ∀ i j, N i j = if i ∈ S ∧ j ∈ S then (if G.Adj i j then (n : ℝ) else 0) - a
      else 0 := by
    intro i j
    simp only [hN, Matrix.map_apply, spectralMatrix, hS]
    split_ifs <;> simp
  have hNpow : ∀ i j, (N ^ (2 * n)) i j = (W i j : ℝ) := by
    intro i j
    have h := map_pow (Int.castRingHom ℝ).mapMatrix (spectralMatrix a D G) (2 * n)
    have h' := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h'
    rw [hN, ← h']; rfl
  have hNherm : N.IsHermitian := by
    ext i j
    rw [conjTranspose_apply, star_trivial, hNapp, hNapp]
    simp only [G.adj_comm i j, and_comm]
  -- the planted vector, normalized
  set g : Fin n → ℝ := fun i => if σ i = true then 1 else -1 with hg
  have hg2 : ∀ i, g i ^ 2 = 1 := by intro i; simp only [hg]; split_ifs <;> norm_num
  set u : Fin n → ℝ := fun i => if i ∈ S then g i / √(#S : ℝ) else 0 with hu
  have hsq : √(#S : ℝ) ^ 2 = #S := Real.sq_sqrt hSpos.le
  have hsqpos : 0 < √(#S : ℝ) := Real.sqrt_pos.2 hSpos
  have hu1 : ∑ i, u i ^ 2 = 1 := by
    have : ∀ i, u i ^ 2 = if i ∈ S then 1 / (#S : ℝ) else 0 := by
      intro i
      simp only [hu]
      split_ifs
      · rw [div_pow, hg2, hsq]
      · simp
    simp only [this, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  -- the error matrix
  set F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i ∈ S ∧ j ∈ S then
    (if G.Adj i j then (1 : ℝ) else 0) - (if i = j then 0 else if σ i = σ j then p else q) else 0
    with hF
  set w : Fin n → ℝ := fun i => if i ∈ S then 1 else 0 with hw
  have hdecomp : N - (n * ((p - q) / 2 * #S)) • vecMulVec u u =
      (n : ℝ) • F + ((p + q) / 2 * n - a) • vecMulVec w w - (n * p) • diagonal w := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hNapp, hF,
      vecMulVec_apply, Matrix.of_apply, diagonal_apply, hu, hw, hg]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [hi, hj, and_self, ite_true]
        have hdiv : ∀ x y : ℝ, n * ((p - q) / 2 * #S) * (x / √(#S : ℝ) * (y / √(#S : ℝ))) =
            n * ((p - q) / 2) * (x * y) := by
          intro x y
          have : x / √(#S : ℝ) * (y / √(#S : ℝ)) = x * y / #S := by
            rw [div_mul_div_comm, ← sq, hsq]
          rw [this]; field_simp
        rw [hdiv]
        by_cases hij : i = j
        · subst hij
          cases h : σ i <;> simp <;> ring
        · cases h : σ i <;> cases h' : σ j <;> by_cases hadj : G.Adj i j <;>
            simp [hij, hadj] <;> ring
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [hj, hij]
    · simp [hi]
  have hww : w ⬝ᵥ w ≤ n := by
    simp only [hw, dotProduct, mul_ite, mul_one, mul_zero]
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = n := by simp
  have hwn : ‖w‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp only [hw]
    split_ifs <;> simp
  have hnorm : ‖N - (n * ((p - q) / 2 * #S)) • vecMulVec u u‖ ≤ n * (ε + 2) := by
    rw [hdecomp]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_smul, norm_smul, norm_smul, l2_opNorm_diagonal, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hnR.le, abs_of_nonneg (mul_nonneg hnR.le hp.1)]
    have h1 : |(p + q) / 2 * n - a| * ‖vecMulVec w w‖ ≤ 1 * n :=
      mul_le_mul ha ((pr_norm_vecMulVec_self_le w).trans hww) (norm_nonneg _) zero_le_one
    have h2 : n * p * ‖w‖ ≤ n * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp.2 hnR.le) hwn (norm_nonneg _) (by positivity)
    have h3 : (n : ℝ) * ‖F‖ ≤ n * ε := mul_le_mul_of_nonneg_left hE hnR.le
    linarith
  obtain ⟨κ, hκ0, hκ⟩ := pr_column_close hn hNherm hu1 (c := c) (mul_pos hnR hpos) hnorm
    (by nlinarith) (fun i => by rw [hNpow, hNpow]; exact_mod_cast hc.1 i)
  have hratio : n * (ε + 2) / (n * ((p - q) / 2 * #S) - n * (ε + 2)) =
      (ε + 2) / ((p - q) / 2 * #S - (ε + 2)) := by
    rw [← mul_sub, mul_div_mul_left _ _ hnR.ne']
  rw [hratio] at hκ
  simp only [hNpow] at hκ
  set R := 4 * ((ε + 2) / ((p - q) / 2 * #S - (ε + 2))) ^ 2 + 4 * n / 16 ^ n with hR
  -- the vertices where the column is far from the planted vector
  set B₁ : Finset (Fin n) := {i ∈ S | 1 / (4 * #S : ℝ) ≤ ((W i c : ℝ) / κ - u i) ^ 2} with hB₁
  have hB₁card : (#B₁ : ℝ) ≤ 4 * n * R := by
    have h1 : (#B₁ : ℝ) * (1 / (4 * #S)) ≤ R := by
      refine le_trans ?_ hκ
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun i hi => (mem_filter.1 hi).2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h1
    have hR0 : 0 ≤ R := le_trans (sum_nonneg fun i _ => sq_nonneg _) hκ
    nlinarith
  have hgood : ∀ i ∉ Sᶜ ∪ B₁, 0 < g i * ((W i c : ℝ) / κ) := by
    intro i hi
    simp only [mem_union, mem_compl, not_or, not_not, hB₁, mem_filter, not_and, not_le] at hi
    have h1 := hi.2 hi.1
    simp only [hu, hi.1, ite_true] at h1
    set y := (W i c : ℝ) / κ with hy
    have h2 : 1 / (4 * #S : ℝ) = (1 / (2 * √(#S : ℝ))) ^ 2 := by
      rw [div_pow, mul_pow, hsq]; norm_num
    rw [h2] at h1
    have h3 := abs_lt_of_sq_lt_sq h1 (by positivity)
    have h4 : g i * y = (g i * (y - g i / √(#S : ℝ))) + 1 / √(#S : ℝ) := by
      have : g i * (g i / √(#S : ℝ)) = 1 / √(#S : ℝ) := by rw [← mul_div_assoc, ← sq, hg2]
      rw [mul_sub, this]; ring
    have h5 : |g i| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hg2, one_pow]
    have h6 : |g i * (y - g i / √(#S : ℝ))| < 1 / (2 * √(#S : ℝ)) := by
      rw [abs_mul, h5, one_mul]; exact h3
    have h7 := neg_abs_le (g i * (y - g i / √(#S : ℝ)))
    have h8 : 1 / (2 * √(#S : ℝ)) < 1 / √(#S : ℝ) := by
      apply one_div_lt_one_div_of_lt hsqpos; linarith
    rw [h4]; linarith
  have hBcard : (#(Sᶜ ∪ B₁) : ℝ) ≤ #Sᶜ + 4 * n * R := by
    have : (#(Sᶜ ∪ B₁) : ℝ) ≤ #Sᶜ + #B₁ := by exact_mod_cast card_union_le _ _
    linarith
  set x : Fin n → ℤ := fun v => W v c with hx
  have htotal : #{v | topHalf x v = σ v} + #{v | topHalf x v ≠ σ v} = n := by
    rw [card_filter_add_card_filter_not]; simp
  -- errors up to the global flip
  have hfin : (n : ℝ) - agreement σ (topHalf x) ≤ 2 * #(Sᶜ ∪ B₁) := by
    rcases lt_or_gt_of_ne hκ0 with hκneg | hκpos
    · have hbal : (fun v => !σ v) ∈ balancedLabellings n := by
        simp only [balancedLabellings, mem_filter, mem_univ, true_and] at hσ ⊢
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun v => σ v = true)
        simp only [card_univ, Fintype.card_fin, Bool.not_eq_true, Bool.not_eq_true'] at this ⊢
        omega
      have h1 := pr_card_topHalf_ne_le (x := x) hbal (B := Sᶜ ∪ B₁) ?_ ?_
      · have h2 : #{v | topHalf x v ≠ !σ v} = #{v | topHalf x v = σ v} := by
          congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
          cases topHalf x v <;> cases σ v <;> simp
        rw [h2] at h1
        have h3 : n ≤ agreement σ (topHalf x) + 2 * #(Sᶜ ∪ B₁) := by
          have : #{v | topHalf x v ≠ σ v} ≤ agreement σ (topHalf x) := le_max_right _ _
          omega
        have : (n : ℝ) ≤ agreement σ (topHalf x) + 2 * #(Sᶜ ∪ B₁) := by exact_mod_cast h3
        linarith
      · intro i hi hσi
        have h2 := hgood i hi
        simp only [Bool.not_eq_true'] at hσi
        simp only [hg, hσi, Bool.false_eq_true, ite_false] at h2
        have h3 : (W i c : ℝ) / κ < 0 := by linarith
        have : (0 : ℝ) < W i c := by
          rcases div_neg_iff.1 h3 with h | h
          · exact h.1
          · exact absurd h.2 (not_lt.2 hκneg.le)
        exact_mod_cast this
      · intro i hi hσi
        have h2 := hgood i hi
        simp only [Bool.not_eq_false'] at hσi
        simp only [hg, hσi, ite_true, one_mul] at h2
        have : (W i c : ℝ) < 0 := by
          rcases div_pos_iff.1 h2 with h | h
          · exact absurd h.2 (not_lt.2 hκneg.le)
          · exact h.1
        exact_mod_cast this
    · have h1 := pr_card_topHalf_ne_le (x := x) hσ (B := Sᶜ ∪ B₁) ?_ ?_
      · have h3 : n ≤ agreement σ (topHalf x) + 2 * #(Sᶜ ∪ B₁) := by
          have : #{v | topHalf x v = σ v} ≤ agreement σ (topHalf x) := le_max_left _ _
          omega
        have : (n : ℝ) ≤ agreement σ (topHalf x) + 2 * #(Sᶜ ∪ B₁) := by exact_mod_cast h3
        linarith
      · intro i hi hσi
        have h2 := hgood i hi
        simp only [hg, hσi, ite_true, one_mul] at h2
        have : (0 : ℝ) < W i c := by
          rcases div_pos_iff.1 h2 with h | h
          · exact h.1
          · exact absurd h.2 (not_lt.2 hκpos.le)
        exact_mod_cast this
      · intro i hi hσi
        have h2 := hgood i hi
        simp only [hg, hσi, Bool.false_eq_true, ite_false] at h2
        have h3 : (W i c : ℝ) / κ < 0 := by linarith
        have : (W i c : ℝ) < 0 := by
          rcases div_neg_iff.1 h3 with h | h
          · exact absurd h.2 (not_lt.2 hκpos.le)
          · exact h.1
        exact_mod_cast this
  calc (n : ℝ) - agreement σ (topHalf x) ≤ 2 * #(Sᶜ ∪ B₁) := hfin
    _ ≤ 2 * (#Sᶜ + 4 * n * R) := by linarith
    _ = _ := by ring

end Abbe2016
