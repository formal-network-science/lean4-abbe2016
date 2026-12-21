module

public import Abbe2016.PolynomialTime.Defs
public import Abbe2016.FullRecovery.SpectralPartition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # The trimmed spectral partition runs in polynomial time

The algorithm `spectralPartition` on lists: a graph is given by the rows of its adjacency matrix, an
integer matrix by the list of its rows, with the entries in signed binary (`pt_encMat`).

- `pt_matrix` computes the matrix `N` (`spectralMatrix`) from the rows;
- `pt_power` computes a power by repeated multiplication. An entry of `N ^ k` has absolute value at
  most `(n b + 1) ^ k`, where `b` is the sum of the absolute values of the entries of `N`, so it has
  polynomially many digits (`pt_power_polyTime`);
- `pt_isPivot` and `pt_topHalf` compare integers to find the pivot and to round its column, and
  `pt_partition` puts the steps together.

`pt_partition_graphRows` identifies the values with those of `spectralPartition`, and
`spectralPartition_polyTime` is the conclusion. -/

@[expose] public section

namespace Abbe2016

open Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset

/-! ### Matrices as lists of rows -/

/-- The entry of a list of rows of truth values, `false` outside. -/
def pt_adj (A : List (List Bool)) (i j : ℕ) : Bool := (A.getD i []).getD j false

/-- The entry of a list of rows of integers, `0` outside. -/
def pt_ent (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

/-- The rows of the `n × n` matrix with the entries `f i j`. -/
def pt_tab {α : Type} (n : ℕ) (f : ℕ → ℕ → α) : List (List α) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- The sum of the first `n` values of `f`. -/
def pt_sum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

/-- The number of `i < n` with `p i`. -/
def pt_count (n : ℕ) (p : ℕ → Bool) : ℕ := (List.range n).countP p

theorem pt_getD_map_range {α : Type} {n i : ℕ} (hi : i < n) (f : ℕ → α) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem pt_ent_tab {n i j : ℕ} (hi : i < n) (hj : j < n) (f : ℕ → ℕ → ℤ) :
    pt_ent (pt_tab n f) i j = f i j := by
  rw [pt_ent, pt_tab, pt_getD_map_range hi, pt_getD_map_range hj]

theorem pt_sum_eq (n : ℕ) (f : ℕ → ℤ) : pt_sum n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f n, pt_sum]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

theorem pt_count_eq {n : ℕ} {p : ℕ → Bool} {P : Fin n → Prop} [DecidablePred P]
    (h : ∀ i : Fin n, p i = true ↔ P i) : pt_count n p = #{i | P i} := by
  rw [← filter_congr fun i _ => h i, card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if p i = true then 1 else 0) n, pt_count]
  clear! P
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, sum_range_succ]
    simp [List.countP_cons]

theorem pt_length_graphRows {n : ℕ} (G : SimpleGraph (Fin n)) : (graphRows G).length = n := by
  simp [graphRows]

open Classical in
theorem pt_adj_graphRows {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pt_adj (graphRows G) i j = decide (G.Adj i j) := by
  simp [pt_adj, graphRows, List.getD_eq_getElem?_getD]

/-- The rows of a table of truth values are those of a graph with these adjacencies. -/
theorem pt_tab_eq_graphRows {n : ℕ} {f : ℕ → ℕ → Bool} {G : SimpleGraph (Fin n)}
    (h : ∀ i j : Fin n, f i j = true ↔ G.Adj i j) : pt_tab n f = graphRows G := by
  classical
  rw [pt_tab, graphRows, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, Bool.eq_iff_iff, h, decide_eq_true_eq]

/-- A labelling as a list, from its values on the numbers below `n`. -/
theorem pt_map_range_eq_ofFn {n : ℕ} {f : ℕ → Bool} {g : Fin n → Bool}
    (h : ∀ i : Fin n, f i = g i) : (List.range n).map f = List.ofFn g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  exact List.map_congr_left fun i _ => h i

/-! ### The algorithm on lists -/

/-- The degree of the vertex `i`. -/
def pt_degree (A : List (List Bool)) (i : ℕ) : ℕ := pt_count A.length (pt_adj A i)

/-- The rows of the matrix `spectralMatrix`. -/
def pt_matrix (a D : ℕ) (A : List (List Bool)) : List (List ℤ) :=
  pt_tab A.length fun i j => if pt_degree A i ≤ D ∧ pt_degree A j ≤ D
    then (if pt_adj A i j then (A.length : ℤ) else 0) - a else 0

/-- The product of two `n × n` matrices. -/
def pt_mul (n : ℕ) (M N : List (List ℤ)) : List (List ℤ) :=
  pt_tab n fun i j => pt_sum n fun r => pt_ent M i r * pt_ent N r j

/-- The power `N ^ k` of an `n × n` matrix, by `k` multiplications by `N`. -/
def pt_power (n : ℕ) (N : List (List ℤ)) (k : ℕ) : List (List ℤ) :=
  (fun M => pt_mul n M N)^[k] (pt_tab n fun i j => if i = j then 1 else 0)

/-- The test for the pivot, `IsSpectralPivot`. -/
def pt_isPivot (n : ℕ) (W : List (List ℤ)) (c : ℕ) : Bool :=
  (List.range n).all fun i => decide (pt_ent W i i ≤ pt_ent W c c) &&
    (decide (c ≤ i) || decide (pt_ent W i i < pt_ent W c c))

/-- The rounding `topHalf` of the column `c`. -/
def pt_topHalf (n : ℕ) (W : List (List ℤ)) (c v : ℕ) : Bool :=
  decide (pt_count n (fun u => decide (pt_ent W v c < pt_ent W u c) ||
    (decide (pt_ent W u c = pt_ent W v c) && decide (u < v))) < n / 2)

/-- The rounding of the column of the pivot of `W`, as a list. -/
def pt_round (n : ℕ) (W : List (List ℤ)) : List Bool :=
  (List.range n).map fun v => (List.range n).any fun c => pt_isPivot n W c && pt_topHalf n W c v

/-- The trimmed spectral partition, on the rows of the adjacency matrix. -/
def pt_partition (a D : ℕ) (A : List (List Bool)) : List Bool :=
  pt_round A.length (pt_power A.length (pt_matrix a D A) (2 * A.length))

/-! ### The values -/

section Values

variable {n : ℕ}

theorem pt_ent_matrix (a D : ℕ) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pt_ent (pt_matrix a D (graphRows G)) i j = spectralMatrix a D G i j := by
  classical
  have hdeg : ∀ i : Fin n, pt_degree (graphRows G) i = #{u | G.Adj i u} := fun i => by
    rw [pt_degree, pt_length_graphRows]
    exact pt_count_eq fun u => by rw [pt_adj_graphRows, decide_eq_true_eq]
  rw [pt_matrix, pt_length_graphRows, pt_ent_tab i.2 j.2, hdeg, hdeg, pt_adj_graphRows,
    spectralMatrix]
  simp only [decide_eq_true_eq]

theorem pt_ent_power {N : List (List ℤ)} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j : Fin n, pt_ent N i j = M i j) (k : ℕ) (i j : Fin n) :
    pt_ent (pt_power n N k) i j = (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pt_power, Function.iterate_zero_apply, pt_ent_tab i.2 j.2, pow_zero, Matrix.one_apply]
    simp only [Fin.ext_iff]
  | succ k ih =>
    rw [pt_power, Function.iterate_succ_apply', ← pt_power, pt_mul, pt_ent_tab i.2 j.2, pt_sum_eq,
      pow_succ, Matrix.mul_apply]
    exact sum_congr rfl fun r _ => by rw [ih, h]

theorem pt_isPivot_iff {L : List (List ℤ)} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j : Fin n, pt_ent L i j = W i j) (c : Fin n) :
    pt_isPivot n L c = true ↔ IsSpectralPivot W c := by
  simp only [pt_isPivot, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, IsSpectralPivot]
  constructor
  · intro H
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [← h, ← h]
      exact (H i i.2).1
    · rw [← h, ← h]
      exact (H i i.2).2.resolve_left (not_le.2 hi)
  · intro H i hi
    have h1 := H.1 ⟨i, hi⟩
    have h2 := H.2 ⟨i, hi⟩
    rw [← h, ← h] at h1 h2
    exact ⟨h1, (le_or_gt (c : ℕ) i).imp id h2⟩

theorem pt_topHalf_eq {L : List (List ℤ)} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j : Fin n, pt_ent L i j = W i j) (c v : Fin n) :
    pt_topHalf n L c v = topHalf (fun u => W u c) v := by
  rw [pt_topHalf, topHalf, pt_count_eq (P := fun u => W v c < W u c ∨ W u c = W v c ∧ u < v)]
  intro u
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h, Fin.val_fin_lt]

/-- On the rows of a graph, the algorithm returns the values of `spectralPartition`. -/
theorem pt_partition_graphRows (a D : ℕ) (G : SimpleGraph (Fin n)) :
    pt_partition a D (graphRows G) = List.ofFn (spectralPartition a D n G) := by
  rw [pt_partition, pt_length_graphRows, pt_round]
  have h := pt_ent_power (pt_ent_matrix a D G) (2 * n)
  refine pt_map_range_eq_ofFn fun v => ?_
  rw [spectralPartition, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, H⟩
    rw [Bool.and_eq_true] at H
    refine ⟨⟨c, List.mem_range.1 hc⟩, (pt_isPivot_iff h _).1 H.1, ?_⟩
    rw [← pt_topHalf_eq h]
    exact H.2
  · rintro ⟨c, hc, H⟩
    refine ⟨c, List.mem_range.2 c.2, ?_⟩
    rw [Bool.and_eq_true, pt_isPivot_iff h, pt_topHalf_eq h]
    exact ⟨hc, H⟩

end Values

/-! ### Polynomial time: the operations -/

/-- The encoding of an integer matrix by the list of its rows, with the entries in signed binary. -/
abbrev pt_encMat : List (List ℤ) ↪ List Bool := encList (encList encIntBin)

section Operations

variable {γ β : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}

@[fun_prop]
theorem pt_adj_polyTime {A : γ → List (List Bool)} {i j : γ → ℕ}
    (hA : ComputableInPolyTime A encIn encRows) (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => pt_adj (A x) (i x) (j x)) encIn encBool := by
  unfold pt_adj
  exact listGetDWithInput (listGetDWithInput hA hi []) hj false

@[fun_prop]
theorem pt_ent_polyTime {M : γ → List (List ℤ)} {i j : γ → ℕ}
    (hM : ComputableInPolyTime M encIn pt_encMat) (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => pt_ent (M x) (i x) (j x)) encIn encIntBin := by
  unfold pt_ent
  exact listGetDWithInput (listGetDWithInput hM hi []) hj 0

@[fun_prop]
theorem pt_tab_polyTime {n : γ → ℕ} {f : γ → ℕ → ℕ → β}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => f p.1.1 p.1.2 p.2)
      (encProd (encProd encIn encUnary) encUnary) encB) :
    ComputableInPolyTime (fun x => pt_tab (n x) (f x)) encIn (encList (encList encB)) := by
  unfold pt_tab
  refine mapWithInput (f := fun x i => (List.range (n x)).map fun j => f x i j)
    (ComputableInPolyTime.range.comp hn) ?_
  exact mapWithInput (f := fun (p : γ × ℕ) j => f p.1 p.2 j)
    (ComputableInPolyTime.range.comp (hn.comp (fst encIn encUnary))) hf

@[fun_prop]
theorem pt_sum_polyTime {n : γ → ℕ} {f : γ → ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encProd encIn encUnary) encIntBin) :
    ComputableInPolyTime (fun x => pt_sum (n x) (f x)) encIn encIntBin := by
  unfold pt_sum
  exact intBin_sum.comp (mapWithInput (ComputableInPolyTime.range.comp hn) hf)

@[fun_prop]
theorem pt_count_polyTime {n : γ → ℕ} {p : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encProd encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => pt_count (n x) (p x)) encIn encUnary := by
  unfold pt_count
  exact countPWithInput (ComputableInPolyTime.range.comp hn) hp

end Operations

/-! ### Polynomial time: the power -/

section Power

/-- The sum of the absolute values of the entries. -/
def pt_absSum (A : List (List ℤ)) : ℕ := (A.map fun r => (r.map Int.natAbs).sum).sum

theorem pt_absSum_polyTime : ComputableInPolyTime pt_absSum pt_encMat encNat :=
  binary_sum.comp (map (binary_sum.comp (map intBin_natAbs)))

theorem pt_natAbs_ent_le (A : List (List ℤ)) (i j : ℕ) :
    (pt_ent A i j).natAbs ≤ pt_absSum A := by
  rw [pt_ent]
  by_cases hi : i < A.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < A[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))).trans
        (List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun r : List ℤ => (r.map Int.natAbs).sum) (List.getElem_mem hi)))
    · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
      simp
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    simp

/-- The rows of an `n × n` matrix with entries of absolute value at most `μ`: at most `n` rows, each
of length at most `n`. -/
def pt_Bounded (n μ : ℕ) (M : List (List ℤ)) : Prop :=
  M.length ≤ n ∧ ∀ r ∈ M, r.length ≤ n ∧ ∀ v ∈ r, v.natAbs ≤ μ

theorem pt_bounded_tab {n μ : ℕ} {f : ℕ → ℕ → ℤ} (h : ∀ i j, (f i j).natAbs ≤ μ) :
    pt_Bounded n μ (pt_tab n f) := by
  refine ⟨by simp [pt_tab], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun v hv => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
  exact h i j

theorem pt_Bounded.natAbs_ent_le {n μ : ℕ} {M : List (List ℤ)} (h : pt_Bounded n μ M) (i j : ℕ) :
    (pt_ent M i j).natAbs ≤ μ := by
  rw [pt_ent]
  by_cases hi : i < M.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < M[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (h.2 _ (List.getElem_mem hi)).2 _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
      simp
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    simp

/-- A multiplication by `N` multiplies the bound on the entries by at most `n b + 1`, where `b` is
the sum of the absolute values of the entries of `N`. -/
theorem pt_Bounded.mul {n μ : ℕ} {M : List (List ℤ)} (N : List (List ℤ)) (h : pt_Bounded n μ M) :
    pt_Bounded n (μ * (n * pt_absSum N + 1)) (pt_mul n M N) := by
  refine pt_bounded_tab fun i j => ?_
  rw [pt_sum_eq]
  refine (Int.natAbs_sum_le _ _).trans
    ((sum_le_card_nsmul _ _ (μ * pt_absSum N) fun r _ => ?_).trans ?_)
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (h.natAbs_ent_le i r) (pt_natAbs_ent_le N r j)
  · rw [card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith

/-- The length of the code of a matrix with bounded entries. -/
theorem pt_Bounded.length_enc_le {n μ : ℕ} {M : List (List ℤ)} (h : pt_Bounded n μ M) :
    (pt_encMat M).length ≤ n * (2 * (n * (2 * (μ.size + 1) + 1)) + 1) :=
  length_encList_le_mul _ h.1 fun r hr => length_encList_le_mul _ (h.2 r hr).1 fun v hv => by
    rw [length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le_size ((h.2 r hr).2 v hv)) 1

theorem pt_mul_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List (List ℤ) => pt_mul p.1.1 p.2 p.1.2)
      (encProd (encProd encUnary pt_encMat) pt_encMat) pt_encMat := by
  unfold pt_mul
  fun_prop

/-- **The powers of an integer matrix are computed in polynomial time**, for the entries in signed
binary and the exponent in unary. -/
theorem pt_power_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ => pt_power p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary pt_encMat) encUnary) pt_encMat := by
  set enc := encProd (encProd encUnary pt_encMat) encUnary with henc
  have hpar : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ => p.1) enc
      (encProd encUnary pt_encMat) := fst _ _
  have hk : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ => p.2) enc encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ => p.1.1) enc encUnary :=
    (fst _ _).comp hpar
  have hN : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ => p.1.2) enc pt_encMat :=
    (snd _ _).comp hpar
  -- the bound on the entries in all steps
  have hbig : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ =>
      (p.1.1 * pt_absSum p.1.2 + 1) ^ p.2) enc encNat :=
    binary_pow' (binary_add' (binary_mul' (unary_to_binary.comp hn) (pt_absSum_polyTime.comp hN))
      (const 1)) hk
  have hsize : PolyBounded (fun p => (enc p).length)
      fun p => ((p.1.1 * pt_absSum p.1.2 + 1) ^ p.2).size := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hbig.polyBounded_length
  have hnb : PolyBounded (fun p => (enc p).length) fun p => p.1.1 := hn.polyBounded
  have c := fun m : ℕ => PolyBounded.const (size := fun p => (enc p).length) m
  refine (iterateWith_spec (step := fun p M => pt_mul p.1 M p.2)
    (init := fun p => pt_tab p.1.1 fun i j => if i = j then 1 else 0) hpar hk ?_ pt_mul_polyTime
    (fun p i M => pt_Bounded p.1.1 ((p.1.1 * pt_absSum p.1.2 + 1) ^ i) M) (fun p => ?_)
    (fun p i M _ h => ?_) (hnb.mul (((c 2).mul (hnb.mul (((c 2).mul (hsize.add (c 1))).add
      (c 1)))).add (c 1))) (fun p i M hi h => ?_)).1
  · fun_prop
  · refine pt_bounded_tab fun i j => ?_
    split_ifs <;> simp
  · rw [pow_succ]
    exact h.mul p.1.2
  · refine pt_Bounded.length_enc_le ⟨h.1, fun r hr => ⟨(h.2 r hr).1, fun v hv =>
      ((h.2 r hr).2 v hv).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hi)⟩⟩

end Power

/-! ### Polynomial time: the algorithm -/

theorem pt_degree_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => pt_degree p.1 p.2)
      (encProd encRows encUnary) encUnary := by
  unfold pt_degree
  fun_prop

theorem pt_matrix_polyTime (a D : ℕ) :
    ComputableInPolyTime (pt_matrix a D) encRows pt_encMat := by
  have h1 := pt_degree_polyTime
  unfold pt_matrix
  fun_prop

theorem pt_isPivot_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × ℕ => pt_isPivot p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary pt_encMat) encUnary) encBool := by
  unfold pt_isPivot
  fun_prop

theorem pt_topHalf_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ =>
        pt_topHalf p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary pt_encMat) encUnary) encUnary) encBool := by
  unfold pt_topHalf
  fun_prop

theorem pt_round_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => pt_round p.1 p.2)
      (encProd encUnary pt_encMat) encLabels := by
  have h1 : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ =>
      pt_isPivot p.1.1.1 p.1.1.2 p.2)
      (encProd (encProd (encProd encUnary pt_encMat) encUnary) encUnary) encBool :=
    pt_isPivot_polyTime.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
  have h2 : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × ℕ) × ℕ =>
      pt_topHalf p.1.1.1 p.1.1.2 p.2 p.1.2)
      (encProd (encProd (encProd encUnary pt_encMat) encUnary) encUnary) encBool :=
    pt_topHalf_polyTime.comp ((((fst _ _).comp (fst _ _)).prod (snd _ _)).prod
      ((snd _ _).comp (fst _ _)))
  unfold pt_round
  fun_prop

/-- The algorithm on lists runs in polynomial time. -/
theorem pt_partition_polyTime (a D : ℕ) :
    ComputableInPolyTime (pt_partition a D) encRows encLabels := by
  have hn : ComputableInPolyTime (fun A : List (List Bool) => A.length) encRows encUnary :=
    length_list _
  exact pt_round_polyTime.comp (hn.prod (pt_power_polyTime.comp
    ((hn.prod (pt_matrix_polyTime a D)).prod (unary_mul' (const 2) hn))))

/-- The trimmed spectral partition is computed in polynomial time. -/
theorem spectralPartition_polyTime (a D : ℕ) :
    PolyTimeEstimator (fun n G => spectralPartition a D n G) :=
  ⟨pt_partition a D, polyTime_iff.2 (pt_partition_polyTime a D),
    fun _ G => pt_partition_graphRows a D G⟩

end Abbe2016
