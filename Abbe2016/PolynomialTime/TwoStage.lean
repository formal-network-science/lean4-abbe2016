module

public import Abbe2016.PolynomialTime.SpectralPartition
public import Abbe2016.FullRecovery.PartialRecovery
public import Abbe2016.FullRecovery.Theorem4
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Section VII-B: the two-stage algorithm runs in polynomial time

Section VII-B constructs an efficient algorithm for exact recovery from an efficient partial
recovery, followed by local improvements. `pt_twoStage` proves its efficiency from that of the
partial recovery: the algorithm splits the graph entry by entry, runs the partial recovery on one
part, and counts for each vertex its neighbours in the two communities in the other part
(`pt_flips`, `pt_improve`).

With the trimmed spectral partition (`spectralPartition_polyTime`) as the partial recovery, the
algorithm is computed in polynomial time from the graph `G` and the graph `H₁` that it has drawn
(`twoStageAlgorithm_polyTime`, `partialRecovery_polyTime`). `theorem4_polyTime` is Theorem 4 with
the efficiency of the algorithm, for every efficient partial recovery. -/

@[expose] public section

namespace Abbe2016

open Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Filter Topology Real

/-! ### The algorithm on lists -/

/-- The label of the vertex `i`, `false` outside. -/
def pt_label (s : List Bool) (i : ℕ) : Bool := s.getD i false

/-- The rows of `G ⊓ H`. -/
def pt_inter (A B : List (List Bool)) : List (List Bool) :=
  pt_tab A.length fun i j => pt_adj A i j && pt_adj B i j

/-- The rows of `G \ H`. -/
def pt_diff (A B : List (List Bool)) : List (List Bool) :=
  pt_tab A.length fun i j => pt_adj A i j && !pt_adj B i j

/-- The test for membership of `v` in `flippedVertices`. -/
def pt_flips (A : List (List Bool)) (s : List Bool) (v : ℕ) : Bool :=
  decide (pt_count A.length (fun u => pt_adj A v u && !(pt_label s u ^^ pt_label s v)) <
    pt_count A.length (fun u => pt_adj A v u && (pt_label s u ^^ pt_label s v)))

/-- The local improvement `localImprovement`. -/
def pt_improve (A : List (List Bool)) (s : List Bool) : List Bool :=
  if pt_count A.length (fun v => pt_flips A s v && pt_label s v) =
      pt_count A.length (fun v => pt_flips A s v && !pt_label s v)
  then (List.range A.length).map fun v => if pt_flips A s v then !pt_label s v else pt_label s v
  else (List.range A.length).map fun v => pt_label s v

/-! ### The values -/

section Values

variable {n : ℕ}

theorem pt_label_ofFn (σ : Fin n → Bool) (i : Fin n) : pt_label (List.ofFn σ) i = σ i := by
  simp [pt_label, List.getD_eq_getElem?_getD]

theorem pt_inter_graphRows (G H : SimpleGraph (Fin n)) :
    pt_inter (graphRows G) (graphRows H) = graphRows (G ⊓ H) := by
  classical
  rw [pt_inter, pt_length_graphRows]
  refine pt_tab_eq_graphRows fun i j => ?_
  rw [pt_adj_graphRows, pt_adj_graphRows, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    SimpleGraph.inf_adj]

theorem pt_diff_graphRows (G H : SimpleGraph (Fin n)) :
    pt_diff (graphRows G) (graphRows H) = graphRows (G \ H) := by
  classical
  rw [pt_diff, pt_length_graphRows]
  refine pt_tab_eq_graphRows fun i j => ?_
  rw [pt_adj_graphRows, pt_adj_graphRows, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, SimpleGraph.sdiff_adj]

theorem pt_flips_graphRows (G : SimpleGraph (Fin n)) (σ : Fin n → Bool) (v : Fin n) :
    pt_flips (graphRows G) (List.ofFn σ) v = true ↔ v ∈ flippedVertices G σ := by
  classical
  have h1 : pt_count n (fun u => pt_adj (graphRows G) v u &&
      !(pt_label (List.ofFn σ) u ^^ pt_label (List.ofFn σ) v)) = #{u | G.Adj v u ∧ σ u = σ v} :=
    pt_count_eq fun u => by
      rw [pt_adj_graphRows, pt_label_ofFn, pt_label_ofFn]
      simp
  have h2 : pt_count n (fun u => pt_adj (graphRows G) v u &&
      (pt_label (List.ofFn σ) u ^^ pt_label (List.ofFn σ) v)) = #{u | G.Adj v u ∧ σ u ≠ σ v} :=
    pt_count_eq fun u => by
      rw [pt_adj_graphRows, pt_label_ofFn, pt_label_ofFn]
      simp
  rw [pt_flips, pt_length_graphRows, h1, h2, decide_eq_true_eq, flippedVertices, mem_filter]
  simp only [mem_univ, true_and]

/-- On the rows of a graph and the values of a labelling, `pt_improve` is the local improvement. -/
theorem pt_improve_graphRows (G : SimpleGraph (Fin n)) (σ : Fin n → Bool) :
    pt_improve (graphRows G) (List.ofFn σ) = List.ofFn (localImprovement G σ) := by
  classical
  have h1 : pt_count n (fun v => pt_flips (graphRows G) (List.ofFn σ) v &&
      pt_label (List.ofFn σ) v) = #{v ∈ flippedVertices G σ | σ v = true} := by
    rw [pt_count_eq (P := fun v => v ∈ flippedVertices G σ ∧ σ v = true) fun v => by
      rw [Bool.and_eq_true, pt_flips_graphRows, pt_label_ofFn]]
    congr 1
    ext v
    simp
  have h2 : pt_count n (fun v => pt_flips (graphRows G) (List.ofFn σ) v &&
      !pt_label (List.ofFn σ) v) = #{v ∈ flippedVertices G σ | σ v = false} := by
    rw [pt_count_eq (P := fun v => v ∈ flippedVertices G σ ∧ σ v = false) fun v => by
      rw [Bool.and_eq_true, pt_flips_graphRows, pt_label_ofFn, Bool.not_eq_true']]
    congr 1
    ext v
    simp
  rw [pt_improve, pt_length_graphRows, h1, h2, localImprovement]
  split_ifs
  · refine pt_map_range_eq_ofFn fun v => ?_
    simp only [pt_flips_graphRows, pt_label_ofFn]
  · exact pt_map_range_eq_ofFn fun v => pt_label_ofFn σ v

end Values

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem pt_label_polyTime {s : γ → List Bool} {i : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encLabels) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => pt_label (s x) (i x)) encIn encBool := by
  unfold pt_label
  exact listGetDWithInput hs hi false

theorem pt_inter_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) => pt_inter p.1 p.2)
      (encProd encRows encRows) encRows := by
  unfold pt_inter
  fun_prop

theorem pt_diff_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) => pt_diff p.1 p.2)
      (encProd encRows encRows) encRows := by
  unfold pt_diff
  fun_prop

@[fun_prop]
theorem pt_flips_polyTime {A : γ → List (List Bool)} {s : γ → List Bool} {v : γ → ℕ}
    (hA : ComputableInPolyTime A encIn encRows) (hs : ComputableInPolyTime s encIn encLabels)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => pt_flips (A x) (s x) (v x)) encIn encBool := by
  have h : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ =>
      pt_flips p.1.1 p.1.2 p.2) (encProd (encProd encRows encLabels) encUnary) encBool := by
    unfold pt_flips
    fun_prop
  exact h.comp ((hA.prod hs).prod hv)

theorem pt_improve_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => pt_improve p.1 p.2)
      (encProd encRows encLabels) encLabels := by
  unfold pt_improve
  fun_prop

end PolyTime

/-- **The algorithm of Section VII-B is efficient when its partial recovery is**: with a partial
recovery procedure computed in polynomial time, the two-stage algorithm is computed in polynomial
time from the observed graph `G` and the graph `H₁` that it has drawn. -/
theorem pt_twoStage {PR : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool}
    (h : PolyTimeEstimator PR) :
    PolyTimeEstimatorWith (fun n G H₁ => twoStageAlgorithm (PR n) G H₁) := by
  obtain ⟨f, hf, hval⟩ := h
  refine ⟨fun p => pt_improve (pt_diff p.1 p.2) (f (pt_inter p.1 p.2)),
    polyTime_iff.2 (pt_improve_polyTime.comp
      (pt_diff_polyTime.prod ((polyTime_iff.1 hf).comp pt_inter_polyTime))), fun n G H => ?_⟩
  simp only [pt_diff_graphRows, pt_inter_graphRows, hval, pt_improve_graphRows, twoStageAlgorithm]

/-- The algorithm of Section VII-B, with the trimmed spectral partition, is computed in polynomial
time from the observed graph `G` and the graph `H₁` that it has drawn. -/
theorem twoStageAlgorithm_polyTime (a D : ℕ) :
    PolyTimeEstimatorWith (fun n G H₁ => twoStageAlgorithm (spectralPartition a D n) G H₁) :=
  pt_twoStage (spectralPartition_polyTime a D)

/-- The partial recovery that Section VII-B takes from the literature, with its efficiency
(`rt:partial-recovery`): for `α > β ≥ 0` there is a procedure with the guarantee of
`PartialRecoveryGuarantee`, computed in polynomial time for every value of its parameter `C`: the
trimmed spectral partition. -/
theorem partialRecovery_polyTime (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) :
    ∃ PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool,
      (∀ C, PolyTimeEstimator (PR C)) ∧ PartialRecoveryGuarantee α β PR :=
  ⟨_, fun _ => spectralPartition_polyTime _ _, spectralPartition_guarantee hβ hβα⟩

/-- **Theorem 4** (`thm:full-recovery`) with the efficiency of its algorithm: for `α > β ≥ 0` with
`f(α, β) > 1` and a partial recovery procedure computed in polynomial time, with the guarantee of
Section VII-B, there is `C` such that the algorithm of Section VII-B is computed in polynomial time
from the observed graph `G` and the graph `H₁` that it draws, and recovers the communities with high
probability. -/
theorem theorem4_polyTime (α β : ℝ) (hβ : 0 ≤ β) (hβα : β < α) (h : 1 < (α + β) / 2 - √(α * β))
    (PR : ℝ → (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool)
    (hpoly : ∀ C, PolyTimeEstimator (PR C)) (hPR : PartialRecoveryGuarantee α β PR) :
    ∃ C > 0, PolyTimeEstimatorWith (fun n G H₁ => twoStageAlgorithm (PR C n) G H₁) ∧
      Tendsto (fun m : ℕ =>
        sbmERProb (2 * m) (edgeProb α (2 * m)) (edgeProb β (2 * m)) (min 1 (C / Real.log (2 * m)))
          (fun σ G H₁ => SamePartition σ (twoStageAlgorithm (PR C (2 * m)) G H₁))) atTop (𝓝 1) :=
  let ⟨C, hC, hlim⟩ := fr_theorem4 α β hβ hβα h PR hPR
  ⟨C, hC, pt_twoStage (hpoly C), hlim⟩

end Abbe2016
