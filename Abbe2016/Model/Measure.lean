module

public import Abbe2016.Model.Basic

/-! # The model as a product of Bernoulli measures

The edges of the model given a labelling are independent Bernoulli variables, one for each pair
`u < v` (`PairIdx n`), with probability `p` inside a community and `q` across. This module builds
that probability space, the product `edgeMeasure` of Bernoulli measures on `PairIdx n → Bool`,
shows that the graph it gives (`graphOfFun`) has the law of the model (`condProb_eq_edgeMeasure`),
and that its coordinates are independent (`iIndepFun_eval`). Results stated for independent random
variables, such as the matrix Bernstein inequality, apply to the model through it. -/

@[expose] public section

namespace Abbe2016

open Finset MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-- The pairs `u < v` of vertices, as a type. -/
abbrev PairIdx (n : ℕ) := {x : Fin n × Fin n // x.1 < x.2}

/-- The law of the state of the pair `x`: an edge with probability `p` inside a community of `σ`
and `q` across. -/
noncomputable def pairBernoulli (p q : ℝ) (σ : Fin n → Bool) (x : PairIdx n) : Measure Bool :=
  bernoulliMeasure true false (Set.projIcc (0 : ℝ) 1 zero_le_one (pairWeight p q σ x.1))

/-- The product of the laws of the pairs: the edge indicators of the model. -/
noncomputable def edgeMeasure (p q : ℝ) (σ : Fin n → Bool) : Measure (PairIdx n → Bool) :=
  Measure.pi (pairBernoulli p q σ)

instance (p q : ℝ) (σ : Fin n → Bool) (x : PairIdx n) :
    IsProbabilityMeasure (pairBernoulli p q σ x) := by
  unfold pairBernoulli; infer_instance

instance (p q : ℝ) (σ : Fin n → Bool) : IsProbabilityMeasure (edgeMeasure p q σ) := by
  unfold edgeMeasure; infer_instance

/-- The graph of a family of edge indicators. -/
def graphOfFun (ω : PairIdx n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ h : u < v, ω ⟨(u, v), h⟩ = true

/-- The edge indicators of a graph. -/
noncomputable def funOfGraph (G : SimpleGraph (Fin n)) : PairIdx n → Bool :=
  open Classical in fun x => decide (G.Adj x.1.1 x.1.2)

theorem graphOfFun_adj (ω : PairIdx n → Bool) (x : PairIdx n) :
    (graphOfFun ω).Adj x.1.1 x.1.2 ↔ ω x = true := by
  simp only [graphOfFun, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨h, hω⟩ | ⟨h, _⟩⟩
    · exact hω
    · exact absurd (lt_trans h x.2) (lt_irrefl _)
  · intro hω
    exact ⟨x.2.ne, Or.inl ⟨x.2, hω⟩⟩

theorem graphOfFun_funOfGraph (G : SimpleGraph (Fin n)) : graphOfFun (funOfGraph G) = G := by
  classical
  ext u v
  simp only [graphOfFun, funOfGraph, SimpleGraph.fromRel_adj, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨G.ne_of_adj h, ?_⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hlt, h.symm⟩

theorem funOfGraph_graphOfFun (ω : PairIdx n → Bool) : funOfGraph (graphOfFun ω) = ω := by
  classical
  funext x
  simp only [funOfGraph]
  have := graphOfFun_adj ω x
  by_cases h : ω x = true
  · simp [this.2 h, h]
  · simp only [Bool.not_eq_true] at h
    have h' : ¬ (graphOfFun ω).Adj x.1.1 x.1.2 := fun ha => by simp [this.1 ha] at h
    simp [h', h]

/-- The mass of a state of one pair. -/
theorem pairBernoulli_real_singleton {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (x : PairIdx n) (b : Bool) :
    (pairBernoulli p q σ x).real {b} =
      if b then pairWeight p q σ x.1 else 1 - pairWeight p q σ x.1 := by
  classical
  have hw : pairWeight p q σ x.1 ∈ Set.Icc (0 : ℝ) 1 := by
    unfold pairWeight; split_ifs <;> assumption
  have hproj : ((Set.projIcc (0 : ℝ) 1 zero_le_one (pairWeight p q σ x.1) : unitInterval) : ℝ) =
      pairWeight p q σ x.1 := by
    rw [Set.projIcc_of_mem _ hw]
  unfold pairBernoulli
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
  cases b <;> simp [hproj, unitInterval.symm, unitInterval.coe_toNNReal]

/-- The mass of a family of edge indicators is the probability of its graph. -/
theorem edgeMeasure_real_singleton {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (ω : PairIdx n → Bool) :
    (edgeMeasure p q σ).real {ω} = graphProb p q σ (graphOfFun ω) := by
  classical
  rw [measureReal_def, edgeMeasure, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, pairBernoulli_real_singleton hp hq]
  rw [graphProb_eq_prod_pairs, prod_subtype (pairs n) (p := fun x : Fin n × Fin n => x.1 < x.2)
    (fun x => by simp)]
  refine Fintype.prod_congr _ _ fun x => ?_
  have hx : x.1 ∈ edgePairs (graphOfFun ω) ↔ ω x = true := by
    rw [mem_edgePairs]; exact ⟨fun h => (graphOfFun_adj ω x).1 h.2,
      fun h => ⟨x.2, (graphOfFun_adj ω x).2 h⟩⟩
  by_cases h : ω x = true
  · simp [h, hx.2 h]
  · have h' : x.1 ∉ edgePairs (graphOfFun ω) := fun h'' => h (hx.1 h'')
    simp only [Bool.not_eq_true] at h
    simp [h, h']

/-- The model's probability of an event is the product measure of the indicator families whose
graph is in the event. -/
theorem condProb_eq_edgeMeasure {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (E : SimpleGraph (Fin n) → Prop) :
    condProb p q σ E = (edgeMeasure p q σ).real {ω | E (graphOfFun ω)} := by
  classical
  have hS : {ω | E (graphOfFun ω)} = ((univ.filter fun ω => E (graphOfFun ω) :
      Finset (PairIdx n → Bool)) : Set (PairIdx n → Bool)) := by
    ext ω; simp
  rw [hS, ← sum_measureReal_singleton, sum_filter]
  unfold condProb
  refine (Fintype.sum_equiv
    ⟨funOfGraph, graphOfFun, graphOfFun_funOfGraph, funOfGraph_graphOfFun⟩ _ _ fun G => ?_)
  simp only [Equiv.coe_fn_mk]
  rw [edgeMeasure_real_singleton hp hq, graphOfFun_funOfGraph]

/-- The expectation of a function of the state of one pair. -/
theorem integral_edgeMeasure_eval {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (σ : Fin n → Bool) (x : PairIdx n) (f : Bool → ℝ) :
    ∫ ω, f (ω x) ∂(edgeMeasure p q σ) =
      pairWeight p q σ x.1 * f true + (1 - pairWeight p q σ x.1) * f false := by
  unfold edgeMeasure
  rw [integral_comp_eval (μ := pairBernoulli p q σ) (i := x) (f := f)
      (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  simp [pairBernoulli_real_singleton hp hq]

/-- The edge indicators are independent. -/
theorem iIndepFun_eval (p q : ℝ) (σ : Fin n → Bool) :
    iIndepFun (fun (x : PairIdx n) (ω : PairIdx n → Bool) => ω x) (edgeMeasure p q σ) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun x => (measurable_pi_apply x).aemeasurable)]
  have h1 : (edgeMeasure p q σ).map (fun ω x => ω x) = edgeMeasure p q σ := by
    simp
  rw [h1]
  classical
  unfold edgeMeasure
  congr 1
  funext x
  rw [Measure.pi_map_eval]
  have : ∀ y, (pairBernoulli p q σ y) Set.univ = 1 := fun y => measure_univ
  simp only [this, prod_const_one, one_smul]

end Abbe2016
