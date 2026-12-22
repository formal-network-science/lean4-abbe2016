module

public import Abbe2016.Model.Likelihood
public import Abbe2016.External.ErdosRenyi1959.Isolated

/-! # The communities as Erdős–Rényi graphs

Given a labelling, the graph induced on the image of a strictly monotone map whose pairs are all
edges with the same probability `r` is the Erdős–Rényi graph `G(k, r)`
(`condProb_comap_eq_erProb`). For the standard labelling of `Fin (2 m)`, the communities `A` and `B`
are the images of `embA` and `embB`, so each of them induces a `G(m, p)` graph. With `q = 0` a graph
of positive probability has no edge across the communities (`label_eq_of_adj`): the case `β = 0` of
the paper's theorems is about these two graphs. -/

@[expose] public section

namespace Abbe2016

open Finset External.ErdosRenyi1959

variable {n : ℕ}

/-! ### The graphs of positive probability -/

/-- An implication between events that holds on every graph of positive probability gives an
inequality between their probabilities. -/
theorem condProb_mono_ae {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin n → Bool) {E E' : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, graphProb p q σ G ≠ 0 → E G → E' G) :
    condProb p q σ E ≤ condProb p q σ E' := by
  classical
  unfold condProb
  refine sum_le_sum fun G _ => ?_
  have h0 := graphProb_nonneg hp hq σ G
  by_cases hG : graphProb p q σ G = 0
  · simp [hG]
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h G hG h1) h2
    · exact h0
    · exact le_rfl

/-- On a graph of positive probability, every edge has a positive probability. -/
theorem pairWeight_ne_zero_of_adj {p q : ℝ} {σ : Fin n → Bool} {G : SimpleGraph (Fin n)}
    (hG : graphProb p q σ G ≠ 0) {u v : Fin n} (huv : G.Adj u v) :
    pairWeight p q σ (u, v) ≠ 0 := by
  classical
  rw [graphProb_eq_prod_pairs, prod_ne_zero_iff] at hG
  have hne := G.ne_of_adj huv
  have hx := hG (sortPair u v) (sortPair_mem_pairs hne)
  have hadj : sortPair u v ∈ edgePairs G := by
    rw [mem_edgePairs]
    exact ⟨mem_pairs.1 (sortPair_mem_pairs hne), (adj_sortPair G u v).2 huv⟩
  simp only [hadj, ↓reduceIte] at hx
  have hs := sortPair_symm (g := fun a b => pairWeight p q σ (a, b))
    (fun a b => by simp only [pairWeight, eq_comm]) u v
  rw [Prod.mk.eta] at hs
  rwa [hs] at hx

/-- With `q = 0`, a graph of positive probability has no edge across the communities. -/
theorem label_eq_of_adj {p : ℝ} {σ : Fin n → Bool} {G : SimpleGraph (Fin n)}
    (hG : graphProb p 0 σ G ≠ 0) {u v : Fin n} (huv : G.Adj u v) : σ u = σ v := by
  by_contra hne
  exact pairWeight_ne_zero_of_adj hG huv (by simp [pairWeight, hne])

/-! ### Induced graphs -/

/-- The probability of a graph in `G(N, r)` is its probability in the model with `p = q = r`,
whatever the labelling. -/
theorem erGraphProb_eq_graphProb (r : ℝ) (σ : Fin n → Bool) (H : SimpleGraph (Fin n)) :
    erGraphProb r H = graphProb r r σ H := by
  unfold erGraphProb graphProb
  exact prod_congr rfl fun u _ => prod_congr rfl fun v _ => by rw [ite_self]

open Classical in
/-- The bridge to `G(k, r)`: if `f : Fin k → Fin n` is strictly monotone and every pair of its
image is an edge with probability `r`, the graph that `f` pulls back is the Erdős–Rényi graph
`G(k, r)`. -/
theorem condProb_comap_eq_erProb {k : ℕ} {p q r : ℝ} (σ : Fin n → Bool) (f : Fin k → Fin n)
    (hf : StrictMono f) (hw : ∀ u v, u < v → pairWeight p q σ (f u, f v) = r)
    (E : SimpleGraph (Fin k) → Prop) :
    condProb p q σ (fun G => E (G.comap f)) = erProb k r E := by
  classical
  set F : Fin k × Fin k → Fin n × Fin n := fun x => (f x.1, f x.2) with hF
  have hFinj : Function.Injective F := fun x y h => by
    simp only [hF, Prod.mk.injEq] at h
    exact Prod.ext (hf.injective h.1) (hf.injective h.2)
  have hP : (pairs k).image F ⊆ pairs n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_pairs.2 (hf (mem_pairs.1 hy))
  have hcomap : ∀ G G' : SimpleGraph (Fin n),
      (∀ x ∈ (pairs k).image F, (G.Adj x.1 x.2 ↔ G'.Adj x.1 x.2)) → G.comap f = G'.comap f := by
    intro G G' h
    ext u v
    simp only [SimpleGraph.comap_adj]
    rcases lt_trichotomy u v with huv | rfl | huv
    · exact h (f u, f v) (mem_image.2 ⟨(u, v), mem_pairs.2 huv, rfl⟩)
    · simp
    · rw [G.adj_comm, G'.adj_comm]
      exact h (f v, f u) (mem_image.2 ⟨(v, u), mem_pairs.2 huv, rfl⟩)
  rw [condProb_eq_sum_powerset p q σ hP _ (fun G G' h => by rw [hcomap G G' h])]
  unfold erProb
  rw [sum_graphs, powerset_image, sum_image (fun a _ b _ h => image_injective hFinj h)]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_powerset] at hb
  have hg : (graphOfPairs (b.image F)).comap f = graphOfPairs b := by
    ext u v
    simp only [SimpleGraph.comap_adj, graphOfPairs, SimpleGraph.fromRel_adj, ne_eq,
      hf.injective.eq_iff]
    have h1 : (f u, f v) ∈ b.image F ↔ (u, v) ∈ b :=
      show F (u, v) ∈ b.image F ↔ _ from hFinj.mem_finset_image
    have h2 : (f v, f u) ∈ b.image F ↔ (v, u) ∈ b :=
      show F (v, u) ∈ b.image F ↔ _ from hFinj.mem_finset_image
    rw [h1, h2]
  have hwt : subsetWeight (pairWeight p q σ) ((pairs k).image F) (b.image F) =
      erGraphProb r (graphOfPairs b) := by
    rw [subsetWeight_const (r := r) ?_ (image_subset_image hb), card_image_of_injective _ hFinj,
      card_image_of_injective _ hFinj, erGraphProb_eq_graphProb r fun _ => true,
      graphProb_graphOfPairs r r _ hb]
    · exact (subsetWeight_const (fun x _ => by simp [pairWeight]) hb).symm
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact hw y.1 y.2 (mem_pairs.1 hy)
  rw [hg, hwt]

/-- The vertices of `A` in increasing order: `i ↦ i`. -/
def embA (m : ℕ) : Fin m → Fin (2 * m) := fun i => ⟨i, by omega⟩

/-- The vertices of `B` in increasing order: `i ↦ m + i`. -/
def embB (m : ℕ) : Fin m → Fin (2 * m) := fun i => ⟨m + i, by omega⟩

theorem embA_strictMono (m : ℕ) : StrictMono (embA m) := fun _ _ h => h

theorem embB_strictMono (m : ℕ) : StrictMono (embB m) := fun _ _ h => Nat.add_lt_add_left h m

theorem mem_commA_iff_embA (m : ℕ) (v : Fin (2 * m)) : v ∈ commA m ↔ ∃ u, embA m u = v := by
  rw [mem_commA]
  simp only [stdLabelling, decide_eq_true_eq, embA]
  constructor
  · intro h; exact ⟨⟨v.val, h⟩, rfl⟩
  · rintro ⟨u, rfl⟩; exact u.2

theorem mem_commB_iff_embB (m : ℕ) (v : Fin (2 * m)) : v ∈ commB m ↔ ∃ u, embB m u = v := by
  rw [mem_commB]
  simp only [stdLabelling, decide_eq_false_iff_not, not_lt, embB]
  constructor
  · intro h; exact ⟨⟨v.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
  · rintro ⟨u, rfl⟩; simp

theorem stdLabelling_embA (m : ℕ) (i : Fin m) : stdLabelling m (embA m i) = true :=
  mem_commA.1 ((mem_commA_iff_embA m _).2 ⟨i, rfl⟩)

theorem stdLabelling_embB (m : ℕ) (i : Fin m) : stdLabelling m (embB m i) = false :=
  mem_commB.1 ((mem_commB_iff_embB m _).2 ⟨i, rfl⟩)

/-- Given the standard labelling, the graph induced on the community `A` is a `G(m, p)` graph. -/
theorem condProb_comap_embA (m : ℕ) (p q : ℝ) (E : SimpleGraph (Fin m) → Prop) :
    condProb p q (stdLabelling m) (fun G => E (G.comap (embA m))) = erProb m p E :=
  condProb_comap_eq_erProb _ _ (embA_strictMono m)
    (fun u v _ => by simp [pairWeight, stdLabelling_embA]) E

/-- Given the standard labelling, the graph induced on the community `B` is a `G(m, p)` graph. -/
theorem condProb_comap_embB (m : ℕ) (p q : ℝ) (E : SimpleGraph (Fin m) → Prop) :
    condProb p q (stdLabelling m) (fun G => E (G.comap (embB m))) = erProb m p E :=
  condProb_comap_eq_erProb _ _ (embB_strictMono m)
    (fun u v _ => by simp [pairWeight, stdLabelling_embB]) E

end Abbe2016
