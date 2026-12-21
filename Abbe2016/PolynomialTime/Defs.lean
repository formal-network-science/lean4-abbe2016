module

public import Abbe2016.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-! # Estimators computed in polynomial time

The paper calls its algorithms efficient, and says of the semidefinite program that it is solved in
polynomial time. Here a polynomial-time algorithm is a function on strings that a multitape Turing
machine computes in a number of steps bounded by a polynomial in the length of its input
(`ComputableInPolyTime`, of cslib-frontier). A graph on `Fin n` is given by the rows of its
adjacency matrix (`graphRows`), so that the length of the input is polynomial in `n`, and a
labelling is returned as the list of its values. -/

@[expose] public section

namespace Abbe2016

open Cslib Turing.MultiTapeTM

open Classical in
/-- The rows of the adjacency matrix of a graph on `Fin n`. -/
noncomputable def graphRows {n : ℕ} (G : SimpleGraph (Fin n)) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)

/-- The encoding of a labelling by the list of its values. -/
abbrev encLabels : List Bool ↪ List Bool := encList encBool

/-- The encoding of a matrix of truth values by the list of its rows. -/
abbrev encRows : List (List Bool) ↪ List Bool := encList (encList encBool)

/-- The estimator `est` is computed in polynomial time: some function on lists, computed in
polynomial time by a multitape Turing machine, takes the adjacency matrix of every graph `G` to the
values of `est n G`. -/
def PolyTimeEstimator (est : (n : ℕ) → SimpleGraph (Fin n) → Fin n → Bool) : Prop :=
  ∃ f : List (List Bool) → List Bool, ComputableInPolyTime f encRows encLabels ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), f (graphRows G) = List.ofFn (est n G)

/-- The estimator `est`, which reads the observed graph `G` and a graph `H` that it has drawn, is
computed in polynomial time from the two adjacency matrices. -/
def PolyTimeEstimatorWith
    (est : (n : ℕ) → SimpleGraph (Fin n) → SimpleGraph (Fin n) → Fin n → Bool) : Prop :=
  ∃ f : List (List Bool) × List (List Bool) → List Bool,
    ComputableInPolyTime f (encProd encRows encRows) encLabels ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), f (graphRows G, graphRows H) = List.ofFn (est n G H)

end Abbe2016
