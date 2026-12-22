module

public import Abbe2016.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-! # Estimators computed in polynomial time

The paper calls its algorithms efficient, and says of the semidefinite program that it is solved in
polynomial time. Here a polynomial-time algorithm is a function on strings that a multitape Turing
machine computes in a number of steps bounded by a polynomial in the length of its input
(`PolyTime`, over the machines of CSLib). A graph on `Fin n` is given by the rows of its adjacency
matrix (`graphRows`), so that the length of the input is polynomial in `n`, and a labelling is
returned as the list of its values. The definitions are in `Abbe2016.Defs`. This module relates
`PolyTime` to `ComputableInPolyTime` of cslib-frontier, whose closure rules prove that the
algorithms run in polynomial time. -/

@[expose] public section

namespace Abbe2016

/-- `PolyTime` is polynomial-time computability in the sense of cslib-frontier. -/
theorem polyTime_iff {X Y : Type} {f : X → Y} {encIn : X ↪ List Bool} {encOut : Y ↪ List Bool} :
    PolyTime f encIn encOut ↔ Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut :=
  Turing.MultiTapeTM.computableInPolyTime_def.symm

theorem length_graphRows {n : ℕ} (G : SimpleGraph (Fin n)) : (graphRows G).length = n := by
  simp [graphRows]

end Abbe2016
