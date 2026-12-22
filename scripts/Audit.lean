module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Abbe2016/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names. Generate the
-- lines with
--   { find Abbe2016 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find Abbe2016`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.
import all Abbe2016.Basic.Binomial
import all Abbe2016.Basic.GraphPairs
import all Abbe2016.Basic.Matrix
import all Abbe2016.Defs
import all Abbe2016.Discussion
import all Abbe2016.External.ErdosRenyi1959.Isolated
import all Abbe2016.External.FeigeOfek2005.SpectralNorm
import all Abbe2016.External.MitzenmacherUpfal2005.Chernoff
import all Abbe2016.External.Tropp2012.Bernstein
import all Abbe2016.External.Tropp2012.MatrixBernstein
import all Abbe2016.FullRecovery.PartialRecovery
import all Abbe2016.FullRecovery.SpectralPartition
import all Abbe2016.FullRecovery.Theorem4
import all Abbe2016.LowerBound.Events
import all Abbe2016.MainResults
import all Abbe2016.Model.Asymptotics
import all Abbe2016.Model.Basic
import all Abbe2016.Model.Binomial
import all Abbe2016.Model.Communities
import all Abbe2016.Model.Isolated
import all Abbe2016.Model.Likelihood
import all Abbe2016.Model.Measure
import all Abbe2016.Model.Pairs
import all Abbe2016.PolynomialTime.Defs
import all Abbe2016.PolynomialTime.IntegerGap
import all Abbe2016.PolynomialTime.MaximumLikelihood
import all Abbe2016.PolynomialTime.Sdp
import all Abbe2016.PolynomialTime.SpectralPartition
import all Abbe2016.PolynomialTime.Theorem3
import all Abbe2016.PolynomialTime.TwoStage
import all Abbe2016.SDP.Decomposition
import all Abbe2016.SDP.Lemma11
import all Abbe2016.SDP.Lemma6
import all Abbe2016.SDP.SharpCertificate
import all Abbe2016.SDP.Theorem3
import all Abbe2016.Solution
import all Abbe2016.Tail.Defs
import all Abbe2016.Tail.Lemma4
import all Abbe2016.Tail.Lemma7
import all Abbe2016.Tail.Lemma8
import all Abbe2016.Tail.Lemma9
import all Abbe2016.Thresholds
import all Abbe2016.UpperBound.Theorem2
import all Abbe2016.UpperBound.Threshold
import all MatrixConcentration.Bernstein.Bounds
import all MatrixConcentration.Bernstein.Cgf
import all MatrixConcentration.Bernstein.Hermitian
import all MatrixConcentration.Bernstein.OfReal
import all MatrixConcentration.Defs
import all MatrixConcentration.FeigeOfek.Defs
import all MatrixConcentration.FeigeOfek.Discrepancy
import all MatrixConcentration.FeigeOfek.Heavy
import all MatrixConcentration.FeigeOfek.Light
import all MatrixConcentration.FeigeOfek.SixCases
import all MatrixConcentration.FeigeOfek.Theorem
import all MatrixConcentration.ForMathlib.FeigeOfekBernoulli
import all MatrixConcentration.ForMathlib.FeigeOfekGridNet
import all MatrixConcentration.ForMathlib.LaplaceExpRemainder
import all MatrixConcentration.ForMathlib.LaplaceIndependence
import all MatrixConcentration.ForMathlib.LaplaceMatrixIntegral
import all MatrixConcentration.ForMathlib.LaplaceTraceFunction
import all MatrixConcentration.ForMathlib.LiebFunctionalCalculus
import all MatrixConcentration.ForMathlib.LiebPartialMaximization
import all MatrixConcentration.ForMathlib.LiebSemidefiniteOrder
import all MatrixConcentration.ForMathlib.LiebUnitaryCompletion
import all MatrixConcentration.Laplace.Cgf
import all MatrixConcentration.Laplace.Eigenvalues
import all MatrixConcentration.Laplace.LambdaMax
import all MatrixConcentration.Laplace.Master
import all MatrixConcentration.Laplace.Subadditivity
import all MatrixConcentration.Laplace.TraceExp
import all MatrixConcentration.Lieb.Inverse
import all MatrixConcentration.Lieb.Kronecker
import all MatrixConcentration.Lieb.LogIntegral
import all MatrixConcentration.Lieb.Logarithm
import all MatrixConcentration.Lieb.OperatorConvex
import all MatrixConcentration.Lieb.OperatorJensen
import all MatrixConcentration.Lieb.Perspective
import all MatrixConcentration.Lieb.RelativeEntropy
import all MatrixConcentration.Lieb.SquareRoot
import all MatrixConcentration.Lieb.Theorem
import all MatrixConcentration.Lieb.TraceInequalities
import all Complexity.ElliptopeSDP.Algorithm
import all Complexity.ElliptopeSDP.Approximation
import all Complexity.ElliptopeSDP.Bridge
import all Complexity.ElliptopeSDP.Defs
import all Complexity.ElliptopeSDP.Diagonalization
import all Complexity.ElliptopeSDP.FaddeevLeVerrier
import all Complexity.ElliptopeSDP.LogBarrier
import all Complexity.ElliptopeSDP.NewtonStep
import all Complexity.ElliptopeSDP.PathFollowing
import all Complexity.ElliptopeSDP.PolyTime
import all Complexity.ElliptopeSDP.Statement
import all Complexity.MinBisection.Bridge
import all Complexity.MinBisection.NPComplete
import all Complexity.MinBisection.Problem
import all Complexity.MinBisection.Reduction
import all Complexity.MinBisection.Statement

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `Abbe2016` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("ErdosRenyi1959 tendsto_erProb_exists_isolated", ``External.ErdosRenyi1959.tendsto_erProb_exists_isolated),
   ("ErdosRenyi1959 tendsto_erProb_connected", ``External.ErdosRenyi1959.tendsto_erProb_connected),
   ("FeigeOfek2005 opNorm_restrict_sub_le", ``External.FeigeOfek2005.opNorm_restrict_sub_le),
   ("MitzenmacherUpfal2005 chernoff_binomial", ``External.MitzenmacherUpfal2005.chernoff_binomial),
   ("Tropp2012 bernstein", ``External.Tropp2012.bernstein),
   ("Tropp2012 matrixBernstein", ``External.Tropp2012.matrixBernstein)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Theorem 1", ``Abbe2016.theorem1),
   ("Lemma 1", ``Abbe2016.lemma1),
   ("Lemma 2", ``Abbe2016.lemma2),
   ("Lemma 3", ``Abbe2016.lemma3),
   ("Lemma 4", ``Abbe2016.lemma4),
   ("Eq. (7)", ``Abbe2016.eq7),
   ("Eq. (8)", ``Abbe2016.eq8),
   ("Eq. (44)", ``Abbe2016.eq44),
   ("rt:beta0-isolated", ``Abbe2016.mlFails_of_isolated),
   ("Theorem 2", ``Abbe2016.theorem2),
   ("Lemma 5", ``Abbe2016.lemma5),
   ("Eq. (11)", ``Abbe2016.eq11),
   ("Eq. (12)", ``Abbe2016.eq12),
   ("Eq. (13)", ``Abbe2016.eq13),
   ("Eq. (14)", ``Abbe2016.eq14),
   ("eq:outsidelemmaboundpf5_IT_ub", ``Abbe2016.eq14_of_lemma8),
   ("eq:with14epsilon_14", ``Abbe2016.upperBound_rate),
   ("Theorem 3", ``Abbe2016.theorem3),
   ("Theorem 3", ``Abbe2016.theorem3_polyTime),
   ("Lemma 6", ``Abbe2016.lemma6),
   ("Eq. (20)", ``Abbe2016.eq20),
   ("rt:sdp-relaxation", ``Abbe2016.sdp_relaxation),
   ("Lemma 11", ``Abbe2016.lemma11_margin),
   ("Lemma 11", ``Abbe2016.lemma11),
   ("Theorem 5", ``External.Tropp2012.matrixBernstein),
   ("Lemma 12", ``Abbe2016.lemma12_margin),
   ("Lemma 12", ``Abbe2016.lemma12),
   ("Lemma 13", ``Abbe2016.lemma13_margin),
   ("Lemma 13", ``Abbe2016.lemma13),
   ("Theorem 4", ``Abbe2016.theorem4),
   ("Theorem 4", ``Abbe2016.theorem4_spectralPartition),
   ("Theorem 4", ``Abbe2016.theorem4_polyTime),
   ("Eq. (23)", ``Abbe2016.eq23),
   ("rt:degH2", ``Abbe2016.degree_compl_ge),
   ("rt:g1-sbm", ``Abbe2016.condProb_inf),
   ("rt:g-continuity", ``Abbe2016.tendsto_gFun4),
   ("Lemma 14", ``Abbe2016.lemma14),
   ("Eq. (27)", ``Abbe2016.eq27),
   ("Lemma 7", ``Abbe2016.lemma7_lower),
   ("Lemma 7", ``Abbe2016.lemma7_upper),
   ("Lemma 8", ``Abbe2016.lemma8),
   ("Eq. (48)", ``Abbe2016.eq48),
   ("Eq. (51)", ``Abbe2016.eq51),
   ("Lemma 9", ``Abbe2016.lemma9),
   ("Lemma 10", ``Abbe2016.lemma10),
   ("Eq. (1)", ``Abbe2016.eq1),
   ("rt:ml-rewrite", ``Abbe2016.one_lt_thresholdF_iff),
   ("rt:thm1-equiv", ``Abbe2016.thresholdF_lt_one_iff),
   ("rt:f-properties", ``Abbe2016.thresholdF_properties),
   ("rt:detection-equiv", ``Abbe2016.detection_iff),
   ("rt:channel-code", ``Abbe2016.channel_rate),
   ("rt:map-optimal", ``Abbe2016.dis_map_optimal_graph),
   ("rt:map-optimal", ``Abbe2016.sbmProb_samePartition_le_map),
   ("rt:map-optimal", ``Abbe2016.sbmProb_not_samePartition_ge),
   ("rt:map-optimal", ``Abbe2016.theorem1_estimator),
   ("rt:ml-min-bisection", ``Abbe2016.mlFails_iff_cut),
   ("rt:sdp-looser", ``Abbe2016.one_lt_thresholdF_of_sdp),
   ("rt:sdp-31-3", ``Abbe2016.sdp_condition_of_thirtyTwo),
   ("rt:sdp-factor-2", ``Abbe2016.sdp_factor_two),
   ("rt:beta0-connected", ``Abbe2016.beta_zero_connected),
   ("rt:zero-prohibits", ``Abbe2016.beta_zero_failure),
   ("rt:zero-prohibits", ``Abbe2016.alpha_zero_failure),
   ("rt:alpha0-bipartite", ``Abbe2016.alpha_zero_recovery),
   ("rt:threshold-possible", ``Abbe2016.recovery_at_threshold),
   ("Eq. (25)", ``Abbe2016.eq25),
   ("Eq. (25)", ``Abbe2016.eq25_rate),
   ("rt:partial-recovery", ``Abbe2016.spectralPartition_guarantee),
   ("rt:partial-recovery", ``Abbe2016.partialRecovery_exists),
   ("rt:partial-recovery", ``Abbe2016.partialRecovery_polyTime),
   ("Eq. (45)", ``Abbe2016.eq45),
   ("Eq. (52)", ``Abbe2016.eq52),
   ("eq:lemma10-rate", ``Abbe2016.lemma10_rate),
   ("rt:fig4", ``Abbe2016.thresholdF_eq_one_iff),
   ("rt:sdp-not-necessary", ``Abbe2016.condition21_not_necessary),
   ("rt:ml-fails-whp", ``Abbe2016.theorem1_whp),
   ("rt:beta0-needs-2", ``Abbe2016.beta_zero_at_two),
   ("rt:connectivity-threshold", ``Abbe2016.connectivity_threshold),
   ("rt:p-eq-q", ``Abbe2016.p_eq_q_impossible),
   ("rt:sparse-impossible", ``Abbe2016.sparse_impossible),
   ("rt:objective", ``Abbe2016.objective_eq),
   ("rt:ml-np-hard", ``Abbe2016.maximumLikelihood_npHard),
   ("rt:sdp-polytime", ``Abbe2016.sdpEstimator_polyTime)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Abbe2016/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Abbe2016Challenge.theorem1,
   ``Abbe2016Challenge.theorem1_estimator,
   ``Abbe2016Challenge.theorem2,
   ``Abbe2016Challenge.theorem3,
   ``Abbe2016Challenge.theorem3_polyTime,
   ``Abbe2016Challenge.theorem4,
   ``Abbe2016Challenge.partialRecovery_exists,
   ``Abbe2016Challenge.theorem4_polyTime,
   ``Abbe2016Challenge.sbmProb_true,
   ``Abbe2016Challenge.edgeProb_eventually_eq,
   ``Abbe2016Challenge.mlFails_iff_cut,
   ``Abbe2016Challenge.threshold_iff]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Abbe2016` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`Abbe2016).isPrefixOf m && m != `Abbe2016.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
