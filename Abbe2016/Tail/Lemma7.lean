module

public import Abbe2016.Tail.Defs

/-! # Lemma 7: the dominant term `T*`

Lemma 7 bounds `-log T*(m, p, q, ε)` by `(m/n) log n · g(α, β, ε)` up to `o((m/n) log n)`, from
below for every `m` (Eq. (29)) and from above for `c n ≤ m < c' n^{3/2}` (Eq. (30)), with
`p = α log n / n` and `q = β log n / n`. The paper takes `ε = O(1)`, and its proofs use `ε = 0`
(Lemma 8), `ε = 1/log log n` (Lemma 4) and `ε = -2γδ` (Lemma 9), each with `m` depending on `n`:
the statements here hold uniformly in `m` and in the offset `d = ε (m/n) log n` with `|ε| ≤ E`,
the reading those proofs need. A term `o((m/n) log n)` is `η (m/n) log n` for every `η > 0` and
`n` large. The bounds on `-log T*` are stated as bounds on `T*`, which say the same for `T* > 0`
and are not vacuous at `T* = 0`.

The binomial estimates of the proof are in `Abbe2016.Basic.Binomial`: `C(N, k) ≤ (N e / k)^k`
(Eqs. (32), (33)), `log C(N, k) ≥ k log N - log k! - log 4` for `k ≤ √N` (the bound the paper takes
from its reference [28]), and `log k! ≤ (k + 1) log((k + 1)/e)`. -/

@[expose] public section

namespace Abbe2016

open Finset Filter Topology Real

/-- **Lemma 7**, Eq. (29) (`lemma:result1`, in Lemma 7, `lemma1`): for every `m`,
`-log T*(m, p, q, ε) ≥ (m/n) log n · g(α, β, ε) - o((m/n) log n)`, uniformly in `m` and in the
bounded `ε`. -/
theorem lemma7_lower {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ d : ℤ, |(d : ℝ)| ≤ E * (m / n * log n) →
      dominantT m (edgeProb α n) (edgeProb β n) d ≤
        exp (-(m / n * log n * (gFun α β (d / (m / n * log n)) - η))) := by
  sorry

/-- **Lemma 7**, Eq. (30) (`lemma:result2`, in Lemma 7, `lemma1`): for every `c, c' > 0` and
`c n ≤ m < c' n^{3/2}`, `-log T*(m, p, q, ε) ≤ (m/n) log n · g(α, β, ε) + o((m/n) log n)`,
uniformly in `m` and in the bounded `ε`. -/
theorem lemma7_upper {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, c * n ≤ m → (m : ℝ) < c' * (n : ℝ) ^ ((3 : ℝ) / 2) →
      ∀ d : ℤ, |(d : ℝ)| ≤ E * (m / n * log n) →
        exp (-(m / n * log n * (gFun α β (d / (m / n * log n)) + η))) ≤
          dominantT m (edgeProb α n) (edgeProb β n) d := by
  sorry

end Abbe2016
