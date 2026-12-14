import Conjectures.Oeis.A167604.ThreeInputs
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.RiemannZeta.HadamardProduct
import Main

/-
  A167604. Every prime occurs in the least-factor recurrence of Chua.
  Model GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
  The proof uses the project Dirichlet zero theorem, the anchored
  Hadamard identity and Lixiang’s zeta logarithmic derivative theorem.
  It recovers the weighted prime sums from even moments on the unit
  interval. The finite start is checked in the kernel.
-/

theorem Conjectures.Oeis.A167604 :
(open scoped Classical in
letI := Classical.propDecidable;
let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
let rec product : ℕ → ℕ
| 0 => 1
| n + 1 => product n * next (product n)
let a : ℕ → ℕ
| 0 => 1
| n + 1 => next (product n)
∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p) := by
  exact ChuaFinal.original_of_three
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    LixiangAnalyticNumberTheory.RiemannZeta.exists_logDeriv_riemannZeta_partial_fractions
    LFunction_eq_zero_re
