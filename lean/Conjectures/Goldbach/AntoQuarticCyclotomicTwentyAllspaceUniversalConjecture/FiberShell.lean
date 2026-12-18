import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberScale

/- Adapted from @zhengjieji, Seven, 18 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- FiberEndpoint
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
noncomputable section

def lowBase (t : ℝ) : ℝ := Real.sqrt (Real.log t) / t^100
def lowCut (t : ℝ) : ℝ := (Real.log t)^3 / t^100
def lowMax (t : ℝ) : ℝ := (Real.log t)^2 * Real.sqrt (Real.log t)

lemma lowMax_atTop : Tendsto lowMax atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    Real.tendsto_log_atTop)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr ht)

lemma lowBase_pos {t : ℝ} (ht : 1 < t) : 0 < lowBase t := by
  have h := Real.log_pos ht
  have h' := zero_lt_one.trans ht
  unfold lowBase
  positivity

lemma lowCut_eq {t : ℝ} (ht : 1 < t) : lowCut t = lowMax t * lowBase t := by
  rw [lowCut,lowBase,lowMax,← mul_div_assoc,mul_assoc, ← sq (Real.sqrt _),
    Real.sq_sqrt (Real.log_pos ht).le,pow_succ]

set_option maxRecDepth 4096 in
lemma lowMax_of_lt {v t : ℝ} (ht : 1 < t) (hv : 4*v*lowBase t < lowCut t) :
    v ≤ lowMax t := by
  rw [lowCut_eq ht] at hv
  have hu := lt_of_mul_lt_mul_right hv (lowBase_pos ht).le
  have hn : 0 ≤ lowMax t := by unfold lowMax; positivity
  linarith

namespace ConeSelection

variable {m : ℕ} {z : O} {ε δ c C : ℝ}

abbrev FiberShell (m : ℕ) (z : O) (ε δ c C t : ℝ) :=
  ConeSelection m z ε δ c C (scaleT t) (gridSide δ (scaleT t)) (shellSplit m z (scaleT t))

end ConeSelection
end
end Twenty
end
