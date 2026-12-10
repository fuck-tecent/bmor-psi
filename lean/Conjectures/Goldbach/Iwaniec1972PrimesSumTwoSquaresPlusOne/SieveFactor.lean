import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace IwaniecShift

/-- Square-root growth of the explicit semilinear sieve function without its
positive normalizing constant. -/
theorem semilinear_factor_bound {s : ℝ} (hs : 1 ≤ s) (hs2 : s ≤ 2) :
    Real.sqrt (s - 1) / 4 ≤
      Real.log (Real.sqrt s + Real.sqrt (s - 1)) / Real.sqrt s := by
  let u := Real.sqrt (s-1)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := (Real.sqrt_le_one.mpr (by linarith))
  have hr : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hr2 : Real.sqrt s ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have hu0 : 0 < 1 + u := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hu0
  have hlow : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hu0]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
  have hcomp : u / 2 ≤ Real.log (Real.sqrt s + u) :=
    (hlow.trans hlog).trans (Real.log_le_log hu0 (by linarith))
  apply (le_div_iff₀ (by linarith : 0 < Real.sqrt s)).mpr
  change u / 4 * Real.sqrt s ≤ _
  exact (mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ u/4)).trans
    ((by ring_nf : u / 4 * 2 = u / 2).le.trans hcomp)

/-- The exact level-to-cutoff logarithmic ratio for the proposed exponents. -/
theorem cutoff_ratio_bounds {e : ℝ} (he : 0 < e) (he' : e < 1/6) :
    1 + (3/2) * e ≤ (1/2-e/4)/(1/2-e) ∧ (1/2-e/4)/(1/2-e) < 2 := by
  have hd : 0 < 1/2-e := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg e]
  · apply (div_lt_iff₀ hd).mpr
    linarith

end IwaniecShift
