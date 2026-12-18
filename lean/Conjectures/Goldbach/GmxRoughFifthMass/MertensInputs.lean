import Conjectures.Goldbach.GmxRoughFifthMass.MertensCore
import Conjectures.Cuts.Task2677fc7831c997f6b9ec9485
import Conjectures.Goldbach.MertensTailJs32

/-! Specialize the common difference estimate to the collision-free platform proofs. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Mertens
open Real

private lemma exp10_ge_two {x : ℝ} (hx : exp 10 < x) : (2 : ℝ) ≤ x := by
  have h1 : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h10 : (2 : ℝ) ^ (10 : ℕ) ≤ exp 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h1 10
  have : (2 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
  linarith

private lemma mid_lower : MertensMidRangeLower := by
  intro x hlo hhi
  have h2 := exp10_ge_two hlo
  exact (Conjectures.Cuts.Task2677fc7831c997f6b9ec9485 x h2 hhi).1

private lemma mid_upper : MertensMidRangeUpper := by
  intro x hlo hhi
  have h2 := exp10_ge_two hlo
  have hlog : (10 : ℝ) < log x := (lt_log_iff_exp_lt (by linarith)).mpr hlo
  have h := (Conjectures.Cuts.Task2677fc7831c997f6b9ec9485 x h2 hhi).2
  have hnot : ¬ (x > (10 : ℝ) ^ (12 : ℕ)) := not_lt.mpr hhi
  simpa [MertensMidRangeUpper, base, recip, M0, hnot, hlog] using h

theorem platform_difference {x y : ℝ} (hx : 100000 ≤ x) (hy : 100000 ≤ y) :
    |(recip x - recip y) - (log (log x) - log (log y))| ≤ gap :=
  difference
    mid_lower
    mid_upper
    (show MertensTailJs32 from Conjectures.Goldbach.MertensTailJs32)
    hx hy

end Conjectures.Goldbach.GmxRoughFifthMass.Mertens
