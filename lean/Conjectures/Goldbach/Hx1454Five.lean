import Mathlib

-- Statement from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- https://github.com/czynb666/goldbach-19-8/blob/a1e203b0e313cec3c4027392e8e6724ce1237891/lean/Goldbach19/FourierTransfer.lean
-- Independent proof.
theorem Conjectures.Goldbach.Hx1454Five : (by
  classical
  exact
    ∀ a b c d : ℂ, ‖a+b+b+c+d‖^2 ≤ 5 * (‖a‖^2 + 2*‖b‖^2 + ‖c‖^2 + ‖d‖^2)) := by
  intro a b c d
  have h : ‖a+b+b+c+d‖ ≤ ‖a‖+‖b‖+‖b‖+‖c‖+‖d‖ := by
    calc
      _ ≤ ‖a+b+b+c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a+b+b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a+b‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖a‖-‖c‖),
    sq_nonneg (‖a‖-‖d‖), sq_nonneg (‖b‖-‖c‖),
    sq_nonneg (‖b‖-‖d‖), sq_nonneg (‖c‖-‖d‖)]
