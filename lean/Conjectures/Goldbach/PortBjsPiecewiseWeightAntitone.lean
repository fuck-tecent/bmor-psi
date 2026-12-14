import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Independent implementation. Mathematical source
   https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Sieve/BuchstabFunctions/BJSWeight.lean -/

theorem Conjectures.Goldbach.PortBjsPiecewiseWeightAntitone : (by
  classical
  exact
    Antitone (fun s : ℝ =>
      if s ≤ 2 then Real.exp (-2)
      else if s ≤ 3 then Real.exp (-s)
      else (3 / s) * Real.exp (-s))) := by
  intro a b hab
  change (if b ≤ 2 then Real.exp (-2) else if b ≤ 3 then Real.exp (-b)
    else 3/b*Real.exp (-b)) ≤ _
  by_cases hb : b ≤ 2
  · simp [hb, le_trans hab hb]
  have h : (if b ≤ 2 then Real.exp (-2) else if b ≤ 3 then Real.exp (-b)
      else 3/b*Real.exp (-b)) ≤ Real.exp (-b) := by
    rw [ite_eq_right hb]
    split
    · exact le_rfl
    · exact mul_le_of_le_one_left (Real.exp_pos _).le
        ((div_le_one (by linarith : (0:ℝ)<b)).mpr (by linarith))
  by_cases ha : a ≤ 2
  · simpa only [ite_eq_left ha] using h.trans (Real.exp_le_exp.mpr (by linarith : -b ≤ -2))
  by_cases ha' : a ≤ 3
  · simpa only [ite_eq_right ha,ite_eq_left ha'] using h.trans (Real.exp_le_exp.mpr (neg_le_neg hab))
  have hb' : ¬ b ≤ 3 := by linarith
  simp only [ite_eq_right ha,ite_eq_right hb,ite_eq_right ha',ite_eq_right hb']
  have hp : (0:ℝ)<a := by linarith
  exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hp hab)
    (Real.exp_le_exp.mpr (neg_le_neg hab)) (Real.exp_pos _).le (by positivity)
