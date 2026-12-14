import Mathlib

theorem Conjectures.Goldbach.SynthB48LandauRepulsionSecondZeroGap : (letI := Classical.propDecidable;
∀ (q1 q2 Q : ℕ) (beta1 beta2 c_L : ℝ),
  3 ≤ q1 → 3 ≤ q2 → q1 ≤ Q → q2 ≤ Q →
  (1 : ℝ) / 2 < beta1 → beta1 < 1 → (1 : ℝ) / 2 < beta2 → beta2 < 1 → 0 < c_L →
  (c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) ≤ max (1 - beta1) (1 - beta2)) →
  (1 - beta1 < c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ)))) →
  (c_L / Real.log ((q1 : ℝ) * (q2 : ℝ)) ≤ 1 - beta2) ∧
  (c_L / (2 * Real.log ((q1 : ℝ) * (q2 : ℝ))) < beta1 - beta2) ∧
  (c_L / (2 * Real.log (Q : ℝ)) ≤ 1 - beta2)) := by
  intro a b Q x y c ha hb haQ hbQ hx hx' hy hy' hc hm hh
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < Real.log ((a:ℝ)*b) := Real.log_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')])
  have ht : c / (2 * Real.log ((a:ℝ)*b)) = (c / Real.log ((a:ℝ)*b))/2 := by ring
  rw [ht] at hh ⊢
  have hc' : 0 < c / Real.log ((a:ℝ)*b) := div_pos hc hp
  have hyb : c / Real.log ((a:ℝ)*b) ≤ 1-y := (le_max_iff.mp hm).resolve_left (by linarith)
  refine ⟨hyb, by linarith, le_trans ?_ hyb⟩
  apply div_le_div_of_nonneg_left hc.le hp
  rw [Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_le_log (show 0 < (a:ℝ) by linarith) (show (a:ℝ) ≤ Q by exact_mod_cast haQ)
  have h2 := Real.log_le_log (show 0 < (b:ℝ) by linarith) (show (b:ℝ) ≤ Q by exact_mod_cast hbQ)
  linarith
