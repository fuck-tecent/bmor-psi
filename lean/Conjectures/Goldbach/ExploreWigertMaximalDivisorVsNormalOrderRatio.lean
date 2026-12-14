import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreWigertMaximalDivisorVsNormalOrderRatio :
    (letI := Classical.propDecidable;
    ∀ x : ℝ, Real.exp (Real.exp 1) < x → let L := Real.log x;
      1 < L / (Real.log L) ^ 2 ∧
        Real.log 2 * Real.log L < Real.log 2 * (L / Real.log L) ∧
        Real.exp (Real.log 2 * Real.log L) < Real.exp (Real.log 2 * (L / Real.log L))) := by
  intro x hx
  dsimp only
  set L := Real.log x
  set t := Real.log L
  have hxpos : 0 < x := (Real.exp_pos _).trans hx
  have hL : Real.exp 1 < L := (Real.lt_log_iff_exp_lt hxpos).mpr hx
  have hLpos : 0 < L := (Real.exp_pos _).trans hL
  have ht : 0 < t := zero_lt_one.trans ((Real.lt_log_iff_exp_lt hLpos).mpr hL)
  have he : (2 : ℝ) < Real.exp 1 := calc
    _ = 1 + 1 := by norm_num
    _ < _ := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  have htan : t / 2 ≤ Real.exp (t / 2 - 1) := by
    linarith [Real.add_one_le_exp (t / 2 - 1)]
  have hlt : t < Real.exp (t / 2) := calc
    t = 2 * (t / 2) := by ring
    _ ≤ 2 * Real.exp (t / 2 - 1) := mul_le_mul_of_nonneg_left htan (by norm_num)
    _ < Real.exp 1 * Real.exp (t / 2 - 1) := mul_lt_mul_of_pos_right he (Real.exp_pos _)
    _ = Real.exp (t / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hsq : t ^ 2 < L := calc
    _ < (Real.exp (t / 2)) ^ 2 := (sq_lt_sq₀ ht.le (Real.exp_pos _).le).mpr hlt
    _ = Real.exp t := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    _ = L := Real.exp_log hLpos
  have hratio : t < L / t := (lt_div_iff₀ ht).mpr (by simpa only [pow_two] using hsq)
  have hlog : Real.log 2 * t < Real.log 2 * (L / t) :=
    mul_lt_mul_of_pos_left hratio (Real.log_pos (by norm_num))
  exact ⟨(lt_div_iff₀ (sq_pos_of_pos ht)).mpr (by simpa only [one_mul] using hsq),
    hlog, Real.exp_lt_exp.mpr hlog⟩
