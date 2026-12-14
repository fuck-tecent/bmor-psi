import Mathlib

namespace Conjectures.Goldbach.SynthB51LangTrotterVsSerreChebotarevDensityGapAux

theorem lt (C_LT C_S delta X : ℝ) (hCL : 0 < C_LT) (hCS : 0 < C_S) (hX : Real.exp 1 < X) :
    0 < C_LT * Real.sqrt X / Real.log X ∧ 0 < C_S * X / (Real.log X) ^ (1 + delta) ∧
    (C_LT * Real.sqrt X / Real.log X < C_S * X / (Real.log X) ^ (1 + delta) ↔
      (C_LT / C_S) * (Real.log X) ^ delta < Real.sqrt X) ∧
    (C_S * X / (Real.log X) ^ (1 + delta)) / (C_LT * Real.sqrt X / Real.log X) =
      (C_S / C_LT) * (Real.sqrt X / (Real.log X) ^ delta) := by
  have hX0 : 0 < X := lt_trans (Real.exp_pos 1) hX
  have hL1 : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX0).mpr hX
  have hL : 0 < Real.log X := by linarith
  have hp : 0 < (Real.log X) ^ delta := Real.rpow_pos_of_pos hL _
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have e : (Real.log X) ^ (1 + delta) = Real.log X * (Real.log X) ^ delta := by
    rw [Real.rpow_add hL, Real.rpow_one]
  rw [e]
  generalize (Real.log X) ^ delta = p at hp ⊢
  generalize Real.log X = L at hL ⊢
  generalize Real.sqrt X = s at hs hss ⊢
  subst hss
  have n1 := hCL.ne'
  have n2 := hCS.ne'
  have n3 := hL.ne'
  have n4 := hp.ne'
  have n5 := hs.ne'
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hL (mul_pos hL hp), div_mul_eq_mul_div, div_lt_iff₀ hCS]
    constructor
    · intro h
      have h' : (s * L) * (C_LT * p) < (s * L) * (s * C_S) := by linarith
      exact lt_of_mul_lt_mul_left h' (mul_pos hs hL).le
    · intro h
      have h' := mul_lt_mul_of_pos_left h (mul_pos hs hL)
      linarith
  · field_simp <;> ring

end Conjectures.Goldbach.SynthB51LangTrotterVsSerreChebotarevDensityGapAux

theorem Conjectures.Goldbach.SynthB51LangTrotterVsSerreChebotarevDensityGap : (letI := Classical.propDecidable;
∀ (C_LT C_S delta X : ℝ),
  0 < C_LT → 0 < C_S → 0 < delta → Real.exp 1 < X →
  let L_LT : ℝ := C_LT * Real.sqrt X / Real.log X
  let L_S : ℝ := C_S * X / (Real.log X) ^ (1 + delta)
  0 < L_LT ∧ 0 < L_S ∧
  (L_LT < L_S ↔ (C_LT / C_S) * (Real.log X) ^ delta < Real.sqrt X) ∧
  L_S / L_LT = (C_S / C_LT) * (Real.sqrt X / (Real.log X) ^ delta)) := by
  intro C_LT C_S delta X hCL hCS hd hX L_LT L_S
  exact Conjectures.Goldbach.SynthB51LangTrotterVsSerreChebotarevDensityGapAux.lt C_LT C_S delta X hCL hCS hX
