import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison.Angular_AngularAlgebra

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 







noncomputable section

open Filter Asymptotics

namespace CubicFirstMoment

 
theorem powerSaving_isLittleO {δ : ℝ} (hδ : 0 < δ) :
    (fun X : ℝ => X ^ (5 / 6 - δ : ℝ)) =o[atTop] firstMomentScale := by
  let multiplier : ℝ → ℝ := fun X => X ^ (5 / 6 - δ : ℝ) / Real.log X
  have h := (isLittleO_log_rpow_atTop hδ).mul_isBigO
    (isBigO_refl multiplier atTop)
  apply h.congr'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    dsimp [multiplier]
    field_simp [(Real.log_pos hX).ne']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    dsimp [multiplier, firstMomentScale]
    rw [← mul_div_assoc, ← Real.rpow_add (by linarith : 0 < X)]
    congr 2
    ring

 

theorem isLittleO_of_powerSaving {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (hf : f =O[atTop] (fun X : ℝ => X ^ (5 / 6 - δ : ℝ))) :
    f =o[atTop] firstMomentScale :=
  hf.trans_isLittleO (powerSaving_isLittleO hδ)

 

theorem truncationError_le {X ε ρ : ℝ} (hX : 1 ≤ X) (hρ : ρ ≤ 5 / 6) :
    X ^ ε * (1 + X / X ^ (1 / 6 + ρ : ℝ)) ≤
      2 * X ^ (5 / 6 - (ρ - ε) : ℝ) := by
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hpow : X / X ^ (1 / 6 + ρ : ℝ) = X ^ (5 / 6 - ρ : ℝ) := by
    calc
      X / X ^ (1 / 6 + ρ : ℝ) =
          X ^ (1 : ℝ) / X ^ (1 / 6 + ρ : ℝ) := by rw [Real.rpow_one]
      _ = X ^ (1 - (1 / 6 + ρ) : ℝ) := (Real.rpow_sub hX₀ _ _).symm
      _ = X ^ (5 / 6 - ρ : ℝ) := by congr 1; ring
  rw [hpow]
  have h₁ : (1 : ℝ) ≤ X ^ (5 / 6 - ρ : ℝ) :=
    Real.one_le_rpow hX (by linarith)
  have hε : 0 ≤ X ^ ε := Real.rpow_nonneg hX₀.le ε
  have hmul : X ^ ε * X ^ (5 / 6 - ρ : ℝ) =
      X ^ (5 / 6 - (ρ - ε) : ℝ) := by
    rw [← Real.rpow_add hX₀]
    congr 1
    ring
  nlinarith [mul_le_mul_of_nonneg_left h₁ hε]

 

theorem truncationError_isLittleO {ε ρ : ℝ} (hερ : ε < ρ) (hρ : ρ ≤ 5 / 6) :
    (fun X : ℝ => X ^ ε * (1 + X / X ^ (1 / 6 + ρ : ℝ)))
      =o[atTop] firstMomentScale := by
  apply isLittleO_of_powerSaving (sub_pos.mpr hερ)
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact truncationError_le hX hρ

end CubicFirstMoment

end

end OAI
