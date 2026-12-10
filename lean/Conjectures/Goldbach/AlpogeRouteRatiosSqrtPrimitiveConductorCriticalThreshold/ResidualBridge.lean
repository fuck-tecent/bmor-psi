import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Threshold
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

namespace RatiosThreshold

theorem off_diagonal_model {a b : ℂ} (hab : a+b≠1) (ζ P : ℂ → ℂ)
    (count H B D : ℂ) :
    let g := fun z : ℂ => if z=1 then 1 else (z-1)*ζ z
    let Z := fun z : ℂ => g z*P z
    (count*Z (a+b)*B-H*Z (2-a-b)*D)/(a+b-1) =
    count*(ζ (a+b)*P (a+b))*B + H*(ζ (2-a-b)*P (2-a-b))*D := by
  intro g Z
  have h' : 2-a-b ≠ 1 := by intro e; apply hab; linear_combination -e
  simp only [Z,g,ite_eq_right hab,ite_eq_right h']
  field_simp [sub_ne_zero.mpr hab]
  ring

theorem residual_coarse_of_model {q T j D C : ℝ} (hq : 1 ≤ q)
    (hT : 0 ≤ T) (hj : 0 ≤ j) (hC : 0 ≤ C)
    (ar br : ℝ) (ha : 3/8 ≤ ar) (hb : 3/8 ≤ br)
    (R M : ℂ)
    (hR : ‖R‖ ≤ 36*D^2*q^(3-ar-br+j)*(2+T)^j*(1+T)^2)
    (hM : ‖M‖ ≤ C*q^6*(4+4*T)^32) :
    ‖R-M‖ ≤ (36*D^2+C)*q^(max 6 (9/4+j))*(4+4*T)^(max 32 (j+2)) := by
  let p : ℝ := max 6 (9/4+j)
  let k : ℝ := max 32 (j+2)
  let Y := 4+4*T
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hq' : 0 < q := by linarith
  have hyp : 0 < Y := by linarith
  have hq₁ : q^(3-ar-br+j) ≤ q^p :=
    Real.rpow_le_rpow_of_exponent_le hq (le_trans (by linarith : 3-ar-br+j ≤ 9/4+j) (le_max_right ..))
  have hq₂ : q^6 ≤ q^p := by
    rw [← Real.rpow_ofNat q 6]
    exact Real.rpow_le_rpow_of_exponent_le hq (le_max_left ..)
  have hY₁ : (2+T)^j*(1+T)^2 ≤ Y^k := by
    calc
      _ ≤ Y^j*Y^(2:ℕ) := by
        apply mul_le_mul (Real.rpow_le_rpow (by positivity) (by dsimp [Y]; linarith) hj) _
          (sq_nonneg _) (Real.rpow_nonneg hyp.le _)
        exact pow_le_pow_left₀ (by positivity) (by dsimp [Y]; linarith) _
      _ = Y^(j+2) := by rw [Real.rpow_add hyp,Real.rpow_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (le_max_right ..)
  have hY₂ : Y^32 ≤ Y^k := by
    rw [← Real.rpow_ofNat Y 32]
    exact Real.rpow_le_rpow_of_exponent_le hY (le_max_left ..)
  have one := mul_le_mul hq₁ hY₁ (by positivity) (Real.rpow_nonneg hq'.le p)
  have two := mul_le_mul hq₂ hY₂ (by positivity) (Real.rpow_nonneg hq'.le p)
  have ra := hR.trans (show _ ≤ 36*D^2*(q^p*Y^k) by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left one
      (by positivity : 0 ≤ 36*D^2))
  have ma := hM.trans (show _ ≤ C*(q^p*Y^k) by
    calc
      _ = C*(q^6*Y^32) := by dsimp [Y]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left two hC)
  calc
    _ ≤ ‖R‖+‖M‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add ra ma
    _ = _ := by change _ = (36*D^2+C)*q^p*Y^k; ring

end RatiosThreshold
