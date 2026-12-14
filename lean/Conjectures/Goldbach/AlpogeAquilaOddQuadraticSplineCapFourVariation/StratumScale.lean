import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Physical

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace Fit

def eventBound (c R : ℝ) :=
  (normalizer (4/3)*(359/1000)/2)*principal (4/3) c R

def weightBound (s : ℝ) (F : ℝ → ℝ) := spectrumConstant*s^(-(17/12):ℝ)*spectralSize s F

theorem eventBound_nonneg {c R : ℝ} (hc : 0 < c) (hR : 0 < R) : 0 ≤ eventBound c R := by
  have h := (normalizer_pos (by norm_num : (0:ℝ) < 4/3)).le
  have h' := (principal_pos (a := 4/3) hc hR).le
  unfold eventBound
  positivity

theorem root_ofReal {v : ℝ} (hv : 0 ≤ v) : root (ENNReal.ofReal v) = ENNReal.ofReal (Real.sqrt v) := by
  rw [Real.sqrt_eq_rpow,root,ENNReal.ofReal_rpow_of_nonneg hv (by norm_num)]

theorem sqrt_eventBound {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Real.sqrt (eventBound c R) =
      Real.sqrt (normalizer (4/3)*(359/1000)/2)*c^(-(2/3):ℝ)*R^(1/6:ℝ) := by
  unfold eventBound principal
  have hn := (normalizer_pos (by norm_num : (0:ℝ) < 4/3)).le
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
  have h (x : ℝ) (hx : 0 ≤ x) (p : ℝ) : Real.sqrt (x^p) = x^(p*(1/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  rw [h c hc.le,h R hR.le]
  norm_num
  ring

theorem sqrt_energy {c R X : ℝ} (hc : 0 < c) (hR : 0 < R) (hX : 0 ≤ X) :
    Real.sqrt (coreConstant (3/4) c (R/2)*(eps^3*X^2)) =
      normalizer (3/4)*c^(-(3/4):ℝ)*(R/2)^(-(1/4):ℝ)*eps^(3/2:ℝ)*X := by
  have h₀ := (normalizer_pos (by norm_num : (0:ℝ) < 3/4)).le
  have h₁ := (principal_pos (a := 3/4) hc (half_pos hR)).le
  rw [coreConstant,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg h₀ h₁),
    Real.sqrt_mul (pow_nonneg eps_pos.le _),Real.sqrt_sq hX,principal]
  have he : Real.sqrt (eps^3) = eps^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast eps 3,← Real.rpow_mul eps_pos.le]
    norm_num
  rw [he,show (3/4:ℝ)-1 = -(1/4) by norm_num]
  ring

theorem scale_collapse {s : ℝ} (hs : 0 < s) :
    (eps*s)^(-(2/3):ℝ)*(eps*s)^(-(3/4):ℝ)*eps^(3/2:ℝ) = eps^(1/12:ℝ)*s^(-(17/12):ℝ) := by
  rw [← Real.rpow_add (mul_pos eps_pos hs),show -(2/3:ℝ)+ -(3/4) = -(17/12) by norm_num,Real.mul_rpow eps_pos.le hs.le]
  rw [mul_right_comm,← Real.rpow_add eps_pos]
  norm_num

theorem scale_constants {R s X : ℝ} (hr : 499/500 ≤ R) (hR : R ≤ 1) (hs : 0 < s) (hX : 0 ≤ X) :
    Real.sqrt (eventBound (eps*s) R)*Real.sqrt (coreConstant (3/4) (eps*s) (R/2)*(eps^3*X^2)) ≤
      spectrumConstant*s^(-(17/12):ℝ)*X := by
  have pr : 0 < R := by linarith
  have pc := mul_pos eps_pos hs
  have he := Real.rpow_le_one pr.le hR (by norm_num : (0:ℝ) ≤ 1/6)
  have hg : (R/2)^(-(1/4):ℝ) ≤ (2/(499/500:ℝ))^(1/4:ℝ) := by
    rw [Real.rpow_neg (half_pos pr).le,← Real.inv_rpow (half_pos pr).le,show (R/2)⁻¹ = 2/R by field_simp]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr) (by norm_num)
  rw [sqrt_eventBound pc pr,sqrt_energy pc pr hX]
  let D := Real.sqrt (normalizer (4/3)*(359/1000)/2)*normalizer (3/4)
  let Y := (eps*s)^(-(2/3):ℝ)*(eps*s)^(-(3/4):ℝ)*eps^(3/2:ℝ)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizer_pos (by norm_num)).le
  have hY : 0 ≤ Y := by rw [show Y = _ from scale_collapse hs]; exact mul_nonneg (Real.rpow_nonneg eps_pos.le _) (Real.rpow_nonneg hs.le _)
  calc
    _ = D*Y*(R^(1/6:ℝ)*(R/2)^(-(1/4):ℝ))*X := by dsimp only [D,Y]; ring
    _ ≤ D*Y*(1*(2/(499/500:ℝ))^(1/4:ℝ))*X := by
      apply mul_le_mul_of_nonneg_right _ hX
      exact mul_le_mul_of_nonneg_left (mul_le_mul he hg (Real.rpow_nonneg (half_pos pr).le _) zero_le_one) (mul_nonneg hD hY)
    _ = _ := by dsimp only [D,Y,spectrumConstant]; rw [scale_collapse hs]; ring

theorem weightBound_nonneg {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) : 0 ≤ weightBound s F :=
  mul_nonneg (mul_nonneg spectrumConstant_pos.le (Real.rpow_nonneg hs.le _)) (spectralSize_nonneg _ _)

theorem stratum_reduce {m : ℕ} {s R : ℝ} (hs : 0 < s) (hr : 499/500 ≤ R) (hR : R ≤ 1) {F : ℝ → ℝ}
    (hf : intervalTest (physical F) (R/2-width R) (R/2+width R)) (href : reflects m R (physical F))
    (hgeo : eventSum m (eps*s) R (R/2-width R) (R/2+width R) (4/3) ≤ ENNReal.ofReal (eventBound (eps*s) R))
    (henergy : squareMass (eps*s) R (3/4) (physical F) ≤ ENNReal.ofReal (coreConstant (3/4) (eps*s) (R/2)*
      (fullSq (spectralValue (eps*s) (physical F))+localError (eps*s)*fullSq (physical F)))) :
    floorTotal (eps*s) R (physical F) ≤ ENNReal.ofReal (weightBound s F) := by
  have h := floorTotal_cauchy m (c := eps*s) (s := 4/3) (a := 3/4) (by norm_num) (by norm_num)
    (by norm_num) hf.field.1 href hf.support
  apply h.trans
  have leRoot {x y : ℝ≥0∞} (hxy : x ≤ y) : root x ≤ root y :=
    ENNReal.rpow_le_rpow hxy (by norm_num)
  apply (mul_le_mul' (leRoot hgeo) (leRoot henergy)).trans
  rw [spectrum_physical hs]
  have pr : 0 < R := by linarith
  have pc := mul_pos eps_pos hs
  rw [root_ofReal (eventBound_nonneg pc pr),root_ofReal (mul_nonneg (coreConstant_pos (by norm_num) pc (half_pos pr)).le (mul_nonneg
    (pow_nonneg eps_pos.le _) (sq_nonneg _))),← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (scale_constants hr hR hs (spectralSize_nonneg _ _))

end Fit
end AquilaSpline
