import Conjectures.Tfc.Tf022Part01.CriticalMass
import Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
open TfcTf000 MeasureTheory Set
namespace CriticalScale
theorem radial_moment_bound {N : ℕ} {t B : ℝ} (ht : 0<t) {f : Profile N}
    (hnn : ∀ x, 0≤f x) (hm : ∀ {x y}, ‖x‖≤‖y‖ → f y≤f x)
    (hi : Integrable (absPow t f) (lebesgue N)) (hB : localLq t f≤B) {x : Space N} (hx : x≠0) :
    f x ≤ (B/AlphaZero.unitVolume N)^t⁻¹*‖x‖^(-((N:ℝ)/t)) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let R := ‖x‖
  have hR : 0<R := norm_pos_iff.mpr hx
  let D := Metric.ball (0 : Space N) R
  have hconst : Integrable (D.indicator (fun _ : Space N => f x^t)) (lebesgue N) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hle : ∀ y, D.indicator (fun _ => f x^t) y ≤ absPow t f y := by
    intro y
    by_cases hy : y∈D
    · rw [indicator_of_mem hy]
      change f x^t≤|f y|^t
      rw [abs_of_nonneg (hnn y)]
      exact Real.rpow_le_rpow (hnn x) (hm (le_of_lt (by simpa [D,R] using hy : ‖y‖<‖x‖))) ht.le
    · rw [indicator_of_notMem hy]; exact Real.rpow_nonneg (abs_nonneg _) _
  have h := (integral_mono hconst hi hle).trans hB
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,CriticalProfile.ball_real_eq hR] at h
  let A := AlphaZero.unitVolume N
  have hA : 0<A := AlphaZero.unitVolume_pos N
  have hmul : f x ^ t * R^N ≤ B/A := (le_div_iff₀ hA).2 (by simpa only [A,mul_assoc,mul_left_comm,mul_comm] using h)
  have hh := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hnn x) _) (pow_nonneg hR.le _)) hmul (inv_nonneg.mpr ht.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (hnn x) _) (pow_nonneg hR.le _),Real.rpow_rpow_inv (hnn x) ht.ne',
    ← Real.rpow_natCast R N,←Real.rpow_mul hR.le,←div_eq_mul_inv] at hh
  rw [Real.rpow_neg (norm_nonneg x),← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).2 hh
end CriticalScale
