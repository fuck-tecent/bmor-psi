import Conjectures.Tfc.Route256.Reconstruct
import Conjectures.Tfc.Route254.Stereo
namespace GroundTilt
open MeasureTheory TfcRoute251
theorem amplitude_moments (c : Fin 5 → ℝ) (m : ℕ) :
    Integrable (fun x : X3 => amplitude c x ^ (3+m)) ∧
    ∫ x : X3, amplitude c x^(3+m) =
      250*Real.pi^2*∫ t : I, vI t^m * (Route256Part02Helpers.YYFun c t)^(3+m) ∂μI := by
  have hv : Continuous vI := by unfold vI; fun_prop
  have hy := Route256Part02Helpers.continuous_YY_t c
  have h := Route254Helpers.integral_vf3_comp_tp ((hv.pow m).mul (hy.pow (3+m)))
  change Integrable (fun x : X3 => (vfFun x)^3*(vI (tpFun x)^m*Route256Part02Helpers.YYFun c (tpFun x)^(3+m))) ∧
    (∫ x : X3, (vfFun x)^3*(vI (tpFun x)^m*Route256Part02Helpers.YYFun c (tpFun x)^(3+m))) = _ at h
  have he (x : X3) : (vfFun x)^3*(vI (tpFun x)^m*Route256Part02Helpers.YYFun c (tpFun x)^(3+m)) = amplitude c x^(3+m) := by
    rw [v_tp,amplitude,mul_pow,pow_add (vfFun x)]
    ring
  simp_rw [he] at h
  exact h
theorem two_masses (c : Fin 5 → ℝ) :
    (∫ x : X3, |amplitude c x^2|^2) = Route256Part02Helpers.AFun c ∧
    (∫ x : X3, |amplitude c x^2|^(4:ℝ)) = Route256Part02Helpers.BFun c := by
  have h1 := (amplitude_moments c 1).2
  have h5 := (amplitude_moments c 5).2
  have hab (x : X3) : |amplitude c x ^ 2| = amplitude c x ^ 2 := abs_of_nonneg (sq_nonneg _)
  simp_rw [hab]
  constructor
  · simp_rw [←pow_mul]
    simp only [pow_one] at h1
    exact h1
  · norm_cast
    simp_rw [←pow_mul]
    exact h5
end GroundTilt
