import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralTarget
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Diagonal
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SmallFactors

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace Fit

def physical (F : ℝ → ℝ) (x : ℝ) := eps*F ((x-1/2)/eps)

def width (R : ℝ) := 16*eps+(1-R)/2

theorem eps_pos : 0 < eps := by norm_num [eps]

theorem physical_step (F : ℝ → ℝ) (v : ℝ) : stepDiff (eps*v) (physical F) = physical (stepDiff v F) := by
  funext x
  simp only [stepDiff,physical]
  rw [show (x+eps*v-1/2)/eps = (x-1/2)/eps+v by field_simp [eps_pos.ne']; ring]
  ring

theorem step_comm (F : ℝ → ℝ) (x s : ℝ) : stepDiff x (stepDiff s F) = stepDiff s (stepDiff x F) := by
  funext y
  simp only [stepDiff,show y+x+s = y+s+x by ring]
  ring

theorem physical_square (F : ℝ → ℝ) : fullSq (physical F) = eps^3*fullSq F := by
  have hv := Measure.integral_comp_inv_mul_left (fun y ↦ (F y)^2) eps
  rw [abs_of_pos eps_pos,smul_eq_mul] at hv
  have ht := integral_add_right_eq_self (μ := volume) (fun x ↦ (F (eps⁻¹*x))^2) (-(1/2:ℝ))
  change (∫ x, (eps*F ((x-1/2)/eps))^2) = eps^3*(∫ y, (F y)^2)
  simp_rw [mul_pow,div_eq_inv_mul,sub_eq_add_neg]
  simp only [div_eq_inv_mul] at ht
  rw [integral_const_mul,ht,hv]
  ring

theorem physical_spectral (F : ℝ → ℝ) (s : ℝ) :
    spectralValue (eps*s) (physical F) = physical (spectralValue s F) := by
  funext x
  simp only [spectralValue,physical]
  have he (z : ℝ) : unitQ z*(eps*F ((x+eps*s*z-1/2)/eps)) =
      eps*(unitQ z*F ((x-1/2)/eps+s*z)) := by
    rw [show (x+eps*s*z-1/2)/eps = (x-1/2)/eps+s*z by field_simp [eps_pos.ne']; ring]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  ring

theorem profile_test : intervalTest profile (1/2-width 1) (1/2+width 1) := by
  have h : width 1 = 16*eps := by unfold width; ring
  rw [h]
  exact intervalTest.of_continuous (by have := eps_pos; linarith) profile_contDiff.continuous profile_support_tight

theorem test_step {m : ℕ} {R : ℝ} {f : ℝ → ℝ} (hf : intervalTest f (R/2-width R) (R/2+width R))
    (hr : reflects m R f) {v : ℝ} (hv : 0 ≤ v) :
    intervalTest (stepDiff v f) ((R-v)/2-width (R-v)) ((R-v)/2+width (R-v)) ∧
      reflects (m+1) (R-v) (stepDiff v f) := by
  refine ⟨⟨hf.field.step _,?_⟩,reflects_step hr _⟩
  rw [show (R-v)/2 - width (R-v) = R/2-width R-v by unfold width; ring,
    show (R-v)/2+width (R-v) = R/2+width R by unfold width; ring]
  exact step_support hv hf.support

theorem profile_reflects : reflects 0 1 profile := by
  intro x
  simpa using profile_odd x

theorem width_range {R : ℝ} (h : 499/500 ≤ R) (h' : R ≤ 1) :
    499/1000 ≤ R/2 ∧ R/2 ≤ 1/2 ∧ 0 ≤ width R ∧ width R ≤ 21/5000 := by
  unfold width eps
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

theorem localError_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ localError c := by unfold localError; positivity

theorem spectralSize_nonneg (s : ℝ) (F : ℝ → ℝ) : 0 ≤ spectralSize s F := Real.sqrt_nonneg _

theorem spectrum_physical {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) :
    fullSq (spectralValue (eps*s) (physical F)) + localError (eps*s)*fullSq (physical F) =
      eps^3*(spectralSize s F)^2 := by
  rw [physical_spectral,physical_square,physical_square,spectralSize,Real.sq_sqrt]
  · change _ = eps^3*(fullSq (spectralValue s F)+localError (eps*s)*fullSq F)
    ring
  · exact add_nonneg (fullSq_nonneg _) (mul_nonneg (localError_nonneg (mul_nonneg eps_pos.le hs.le)) (fullSq_nonneg _))

end Fit
end AquilaSpline
