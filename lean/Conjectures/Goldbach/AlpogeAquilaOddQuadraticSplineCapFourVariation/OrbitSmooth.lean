import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralOperator
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileDerivative

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def orbitSlope (u v : RealL2) : Prop :=
  ∀ t, HasDerivAt (fun x ↦ translateL x u) (translateL t v) t

def diffL (a : ℝ) (u : RealL2) : RealL2 := u-translateL a u

theorem diffL_eq_step {f : ℝ → ℝ} (hf : MemLp f 2) (a : ℝ) :
    diffL a (hf.toLp f) = (memLp_step hf a).toLp (stepDiff a f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (translateL a (hf.toLp f)), hf.coeFn_toLp,
    translateL_ae hf a,(memLp_step hf a).coeFn_toLp] with x h₀ h₁ h₂ h₃
  change (hf.toLp f-translateL a (hf.toLp f) : RealL2) x = _
  rw [h₀,Pi.sub_apply,h₁,h₂,h₃]
  rfl

theorem orbitSlope_map {u v : RealL2} (h : orbitSlope u v) (A : RealL2 →L[ℝ] RealL2)
    (hA : ∀ t f, A (translateL t f) = translateL t (A f)) : orbitSlope (A u) (A v) := by
  intro t
  have hd := A.hasFDerivAt.comp_hasDerivAt t (h t)
  simpa only [Function.comp_def,hA] using hd

theorem orbitSlope_translate {u v : RealL2} (h : orbitSlope u v) (a : ℝ) :
    orbitSlope (translateL a u) (translateL a v) := by
  apply orbitSlope_map h
  intro t f
  rw [← translateL_add,← translateL_add,add_comm]

theorem orbitSlope_diff {u v : RealL2} (h : orbitSlope u v) (a : ℝ) :
    orbitSlope (diffL a u) (diffL a v) := by
  intro t
  exact (by simpa only [diffL,map_sub,Pi.sub_def] using (h t).sub (orbitSlope_translate h a t))

theorem orbitSlope_spectral {u v : RealL2} (hu : orbitSlope u v) (s : ℝ) :
    orbitSlope (spectralMap s u) (spectralMap s v) :=
  orbitSlope_map hu _ (spectralMap_translate s)

theorem orbitSlope_lipschitz {u v : RealL2} (h : orbitSlope u v) (a b : ℝ) :
    ‖translateL a u-translateL b u‖ ≤ ‖v‖*|a-b| := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := a)
    (fun t _ ↦ h t) ((translateL_cont v).intervalIntegrable _ _)
  rw [← he]
  have hb := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) (a := b) (b := a)
    (f := fun x ↦ translateL x v) (g := fun _ ↦ ‖v‖)
    (ae_of_all _ (fun x ↦ (translateL_norm _ _).le)) intervalIntegrable_const
  simpa only [intervalIntegral.integral_const,smul_eq_mul,abs_mul,abs_norm,mul_comm] using hb

theorem orbitSlope_difference_bound {u v : RealL2} (h : orbitSlope u v) (a : ℝ) :
    ‖diffL a u‖ ≤ |a| *‖v‖ := by
  simpa only [diffL,translateL_zero,zero_sub,abs_neg,mul_comm] using orbitSlope_lipschitz h 0 a

theorem orbit_double_difference {u v w : RealL2} (h₁ : orbitSlope u v) (h₂ : orbitSlope v w)
    (a b : ℝ) : ‖diffL a (diffL b u)‖ ≤ |a| *|b| *‖w‖ := by
  apply (orbitSlope_difference_bound (orbitSlope_diff h₁ b) a).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (orbitSlope_difference_bound h₂ b) (abs_nonneg _)

theorem orbit_square_error {u v w : RealL2} (h₁ : orbitSlope u v) (h₂ : orbitSlope v w) :
    quadError (fun t ↦ translateL t u) (fun t ↦ translateL t v) ‖w‖ :=
  quadError_of_slope (translateL_cont _) h₁ (orbitSlope_lipschitz h₂)

theorem spectral_diff (s a : ℝ) (u : RealL2) :
    spectralMap s (diffL a u) = diffL a (spectralMap s u) := by
  rw [diffL,map_sub,spectralMap_translate]
  rfl

namespace Fit

def Bvec : RealL2 := B_memLp.toLp B
def B1vec : RealL2 := B1_memLp.toLp B1
def B2vec : RealL2 := B2_memLp.toLp B2

theorem Bvec_slope : orbitSlope Bvec B1vec :=
  translation_deriv B_memLp B1_memLp B1_bounded B_integral

theorem B1vec_slope : orbitSlope B1vec B2vec :=
  translation_deriv B1_memLp B2_memLp B2_bounded B1_integral

end Fit
end AquilaSpline
