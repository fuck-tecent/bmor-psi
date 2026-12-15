import Conjectures.Goldbach.Anon16Fermat5p19.LogMellin
import Conjectures.Goldbach.Anon16Fermat5p19.OrbitDef

namespace Fermat519.Mixed
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical Real ComplexOrder
variable {K : Type*} [Field K] [NumberField K]

lemma coe_norm_logTheta (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) :
    (‖logTheta J s p‖ : ℂ) = logTheta J (s.re:ℂ) p := by
  unfold logTheta
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    coe_norm_of_nonneg (coneTheta_sub_nonneg _ _ _)]

lemma continuous_logTheta (J : IntIdeal K) (s : ℂ) : Continuous (logTheta J s) := by
  let g : ℝ × logSpace K → ℝ × logSpace K := fun p => (Real.exp p.1, p.2)
  have hg : Continuous g := continuous_fst.rexp.prodMk continuous_snd
  have h := (coneTheta_joint (liftJ J)).comp_continuous hg
    (fun p => ⟨Real.exp_pos p.1, Set.mem_univ p.2⟩)
  have h' : Continuous (fun p : ℝ × logSpace K => Complex.exp (↑p.1 * s)) := by fun_prop
  exact h'.mul (h.sub (continuous_const (y := (1:ℂ))))

lemma integral_logTheta_slice (J : IntIdeal K) (s : ℂ) (r : ℝ) :
    (∫ x in Angle.dom K, logTheta J s (r,x)) =
      (volume.real (Angle.dom K) : ℂ) * (Complex.exp (↑r*s) *
        (classTheta (ClassGroup.mk0 J) (Real.exp r) - 1)) := by
  have he := Angle.avg_sub (coneTheta_continuous (liftJ J) (Real.exp r))
    (continuous_const (y := (1:ℂ)))
  rw [Angle.avg_const, ← fracTheta, ← classTheta_mk, liftJ, ClassGroup.mk_mk0] at he
  simp only [logTheta, integral_const_mul]
  rw [← he, Angle.avg, mul_left_comm (volume.real (Angle.dom K):ℂ),
    ← mul_assoc (volume.real (Angle.dom K):ℂ), mul_inv_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr (Angle.vol_pos K).ne'

lemma integral_norm_logTheta_slice (J : IntIdeal K) (s : ℂ) (r : ℝ) :
    (∫ x in Angle.dom K, ‖logTheta J s (r,x)‖) =
      volume.real (Angle.dom K) *
        ‖Complex.exp (↑r*s) * (classTheta (ClassGroup.mk0 J) (Real.exp r) - 1)‖ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, coe_norm_classTheta]
  simp_rw [coe_norm_logTheta]
  exact integral_logTheta_slice J (s.re:ℂ) r

theorem integrable_logTheta (J : IntIdeal K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (logTheta J s) ((volume : Measure ℝ).prod (volume.restrict (Angle.dom K))) := by
  refine (integrable_prod_iff (continuous_logTheta J s).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Filter.Eventually.of_forall fun r =>
      Angle.integrable_dom ((continuous_logTheta J s).comp (continuous_const.prodMk continuous_id))
  simp_rw [integral_norm_logTheta_slice]
  exact (integrable_classTheta (ClassGroup.mk0 J) hs).norm.const_mul _

theorem integral_logTheta (J : IntIdeal K) {s : ℂ} (hs : 1 < s.re) :
    (∫ p, logTheta J s p ∂((volume : Measure ℝ).prod (volume.restrict (Angle.dom K)))) =
      ↑(volume.real (Angle.dom K)) * mellin (fun y => classTheta (ClassGroup.mk0 J) y - 1) s := by
  rw [integral_prod _ (integrable_logTheta J hs), mellin_classTheta]
  simp_rw [integral_logTheta_slice, integral_const_mul]

end
end Fermat519.Mixed
