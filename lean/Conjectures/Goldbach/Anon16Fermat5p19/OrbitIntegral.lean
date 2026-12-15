import Conjectures.Goldbach.Anon16Fermat5p19.OrbitWeight
import Conjectures.Goldbach.Anon16Fermat5p19.LogProduct

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory
open scoped nonZeroDivisors Classical Real Topology
variable {K : Type*} [Field K] [NumberField K] {J : IntIdeal K}

lemma integral_perSum (I : RelIdeals J) {s : ℂ} (hs : 1 < s.re) :
    (∫ p, perSum I s p ∂stripMeasure K) =
      (torsionOrder K:ℂ) * ∫ p, orbitKernel (liftJ J) s (orbitGen I) p := by
  have h : Integrable (perSum I s) (stripMeasure K) :=
    (integrable_logTheta J hs).mono (perSum_meas I s).aestronglyMeasurable
      (.of_forall (absSum_le I s))
  have h' := integrable_orbitKernel (liftJ J) (zero_lt_one.trans hs) (orbitGen_ne' I)
  rw [Measure.volume_eq_prod] at h'
  rw [integral_prod _ h,Measure.volume_eq_prod,integral_prod _ h',← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h'.prod_right_ae] with r hr
  unfold perSum
  rw [integral_const_mul,← Angle.unfold_periodized hr]
  rfl

def classVolume (K : Type*) [Field K] [NumberField K] : ℝ :=
  (torsionOrder K:ℝ) * logJac K / volume.real (Angle.dom K)

def classScale (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (classVolume K:ℂ) * (↑(Real.sqrt |(NumberField.discr K:ℝ)|):ℂ)^s * gammaProd K s

lemma classVolume_pos (K : Type*) [Field K] [NumberField K] : 0 < classVolume K :=
  div_pos (mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) (logJac_pos K)) (Angle.vol_pos K)

lemma classScale_ne_zero (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    classScale K s ≠ 0 := by
  have hD : 0 < Real.sqrt |(NumberField.discr K:ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (classVolume_pos K).ne')
    (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hD.ne'))))
    (gammaProd_ne_zero K hs)

lemma integral_perSum_value (I : RelIdeals J) {s : ℂ} (hs : 1 < s.re) :
    (↑(volume.real (Angle.dom K)):ℂ)⁻¹ * (∫ p, perSum I s p ∂stripMeasure K) =
      classScale K s * ((I.val.val.absNorm:ℂ)^(-s)) := by
  rw [integral_perSum I hs,integral_orbitKernel (liftJ J) (zero_lt_one.trans hs)
    (orbitGen_ne' I),orbitGen_ratio,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _),
    Complex.ofReal_natCast,Complex.cpow_neg,classScale,classVolume,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,div_eq_mul_inv,div_eq_mul_inv]
  ring

lemma hasSum_class (J : IntIdeal K) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : RelIdeals J => classScale K s * ((I.val.val.absNorm:ℂ)^(-s)))
      (mellin (fun y => classTheta (ClassGroup.mk0 J) y - 1) s) := by
  have h := (integral_perSum_has J s (integrable_logTheta J hs)).mul_left
    (↑(volume.real (Angle.dom K)):ℂ)⁻¹
  unfold stripMeasure at h
  rw [integral_logTheta J hs,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Angle.vol_pos K).ne')] at h
  exact h.congr_fun fun I => (integral_perSum_value I hs).symm

end
end Fermat519.Mixed
