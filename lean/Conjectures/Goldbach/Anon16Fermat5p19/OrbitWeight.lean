import Conjectures.Goldbach.Anon16Fermat5p19.OrbitSum
import Conjectures.Goldbach.Anon16Fermat5p19.LogMellin

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open MeasureTheory
open scoped nonZeroDivisors Classical Real Topology ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {J : IntIdeal K}

lemma unitSum_cont (I : RelIdeals J) (s : ℂ) (u : unitLattice K) :
    Continuous (fun p => unitSum I s p u) := by
  have hc (v : InfinitePlace K) : Continuous (fun p : ℝ × logSpace K =>
    coord (u.val + p.2) v) := (coord_cont v).comp (continuous_const.add continuous_snd)
  unfold unitSum orbitKernel archTerm scal
  dsimp only
  fun_prop

lemma perSum_meas (I : RelIdeals J) (s : ℂ) : Measurable (perSum I s) :=
  measurable_const.mul (Measurable.tsum (fun u => (unitSum_cont I s u).measurable))

lemma perSum_factor (I : RelIdeals J) (s : ℂ) (p : ℝ × logSpace K) :
    perSum I s p = Complex.exp (↑p.1*s) * perSum I 0 p := by
  unfold perSum unitSum orbitKernel
  simp only [mul_zero,Complex.exp_zero,one_mul,tsum_mul_left]
  exact mul_left_comm _ _ _

lemma perSum_nonneg (I : RelIdeals J) (p : ℝ × logSpace K) : 0 ≤ perSum I 0 p := by
  unfold perSum unitSum orbitKernel
  simp only [mul_zero,Complex.exp_zero,one_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg (fun u => archTerm_nonneg _ _))

lemma coe_norm_perSum (I : RelIdeals J) (s : ℂ) (p : ℝ × logSpace K) :
    (‖perSum I s p‖ : ℂ) = perSum I s.re p := by
  rw [perSum_factor I s p,perSum_factor I s.re p,norm_mul,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,coe_norm_of_nonneg (perSum_nonneg I p)]

lemma absSum_eq (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) :
    ∑' I : RelIdeals J, ‖perSum I s p‖ = ‖logTheta J s p‖ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  simp_rw [coe_norm_perSum]
  rw [(perSum_has J s.re p).tsum_eq]
  unfold logTheta
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,
    coe_norm_of_nonneg (coneTheta_sub_nonneg _ _ _)]

lemma absSum_le (I : RelIdeals J) (s : ℂ) (p : ℝ × logSpace K) :
    ‖perSum I s p‖ ≤ ‖logTheta J s p‖ := by
  rw [← absSum_eq]
  exact (perSum_has J s p).summable.norm.le_tsum I (fun i _ => norm_nonneg _)

abbrev stripMeasure (K : Type*) [Field K] [NumberField K] : Measure (ℝ × logSpace K) :=
  (volume : Measure ℝ).prod (volume.restrict (Angle.dom K))

lemma integral_perSum_has (J : IntIdeal K) (s : ℂ) (hs : Integrable (logTheta J s) (stripMeasure K)) :
    HasSum (fun I : RelIdeals J => ∫ p, perSum I s p ∂stripMeasure K)
      (∫ p, logTheta J s p ∂stripMeasure K) := by
  letI := rel_countable J
  refine hasSum_integral_of_dominated_convergence (fun I p => ‖perSum I s p‖)
    (fun I => (perSum_meas I s).aestronglyMeasurable) (fun _ => .of_forall (fun _ => le_rfl))
    (.of_forall (fun p => (perSum_has J s p).summable.norm)) ?_ (.of_forall (perSum_has J s))
  simp_rw [absSum_eq]
  exact hs.norm

end
end Fermat519.Mixed
