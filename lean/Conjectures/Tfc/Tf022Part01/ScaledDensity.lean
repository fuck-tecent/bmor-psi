import Conjectures.Tfc.Tf022Part01.ScaleField
import Conjectures.Tfc.Tf022Part01.CenteredBall
open TfcTf000 MeasureTheory MeasureTheory.Measure Filter Set
namespace CriticalScale
theorem density_inputs {a : Parameters} {v : Profile a.N} (hg : IsGroundState a v) {R : ℝ}
    (hR : 0<R) (htail : ∀ x, R≤‖x‖ → v x=0) {M l : ℝ} (hl : 0<l)
    (hcap : ∀ᵐ x ∂lebesgue a.N, v x≤M) (hM : 0<M) :
    let w := fun y => v (l • y)/M
    let ρ := absPow a.p w
    Integrable ρ (lebesgue a.N) ∧ (∀ᵐ y ∂lebesgue a.N, 0≤ρ y ∧ ρ y≤1) ∧
    (∀ y, R/l≤‖y‖ → ρ y=0) := by
  intro w ρ
  have hm := quasiMeasurePreserving_smul (volume : Measure (Space a.N)) hl.ne'
  have hmeas : AEStronglyMeasurable ρ (lebesgue a.N) :=
    (((hg.isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving hm).aemeasurable.div_const M).abs.pow_const a.p).aestronglyMeasurable
  have hnn y : 0≤ρ y := Real.rpow_nonneg (abs_nonneg _) _
  have hsmall : ∀ᵐ y ∂lebesgue a.N, 0≤ρ y ∧ ρ y≤1 := by
    filter_upwards [hm.ae hcap,hm.ae hg.isSolution.2.1] with y hy hy0
    refine ⟨hnn y,?_⟩
    change |v (l • y)/M|^a.p≤1
    rw [abs_of_nonneg (div_nonneg hy0 hM.le)]
    exact Real.rpow_le_one (div_nonneg hy0 hM.le) ((div_le_one hM).2 hy) hg.isAdmissible.p_pos.le
  have hsupport y (hy : R/l≤‖y‖) : ρ y=0 := by
    have hpos : R≤‖l • y‖ := by
      rw [norm_smul,Real.norm_of_nonneg hl.le]
      linarith [(div_le_iff₀ hl).1 hy]
    simp only [ρ,w,absPow,htail _ hpos,zero_div,abs_zero,Real.zero_rpow hg.isAdmissible.p_pos.ne']
  refine ⟨?_,hsmall,hsupport⟩
  let B := Metric.ball (0 : Space a.N) (R/l)
  have hi : Integrable (B.indicator (fun _ : Space a.N => (1:ℝ))) (volume : Measure (Space a.N)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply hi.mono' hmeas
  filter_upwards [hsmall] with y hy
  rw [Real.norm_of_nonneg hy.1]
  by_cases h : y∈B
  · simpa only [indicator_of_mem h] using hy.2
  · have hz : R/l≤‖y‖ := by simpa [B] using h
    rw [hsupport y hz,indicator_of_notMem h]
end CriticalScale
