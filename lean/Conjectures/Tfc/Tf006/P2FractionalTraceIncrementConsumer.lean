import Conjectures.Tfc.Tf006.P2FractionalTraceKernelIncrement
import Conjectures.Tfc.Tf006.P2FractionalDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual finite original potential increment with density cancellation

F044 / TF006, the source nonlinear trace bootstrap. Genuine original row
L1 and Haar change of variables precede the increment identity. The actual
bounded density and finite full-kernel cancellation pay the subtracted
point value. This is not a Holder conclusion or a trace regularity premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem ground_translated_riesz_row_integrable {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (x h : Space params.N) :
    Integrable (fun z => rieszKernel params.N params.alpha (z + h) *
      plasmaDensity (params := params) w (x - z)) (lebesgue params.N) := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  refine ((ground_potential_row_plasmaDensity w hu hp2 (x + h)).comp_sub_left x).congr ?_
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [show x + h - (x - z) = z + h by abel]

private theorem ground_potential_eq_translated_row {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (x h : Space params.N) :
    potential params u (x + h) =
      ∫ z, rieszKernel params.N params.alpha (z + h) *
        plasmaDensity (params := params) w (x - z) ∂lebesgue params.N := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp2 (x + h)]
  calc
    _ = ∫ z, rieszKernel params.N params.alpha (x + h - (x - z)) *
        plasmaDensity (params := params) w (x - z) ∂lebesgue params.N :=
      (integral_sub_left_eq_self (fun z => rieszKernel params.N params.alpha (x + h - z) *
        plasmaDensity (params := params) w z) (lebesgue params.N) x).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [show x + h - (x - z) = z + h by abel]

/-- Every original ground has the true finite cancelled increment in the singular branch. -/
theorem ground_potential_increment_finite_identity {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (ha1 : params.alpha < 1) (x h : Space params.N) :
    Integrable (fun z => rieszKernelIncrement params.N params.alpha h z *
      (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x))
        (lebesgue params.N) ∧
      potential params u (x + h) - potential params u x =
        ∫ z, rieszKernelIncrement params.N params.alpha h z *
          (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x)
            ∂lebesgue params.N := by
  let rho := plasmaDensity (params := params) w
  let D := rieszKernelIncrement params.N params.alpha h
  have hc := rieszKernelIncrement_finite_cancellation
    (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos) hu.isAdmissible.alpha_pos
    hu.isAdmissible.alpha_lt_N ha1 h
  have hD : Integrable D (lebesgue params.N) := hc.1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp2
  have hrhom : AEStronglyMeasurable (fun z : Space params.N => rho (x - z))
      (lebesgue params.N) :=
    ((plasmaDensity_continuous w hu hp2).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hI : Integrable (fun z => D z * rho (x - z)) (lebesgue params.N) := by
    apply (hD.norm.const_mul K).mono' (hD.aestronglyMeasurable.mul hrhom)
    apply Eventually.of_forall
    intro z
    change ‖D z * rho (x - z)‖ ≤ K * ‖D z‖
    rw [norm_mul]
    calc
      _ ≤ ‖D z‖ * K := mul_le_mul_of_nonneg_left (hbound (x - z)) (norm_nonneg _)
      _ = K * ‖D z‖ := mul_comm _ _
  have hC : Integrable (fun z => D z * rho x) (lebesgue params.N) := hD.mul_const (rho x)
  have hfinite : Integrable (fun z => D z * (rho (x - z) - rho x)) (lebesgue params.N) := by
    apply (hI.sub hC).congr
    apply Eventually.of_forall
    intro z
    change D z * rho (x - z) - D z * rho x = D z * (rho (x - z) - rho x)
    ring
  refine ⟨hfinite, ?_⟩
  have hrow1 := ground_translated_riesz_row_integrable w hu hp2 x h
  have hrow0 : Integrable (fun z => rieszKernel params.N params.alpha z * rho (x - z))
      (lebesgue params.N) := by
    simpa only [add_zero] using ground_translated_riesz_row_integrable w hu hp2 x 0
  have hpot0 : potential params u x =
      ∫ z, rieszKernel params.N params.alpha z * rho (x - z) ∂lebesgue params.N := by
    simpa only [add_zero] using ground_potential_eq_translated_row w hu hp2 x 0
  calc
    _ = ∫ z, D z * rho (x - z) ∂lebesgue params.N := by
      rw [ground_potential_eq_translated_row w hu hp2 x h, hpot0, ← integral_sub hrow1 hrow0]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only [D, rieszKernelIncrement, rho]
      ring
    _ = ∫ z, (D z * rho (x - z) - D z * rho x) ∂lebesgue params.N := by
      rw [integral_sub hI hC, integral_mul_const, hc.2, zero_mul, sub_zero]
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      ring

end TfcTf000.P2Fractional
