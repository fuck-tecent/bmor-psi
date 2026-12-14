import Conjectures.Tfc.Tf026.N07NewtonCenterSecond
import Conjectures.Tfc.Tf026.N07NewtonKernelPohozaev
import Conjectures.Tfc.Tf026.N07NewtonKernelRepresentation
import Conjectures.Tfc.Tf026.N07NewtonSubcriticalPohozaev
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original Jacobi center endpoint without a parameter family

F041 / D3. The literal signed flux pays the Jacobi derivative/radius limit.
L'Hopital applied to the already proved actual J derivative pays J/r^(N+2)
and Y/r^2. An exact algebraic decomposition of the literal T then gives its
source center constant. No neighboring ground-state or IVP family, Taylor
remainder derivative, Y rate or positive T limit is an input.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelCenterEndpoint

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation
open TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonPohozaev TfcTf000.NewtonCompactPohozaev
open TfcTf000.NewtonSubcriticalPohozaev TfcTf000.NewtonCenterSecond
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelDensity
open TfcTf000.NewtonKernelFlux TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelInverse
open TfcTf000.NewtonKernelPohozaev

private theorem sourceRatio_deriv_continuousAt {params : Parameters}
    (hp : params.IsAdmissible) {t : ℝ} (ht : sourceLevel params < t) :
    ContinuousAt (deriv (sourceRatio params)) t := by
  have hH := (sourcePrimitive_hasDerivAt hp ht).continuousAt
  have hF := (sourceReaction_hasDerivAt hp ht).continuousAt
  have hFp : ContinuousAt (deriv (sourceReaction params)) t :=
    ((sourceReaction_contDiffAt hp ht).derivWithin (m := 0) (by simp)).continuousAt
  have hc : ContinuousAt (fun s : ℝ => 1 - sourcePrimitive params s *
      deriv (sourceReaction params) s / (sourceReaction params s) ^ 2) t :=
    continuousAt_const.sub ((hH.mul hFp).div (hF.pow 2)
      (pow_ne_zero 2 (sourceReaction_pos hp ht).ne'))
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (sourceRatio_hasDerivAt hp hs).deriv

/-- Actual Phi continuity strictly above beta follows from the genuine
source quotient derivative. It is not an extra source smoothness premise. -/
theorem sourcePhi_continuousAt {params : Parameters} (hp : params.IsAdmissible)
    {t : ℝ} (ht : sourceLevel params < t) : ContinuousAt (sourcePhi params) t :=
  (sourceRatio_deriv_continuousAt hp ht).sub continuousAt_const

private theorem inverseRadius_tendsto_center_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    Tendsto (inverseRadius params u theta) (𝓝[<] potential params u 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ground_inverseRadius_tendsto_center hu hN ha w theta, ?_⟩
  have hA := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with t ht ht0
  exact ground_inverseRadius_pos hu w theta ht0 (mem_Iio.mp ht)

/-- The actual center derivative coefficient of the signed Jacobi solution
is derived from its regular flux and the actual coefficient continuity. -/
theorem ground_jacobi_deriv_div_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    Tendsto (fun r : ℝ => deriv z r / r) (𝓝[>] 0)
      (𝓝 (-deriv (sourceReaction params) (potential params u 0) * z 0 / (params.N : ℝ))) := by
  have hc : Continuous (signedRadialDensity params u theta z) :=
    (radialJacobiCoefficient_continuous hu hp2 theta).mul hz.regular.continuous
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (ground_jacobi_moments_integrable hu hN ha w hp2 theta hz).1
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [signedRadialDensity, radialJacobiCoefficient, rayPotential, zero_smul, neg_mul] at ht
  have heq : (fun r : ℝ => radialSlope params.N (signedRadialDensity params u theta z) r / r) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => deriv z r / r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [jacobi_deriv_eq_radialSlope hN hz.regular hODE
      (radialJacobiCoefficient_continuous hu hp2 theta).continuousOn hr]
    rfl
  simpa only [neg_mul] using ht.congr' heq

/-- The actual base J center coefficient is paid by its exact derivative
and genuine speed/radius limit, without a Taylor expansion premise. -/
theorem ground_radialJ_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => actualRadialJ params u theta r / r ^ ((params.N : ℝ) + 2))
      (𝓝[>] 0) (𝓝 ((sourceReaction params (potential params u 0)) ^ 2 *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2)))) := by
  have hn := hu.isAdmissible.N_pos_real
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hV : Tendsto (rayPotential params u theta) (𝓝[>] (0 : ℝ))
      (𝓝 (potential params u 0)) := by
    change Tendsto (fun r : ℝ => potential params u (r • theta.1)) (𝓝[>] 0)
      (𝓝 (potential params u 0))
    have hc : ContinuousAt (fun r : ℝ => potential params u (r • theta.1)) 0 :=
      ((hu.isSolution.potential_continuous hu.isAdmissible).comp hray).continuousAt
    simpa only [zero_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hPhi := (sourcePhi_continuousAt hu.isAdmissible hA).tendsto.comp hV
  have hwr : Tendsto (fun r : ℝ => radialSpeed params u theta r / r) (𝓝[>] 0)
      (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ))) := by
    change Tendsto (fun r : ℝ => -deriv (fun t : ℝ => potential params u (t • theta.1)) r / r)
      (𝓝[>] 0) (𝓝 (sourceReaction params (potential params u 0) / (params.N : ℝ)))
    simpa only [neg_div, neg_neg] using (ground_deriv_div_tendsto_center_reaction hu hN ha w theta).neg
  have hdiv := ((hwr.pow 2).mul hPhi).const_mul
    ((params.N : ℝ) / ((params.N : ℝ) + 2))
  have hcoeff : (params.N : ℝ) / ((params.N : ℝ) + 2) *
      ((sourceReaction params (potential params u 0) / (params.N : ℝ)) ^ 2 *
        sourcePhi params (potential params u 0)) =
      (sourceReaction params (potential params u 0)) ^ 2 * sourcePhi params (potential params u 0) /
        ((params.N : ℝ) * ((params.N : ℝ) + 2)) := by
    field_simp [hn.ne', (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  rw [hcoeff] at hdiv
  have hratio : Tendsto (fun r : ℝ =>
      ((params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 *
        sourcePhi params (rayPotential params u theta r)) /
      (((params.N : ℝ) + 2) * r ^ ((params.N : ℝ) + 1))) (𝓝[>] 0)
      (𝓝 ((sourceReaction params (potential params u 0)) ^ 2 *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2)))) := by
    apply hdiv.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    replace hr : 0 < r := mem_Ioi.mp hr
    dsimp only [Function.comp_apply]
    have hp : r ^ ((params.N : ℝ) + 1) = r ^ ((params.N : ℝ) - 1) * r ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      congr 1
      ring
    rw [hp]
    field_simp [hr.ne', hn.ne', (by linarith : (params.N : ℝ) + 2 ≠ 0),
      (Real.rpow_pos_of_pos hr ((params.N : ℝ) - 1)).ne'] <;> ring
  have hJ : Tendsto (actualRadialJ params u theta) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ground_radialJ_center hu hN theta] using
      (ground_radialJ_continuousAt_center hu hN ha w theta).tendsto.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun r : ℝ => r ^ ((params.N : ℝ) + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ ((params.N : ℝ) + 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ (params.N : ℝ) + 2))
    simpa only [Real.zero_rpow (by linarith : (params.N : ℝ) + 2 ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsGT _ _ _ hJ hg hratio
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ground_radialJ_hasDerivAt hu hN ha w theta hr (Or.inl hp2)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    replace hr : 0 < r := mem_Ioi.mp hr
    simpa only [show ((params.N : ℝ) + 2) - 1 = (params.N : ℝ) + 1 by ring] using
      Real.hasDerivAt_rpow_const (x := r) (p := (params.N : ℝ) + 2) (Or.inl hr.ne')
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (by linarith : (params.N : ℝ) + 2 ≠ 0)
      (Real.rpow_pos_of_pos hr _).ne'

/-- The actual Y/r^2 center coefficient follows from the literal J/mass
quotient and the genuine inverse speed limit. -/
theorem ground_inverseY_scaled_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) :
    Tendsto (fun t : ℝ => actualInverseY params u theta t / (inverseRadius params u theta t) ^ 2)
      (𝓝[<] potential params u 0) (𝓝 (sourceReaction params (potential params u 0) *
        sourcePhi params (potential params u 0) / ((params.N : ℝ) + 2))) := by
  have hn := hu.isAdmissible.N_pos_real
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hd := ((ground_radialJ_scaled_tendsto_center hu hN ha w hp2 theta).comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)).div
    (ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta) (div_pos hF hn).ne'
  have hcoeff : ((sourceReaction params (potential params u 0)) ^ 2 *
      sourcePhi params (potential params u 0) / ((params.N : ℝ) * ((params.N : ℝ) + 2))) /
      (sourceReaction params (potential params u 0) / (params.N : ℝ)) =
      sourceReaction params (potential params u 0) * sourcePhi params (potential params u 0) /
        ((params.N : ℝ) + 2) := by
    field_simp [hF.ne', hn.ne', (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  rw [hcoeff] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht0
  rw [← ground_inverseJ_div_mass hu hN ha w theta hsl ht]
  change (actualRadialJ params u theta (inverseRadius params u theta t) /
      (inverseRadius params u theta t) ^ ((params.N : ℝ) + 2)) /
      (inverseSpeed params u theta t / inverseRadius params u theta t) =
    (actualRadialJ params u theta (inverseRadius params u theta t) /
      ((inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) * inverseSpeed params u theta t)) /
      (inverseRadius params u theta t) ^ 2
  have hp : (inverseRadius params u theta t) ^ ((params.N : ℝ) + 2) =
      (inverseRadius params u theta t) ^ ((params.N : ℝ) - 1) *
        (inverseRadius params u theta t) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_add (ground_inverseRadius_pos hu w theta ht0 ht)]
    congr 1
    ring
  rw [hp]
  field_simp [hr, hw, (Real.rpow_pos_of_pos (ground_inverseRadius_pos hu w theta ht0 ht) _).ne'] <;> ring

/-- Exact algebraic physical decomposition of T. It replaces the source's
local family computation without inserting any family as an oracle. -/
theorem levelJacobiPohozaev_eq_physical_decomposition {n t Kp : ℝ} {R W F H K Z D : ℝ → ℝ}
    (hn : n ≠ 0) (hr : R t ≠ 0) (hw : W t ≠ 0) (hHK : H t = F t * K t) :
    levelJacobiPohozaev R W H (fun s => Z s / W s) (inverseJacobiSlope n R W F Z D) t =
      (-R t * D t + R t * F t * Z t / W t + n * D t * K t / W t - n * Kp * Z t) +
        n * (Kp - (n - 2) / (2 * n)) * Z t -
        (F t * Z t / (W t) ^ 2 - D t / W t) * levelY n R W H K t := by
  dsimp only [levelJacobiPohozaev, inverseJacobiSlope, levelY]
  rw [hHK]
  field_simp [hn, hr, hw] <;> ring

/-- The literal original normalized T has exactly the D3.1 positive-center
coefficient. All required rates are derived, with no variation family. -/
theorem ground_inverseVariationPohozaev_tendsto_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    Tendsto (inverseVariationPohozaev params u theta z) (𝓝[<] potential params u 0)
      (𝓝 (2 * (params.N : ℝ) * sourcePhi params (potential params u 0) / ((params.N : ℝ) + 2))) := by
  let A : ℝ := potential params u 0
  let R := inverseRadius params u theta
  let W := inverseSpeed params u theta
  let F := sourceReaction params
  let K := sourceRatio params
  let Z : ℝ → ℝ := fun t => z (R t)
  let D : ℝ → ℝ := fun t => deriv z (R t)
  have hn := hu.isAdmissible.N_pos_real
  have hA := ground_center_above_sourceLevel hu hN ha w theta
  have hF := sourceReaction_pos hu.isAdmissible hA
  have hR := ground_inverseRadius_tendsto_center hu hN ha w theta
  have hW := ground_inverseSpeed_div_radius_tendsto_center hu hN ha w theta
  have hRW := hW.inv₀ (div_pos hF hn).ne'
  simp only [inv_div] at hRW
  have hZ : Tendsto Z (𝓝[<] A) (𝓝 1) := by
    simpa only [hcenter, Function.comp_def] using hz.regular.continuous.continuousAt.tendsto.comp hR
  have hD : Tendsto D (𝓝[<] A) (𝓝 0) := by
    simpa only [hz.origin_slope, Function.comp_def] using
      (hz.regular.continuous_deriv (by norm_num)).continuousAt.tendsto.comp hR
  have hDr := (ground_jacobi_deriv_div_tendsto_center hu hN ha w hp2 theta hz hODE).comp
    (inverseRadius_tendsto_center_right hu hN ha w theta)
  simp only [hcenter, mul_one, Function.comp_apply] at hDr
  have hDW := hDr.div hW (div_pos hF hn).ne'
  have hDWcoeff : (-deriv F A / (params.N : ℝ)) / (F A / (params.N : ℝ)) = -deriv F A / F A := by
    field_simp [hF.ne', hn.ne'] <;> ring
  change Tendsto _ _ (𝓝 ((-deriv F A / (params.N : ℝ)) / (F A / (params.N : ℝ)))) at hDW
  rw [hDWcoeff] at hDW
  have hDoverW : Tendsto (fun t => D t / W t) (𝓝[<] A) (𝓝 (-deriv F A / F A)) := by
    apply hDW.congr'
    have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
    change (deriv z (inverseRadius params u theta t) / inverseRadius params u theta t) /
      (inverseSpeed params u theta t / inverseRadius params u theta t) =
      deriv z (inverseRadius params u theta t) / inverseSpeed params u theta t
    field_simp [(ground_inverseRadius_pos hu w theta ht0 ht).ne',
      (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'] <;> ring
  have hFl : Tendsto F (𝓝[<] A) (𝓝 (F A)) :=
    (sourceReaction_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hKl : Tendsto K (𝓝[<] A) (𝓝 (K A)) :=
    (sourceRatio_hasDerivAt hu.isAdmissible hA).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hKpl : Tendsto (deriv K) (𝓝[<] A) (𝓝 (deriv K A)) :=
    (sourceRatio_deriv_continuousAt hu.isAdmissible hA).tendsto.mono_left nhdsWithin_le_nhds
  have hPhi : Tendsto (sourcePhi params) (𝓝[<] A) (𝓝 (sourcePhi params A)) :=
    (sourcePhi_continuousAt hu.isAdmissible hA).tendsto.mono_left nhdsWithin_le_nhds
  have hphys := ((((hR.mul hD).neg).add ((hRW.mul hFl).mul hZ)).add
    ((hDoverW.mul hKl).const_mul (params.N : ℝ))).sub
    ((hKpl.mul hZ).const_mul (params.N : ℝ))
  have hphyscoeff : -(0 * 0) + ((params.N : ℝ) / F A * F A) * 1 +
      (params.N : ℝ) * (-deriv F A / F A * K A) - (params.N : ℝ) * (deriv K A * 1) = 0 := by
    have he := (sourceRatio_hasDerivAt hu.isAdmissible hA).deriv
    change deriv K A = 1 - sourcePrimitive params A * deriv F A / (F A) ^ 2 at he
    rw [he]
    dsimp only [K, sourceRatio, F]
    have hFA : sourceReaction params A ≠ 0 := hF.ne'
    field_simp [hFA] <;> ring
  rw [hphyscoeff] at hphys
  have hfactor := ((hFl.mul hZ).div (hW.pow 2) (pow_ne_zero 2 (div_pos hF hn).ne')).sub
    ((hR.pow 2).mul hDoverW)
  have hfactorcoeff : F A * 1 / (F A / (params.N : ℝ)) ^ 2 - 0 ^ 2 * (-deriv F A / F A) =
      (params.N : ℝ) ^ 2 / F A := by
    field_simp [hF.ne', hn.ne'] <;> ring
  rw [hfactorcoeff] at hfactor
  have hY := ground_inverseY_scaled_tendsto_center hu hN ha w hp2 theta
  have hd := (hphys.add ((hPhi.mul hZ).const_mul (params.N : ℝ))).sub (hfactor.mul hY)
  have hfinal : 0 + (params.N : ℝ) * (sourcePhi params A * 1) -
      ((params.N : ℝ) ^ 2 / F A) * (F A * sourcePhi params A / ((params.N : ℝ) + 2)) =
      2 * (params.N : ℝ) * sourcePhi params A / ((params.N : ℝ) + 2) := by
    dsimp only [F]
    have hFA : sourceReaction params A ≠ 0 := hF.ne'
    field_simp [hFA, (by linarith : (params.N : ℝ) + 2 ≠ 0)] <;> ring
  change Tendsto _ _ (𝓝 (0 + (params.N : ℝ) * (sourcePhi params A * 1) -
    ((params.N : ℝ) ^ 2 / F A) * (F A * sourcePhi params A / ((params.N : ℝ) + 2)))) at hd
  rw [hfinal] at hd
  apply hd.congr'
  have hAp := hu.isSolution.potential_pos hu.isAdmissible (0 : Space params.N)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hAp).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hr := (ground_inverseRadius_pos hu w theta ht0 ht).ne'
  have hw := (ground_inverseSpeed_pos hu hN ha w theta ht0 ht).ne'
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht0
  have hHK : sourcePrimitive params t = F t * K t := by
    dsimp only [F, K, sourceRatio]
    field_simp [(sourceReaction_pos hu.isAdmissible hsl).ne'] <;> ring
  have he := levelJacobiPohozaev_eq_physical_decomposition (n := (params.N : ℝ))
    (R := R) (W := W) (F := F) (H := sourcePrimitive params) (K := K) (Z := Z) (D := D)
    (Kp := deriv K t) hn.ne' hr hw hHK
  change _ = levelJacobiPohozaev R W (sourcePrimitive params) (fun s => Z s / W s)
    (inverseJacobiSlope (params.N : ℝ) R W F Z D) t
  rw [he]
  dsimp only [sourcePhi, R, W, F, K, Z, D, actualInverseY, levelY, Pi.div_apply]
  field_simp [hr, hw, hn.ne'] <;> ring

/-- D3's strictly positive T is now a consequence of the exact center
constant and the original center-above-crossing theorem. -/
theorem ground_inverseVariationPohozaev_eventually_pos_center {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    ∀ᶠ t in 𝓝[<] potential params u 0, 0 < inverseVariationPohozaev params u theta z t := by
  have hPhi := (sourcePhi_subcritical_pos_iff hu.isAdmissible ha hp2
    (ground_center_above_sourceLevel hu hN ha w theta)).mpr
      (ground_center_above_crossingLevel hu hN ha w hp2 theta)
  have hn := hu.isAdmissible.N_pos_real
  have hpositive : 0 < 2 * (params.N : ℝ) * sourcePhi params (potential params u 0) /
      ((params.N : ℝ) + 2) := by positivity
  exact (ground_inverseVariationPohozaev_tendsto_center hu hN ha w hp2 theta hz hODE hcenter).eventually
    (Ioi_mem_nhds hpositive)

end TfcTf000.NewtonKernelCenterEndpoint
