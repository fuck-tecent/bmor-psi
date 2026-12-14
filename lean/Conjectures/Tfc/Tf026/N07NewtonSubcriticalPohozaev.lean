import Conjectures.Tfc.Tf026.N07NewtonCompactPohozaev
import Conjectures.Tfc.Tf026.N07NewtonPohozaevTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual subcritical J/Y positivity

F027 / the p<2 part of G3. The actual J has zero physical endpoints and the
actual Phi has a single source-level sign change. This proves that the center
is above the crossing, and then J and its actual positive mass quotient Y
are positive. No sign-pattern or J/Y positivity hypothesis is added.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonSubcriticalPohozaev

open TfcTf000.NewtonRepresentation TfcTf000.NewtonMonotonicity TfcTf000.NewtonReaction
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceSigns TfcTf000.NewtonLevelPohozaev TfcTf000.NewtonCompactPohozaev TfcTf000.NewtonPohozaevTail

private theorem pos_of_strictAnti_tendsto_zero {f : ℝ → ℝ} {a r : ℝ}
    (hf : StrictAntiOn f (Ici a)) (ht : Tendsto f atTop (𝓝 0)) (hr : a ≤ r) : 0 < f r := by
  have hzero : 0 ≤ f (r + 1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (r + 1)] with s hs
    exact hf.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs
  exact hzero.trans_lt (hf (mem_Ici.mpr hr) (mem_Ici.mpr (by linarith)) (by linarith))

private theorem radialJ_continuousOn_nonneg {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) : ContinuousOn (actualRadialJ params u theta) (Ici (0 : ℝ)) := by
  intro r hr
  by_cases hz : r = 0
  · subst r
    exact (ground_radialJ_continuousAt_center hu hN ha w theta).continuousWithinAt
  · have hr0 : 0 < r := lt_of_le_of_ne (mem_Ici.mp hr) (Ne.symm hz)
    exact (ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inl hp2)).continuousAt.continuousWithinAt

private theorem radial_J_factor_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : 0 < r) :
    0 < (params.N : ℝ) * r ^ ((params.N : ℝ) - 1) * (radialSpeed params u theta r) ^ 2 := by
  have hw : 0 < radialSpeed params u theta r :=
    neg_pos.mpr (ground_potential_deriv_neg hu hN ha w theta hr)
  exact mul_pos (mul_pos hu.isAdmissible.N_pos_real (Real.rpow_pos_of_pos hr _)) (pow_pos hw 2)

/-- A source center at or below the crossing would make actual J strictly
decrease from zero while retaining zero at infinity, a contradiction. -/
theorem ground_center_above_crossingLevel {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) : sourceCrossingLevel params < potential params u 0 := by
  by_contra hn
  have hA : potential params u 0 ≤ sourceCrossingLevel params := le_of_not_gt hn
  have hm : StrictAntiOn (actualRadialJ params u theta) (Ici (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (radialJ_continuousOn_nonneg hu hN ha w hp2 theta)
    intro r hr
    have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hr0 (Or.inl hp2)).deriv]
    have hPhi : sourcePhi params (rayPotential params u theta r) < 0 :=
      (sourcePhi_subcritical_neg_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hr0 (Or.inl hp2))).mpr
          ((ground_potential_center_gt hu hN ha w theta hr0).trans_le hA)
    exact mul_neg_of_pos_of_neg (radial_J_factor_pos hu hN ha w theta hr0) hPhi
  have h := pos_of_strictAnti_tendsto_zero hm
    (ground_radialJ_tendsto_atTop_zero hu hN ha w hp2 theta) (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [ground_radialJ_center hu hN theta] at h
  exact lt_irrefl _ h

/-- Actual radial J is positive in the full subcritical physical interior.
Its increasing and decreasing regions come from the ACTUAL threshold radius. -/
theorem ground_radialJ_subcritical_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) : 0 < actualRadialJ params u theta r := by
  let R := inverseRadius params u theta (sourceCrossingLevel params)
  have ht := sourceCrossingLevel_pos hu.isAdmissible ha hp2
  have htA := ground_center_above_crossingLevel hu hN ha w hp2 theta
  have hR : 0 < R := ground_inverseRadius_pos hu w theta ht htA
  have hVR : rayPotential params u theta R = sourceCrossingLevel params :=
    (ground_inverseRadius_mem_and_right hu w theta ht htA.le).2
  have hc := radialJ_continuousOn_nonneg hu hN ha w hp2 theta
  have hm : StrictMonoOn (actualRadialJ params u theta) (Icc (0 : ℝ) R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (fun _ hx => mem_Ici.mpr hx.1))
    intro s hs
    have hsi : 0 < s ∧ s < R := by simpa only [interior_Icc, mem_Ioo] using hs
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hsi.1 (Or.inl hp2)).deriv]
    have hV : sourceCrossingLevel params < rayPotential params u theta s := by
      rw [← hVR]
      exact (ground_potential_strictAntiOn hu hN ha w theta) hsi.1.le hR.le hsi.2
    exact mul_pos (radial_J_factor_pos hu hN ha w theta hsi.1)
      ((sourcePhi_subcritical_pos_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hsi.1 (Or.inl hp2))).mpr hV)
  have hd : StrictAntiOn (actualRadialJ params u theta) (Ici R) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (hc.mono (fun _ hx => mem_Ici.mpr (hR.le.trans hx)))
    intro s hs
    have hsR : R < s := by simpa only [interior_Ici, mem_Ioi] using hs
    have hs0 := hR.trans hsR
    rw [(ground_radialJ_hasDerivAt hu hN ha w theta hs0 (Or.inl hp2)).deriv]
    have hV : rayPotential params u theta s < sourceCrossingLevel params := by
      rw [← hVR]
      exact (ground_potential_strictAntiOn hu hN ha w theta) hR.le hs0.le hsR
    exact mul_neg_of_pos_of_neg (radial_J_factor_pos hu hN ha w theta hs0)
      ((sourcePhi_subcritical_neg_iff hu.isAdmissible ha hp2
        (ground_potential_above_sourceLevel hu hN ha w theta hs0 (Or.inl hp2))).mpr hV)
  by_cases hrR : r ≤ R
  · have h := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) R from ⟨le_rfl, hR.le⟩)
      (show r ∈ Icc (0 : ℝ) R from ⟨hr.le, hrR⟩) hr
    simpa only [ground_radialJ_center hu hN theta] using h
  · exact pos_of_strictAnti_tendsto_zero hd
      (ground_radialJ_tendsto_atTop_zero hu hN ha w hp2 theta) (le_of_lt (lt_of_not_ge hrR))

/-- The actual positive original integrated mass pays subcritical Y>0. -/
theorem ground_inverseY_subcritical_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {t : ℝ}
    (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  have ht0 : 0 < t := by simpa only [sourceLevel, if_pos hp2] using ht
  rw [← ground_inverseJ_div_mass hu hN ha w theta ht htA]
  exact div_pos (ground_radialJ_subcritical_pos hu hN ha w hp2 theta
    (ground_inverseRadius_pos hu w theta ht0 htA)) (ground_inverseMass_pos hu hN ha w theta ht0 htA)

/-- Actual G3 Y positivity in ALL original admissible p sectors. -/
theorem ground_inverseY_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {t : ℝ} (ht : sourceLevel params < t) (htA : t < potential params u 0) :
    0 < actualInverseY params u theta t := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_inverseY_subcritical_pos hu hN ha w hp2 theta ht htA
  · exact ground_inverseY_compact_pos hu hN ha w hp2 theta ht htA

end TfcTf000.NewtonSubcriticalPohozaev
