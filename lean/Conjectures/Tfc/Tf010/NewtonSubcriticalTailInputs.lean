import Conjectures.Tfc.Tf010.NewtonInverseRadius
import Conjectures.Tfc.Tf010.NewtonSourceAsymptotics
import Conjectures.Tfc.Tf010.NewtonTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual subcritical inputs for G4a and G4c

The fixed branch derivative pays the reaction power bound. The literal
Newton formula and actual total mass pay G4.1, and the actual first tail
and source asymptotics pay the density power coefficient. No Volterra
identity, density tail or asymptotic derivative is a source premise.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonSubcriticalTailInputs

open TfcTf000.BoundaryScalar TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonInverseRadius TfcTf000.NewtonTail

/-- The strict original source range pays both the prescribed-tail
contraction exponent and the stronger second-tail coefficient exponent. -/
theorem sourceDensityExponent_subcritical_bounds {params : Parameters}
    (hp : params.IsAdmissible) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (hp2 : params.p < 2) :
    1 < sourceDensityExponent params ∧
      (params.N : ℝ) + 2 < ((params.N : ℝ) - 2) * sourceDensityExponent params := by
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hk : 1 < sourceDensityExponent params := by
    unfold sourceDensityExponent
    apply (lt_div_iff₀ ha0).mpr
    linarith [hp.p_gt_one]
  have hl := (div_lt_iff₀ hp.N_pos_real).mp hp.2.2.2.1
  rw [ha] at hl
  refine ⟨hk, ?_⟩
  unfold sourceDensityExponent
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ ha0).mpr
  nlinarith

private theorem densityExponent_gt_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : 1 < sourceDensityExponent params := by
  unfold sourceDensityExponent
  apply (lt_div_iff₀ (sub_pos.mpr hp2)).mpr
  linarith [hp.p_gt_one]

/-- The actual reaction satisfies the original derivative bound globally
above zero, with the explicit constant k=p/(2-p). -/
theorem sourceReaction_deriv_power_bounds {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < deriv (sourceReaction params) t ∧
      deriv (sourceReaction params) t ≤ sourceDensityExponent params * t ^ (sourceDensityExponent params - 1) := by
  have hsl : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
  have hs := sourceAmplitude_branch_properties hp hsl
  have ha0 : 0 < 2 - params.p := sub_pos.mpr hp2
  have hx : 0 ≤ (sourceAmplitude params t) ^ (params.q - 2) := Real.rpow_nonneg hs.1.le _
  have hfac : 0 < (2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg ha0 (mul_nonneg (sub_pos.mpr hp.q_gt_p).le hx)
  have hpow : (sourceAmplitude params t) ^ (1 - params.p) *
      (sourceAmplitude params t) ^ (2 * params.p - 2) = (sourceAmplitude params t) ^ (params.p - 1) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  have hd : deriv (sourceReaction params) t =
      params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [(sourceReaction_hasDerivAt hp hsl).deriv,
      (hasDerivAt_boundaryNonlinearity hs.1).deriv,
      show -(params.p - 2) = 2 - params.p by ring]
    apply (div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hs.1 _).ne' hfac.ne') hfac.ne').mpr
    rw [← hpow]
    ring
  have hDpos : 0 < deriv (sourceReaction params) t := by
    rw [hd]
    exact div_pos (mul_pos hp.p_pos (Real.rpow_pos_of_pos hs.1 _)) hfac
  refine ⟨hDpos, ?_⟩
  have hfacge : 2 - params.p ≤ (2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2) :=
    le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hp.q_gt_p).le hx)
  have hnum : 0 ≤ params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) :=
    mul_nonneg hp.p_pos.le (Real.rpow_nonneg hs.1.le _)
  have hu : (sourceAmplitude params t) ^ (2 - params.p) ≤ t := by
    calc
      _ ≤ (sourceAmplitude params t) ^ (2 - params.p) + (sourceAmplitude params t) ^ (params.q - params.p) :=
        le_add_of_nonneg_right (Real.rpow_nonneg hs.1.le _)
      _ = t := hs.2.1
  have he : (2 - params.p) * (sourceDensityExponent params - 1) = 2 * params.p - 2 := by
    unfold sourceDensityExponent
    field_simp [ha0.ne'] <;> ring
  have hpw : (sourceAmplitude params t) ^ (2 * params.p - 2) =
      ((sourceAmplitude params t) ^ (2 - params.p)) ^ (sourceDensityExponent params - 1) := by
    rw [← Real.rpow_mul hs.1.le, he]
  have hbound : (sourceAmplitude params t) ^ (2 * params.p - 2) ≤ t ^ (sourceDensityExponent params - 1) := by
    rw [hpw]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hs.1.le _) hu (sub_pos.mpr (densityExponent_gt_one hp hp2)).le
  have hk : 0 ≤ sourceDensityExponent params := (zero_lt_one.trans (densityExponent_gt_one hp hp2)).le
  calc
    _ = params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) /
        ((2 - params.p) + (params.q - params.p) * (sourceAmplitude params t) ^ (params.q - 2)) := hd
    _ ≤ params.p * (sourceAmplitude params t) ^ (2 * params.p - 2) / (2 - params.p) :=
      div_le_div_of_nonneg_left hnum ha0 hfacge
    _ = sourceDensityExponent params * (sourceAmplitude params t) ^ (2 * params.p - 2) := by
      unfold sourceDensityExponent
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hk

/-- The ordinary mean-value estimate needed by G4a is paid on each
actual positive range. Zero-endpoint differentiability is unnecessary. -/
theorem sourceReaction_norm_sub_le_power {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (haC : a ≤ C) (hbC : b ≤ C) :
    ‖sourceReaction params a - sourceReaction params b‖ ≤
      (sourceDensityExponent params * C ^ (sourceDensityExponent params - 1)) * ‖a - b‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioc (0 : ℝ) C)
    (fun x hx => (sourceReaction_contDiffAt hp (by simpa only [sourceLevel, if_pos hp2] using hx.1)).differentiableAt (by simp))
    ?_ (convex_Ioc _ _) ⟨hb, hbC⟩ ⟨ha, haC⟩
  intro x hx
  have h := sourceReaction_deriv_power_bounds hp hp2 hx.1
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.1.le hx.2 (sub_pos.mpr (densityExponent_gt_one hp hp2)).le)
    (zero_lt_one.trans (densityExponent_gt_one hp hp2)).le)

private theorem actual_potential_tendsto_zero_right {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
    (theta : UnitSphere params.N) :
    Tendsto (rayPotential params u theta) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨ground_ray_tendsto_zero hu w theta,
    Eventually.of_forall (fun r => hu.isSolution.potential_pos hu.isAdmissible (r • theta.1))⟩

/-- The literal original density has the exact G4c leading power
coefficient ell^k, derived from the actual first Newton tail. -/
theorem ground_sourceReaction_scaled_tendsto {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    Tendsto (fun r : ℝ => r ^ (((params.N : ℝ) - 2) * sourceDensityExponent params) *
      sourceReaction params (rayPotential params u theta r)) atTop
      (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params)) := by
  have hF := (sourceReaction_scaled_tendsto_zero hu.isAdmissible hp2).comp
    (actual_potential_tendsto_zero_right hu w theta)
  have hV : Tendsto (fun r : ℝ => (r ^ ((params.N : ℝ) - 2) * rayPotential params u theta r) ^ sourceDensityExponent params)
      atTop (𝓝 ((tailCoefficient params u) ^ sourceDensityExponent params)) :=
    (solution_potential_scaled_tendsto hu.isSolution hu.isAdmissible hN ha w theta).rpow_const
      (Or.inl (solution_tailCoefficient_pos hu.isSolution hu.isAdmissible hN).ne')
  have h := hF.mul hV
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) hv.le, ← Real.rpow_mul hr.le]
  field_simp [(Real.rpow_pos_of_pos hv (sourceDensityExponent params)).ne'] <;> ring

private theorem ground_source_tail_inputs {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2) (theta : UnitSphere params.N) :
    IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) =
        ((params.N : ℝ) - 2) * tailCoefficient params u := by
  have hmass := solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w
  have htail := solution_radialTail_integrable hu.isSolution hu.isAdmissible hN w
  have heq : EqOn (fun s : ℝ => |w.radial s| ^ params.p)
      (fun s : ℝ => sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) := by
    intro s hs
    exact ground_density_eq_reaction hu w theta hs (Or.inl hp2)
  have heqm : EqOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * (|w.radial s| ^ params.p))
      (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) :=
    fun s hs => congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y) (heq hs)
  have heqt : EqOn (fun s : ℝ => s * (|w.radial s| ^ params.p))
      (fun s : ℝ => s * sourceReaction params (rayPotential params u theta s)) (Ioi (0 : ℝ)) :=
    fun s hs => congrArg (fun y : ℝ => s * y) (heq hs)
  refine ⟨hmass.congr_fun heqm measurableSet_Ioi, htail.congr_fun heqt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun s hs => heqm hs),
    solution_radial_totalMass_eq hu.isSolution hu.isAdmissible hN w, tailCoefficient]
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  have hw := (angularFactor_pos hN).ne'
  field_simp [hm, hw] <;> ring

/-- The exact original G4.1 Volterra formula with the actual mass coefficient
and literal reaction. Its kernel integral is proved integrable; no presumed
Volterra equation or finite-density tail is inserted in the consumer. -/
theorem ground_subcritical_volterra {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ =>
      (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) *
        sourceReaction params (rayPotential params u theta s)) (Ioi r) ∧
      rayPotential params u theta r = tailCoefficient params u * r ^ (2 - (params.N : ℝ)) -
        (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) *
          sourceReaction params (rayPotential params u theta s)) / ((params.N : ℝ) - 2) := by
  let rho : ℝ → ℝ := fun s => sourceReaction params (rayPotential params u theta s)
  have hi := ground_source_tail_inputs hu hN ha w hp2 theta
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun _ hs => hr.trans hs
  have hM0 : IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := hi.1
  have htotal : (∫ s in Ioi (0 : ℝ), s ^ ((params.N : ℝ) - 1) * rho s) =
      ((params.N : ℝ) - 2) * tailCoefficient params u := hi.2.2
  have hM : IntegrableOn (fun s : ℝ => s ^ ((params.N : ℝ) - 1) * rho s) (Ioi r) := hM0.mono_set hsub
  have hT : IntegrableOn (fun s : ℝ => s * rho s) (Ioi r) := hi.2.1.mono_set hsub
  have hK : IntegrableOn (fun s : ℝ => (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) (Ioi r) :=
    IntegrableOn.congr_fun ((hM.const_mul (r ^ (2 - (params.N : ℝ)))).sub hT)
      (fun _ _ => by dsimp; ring) measurableSet_Ioi
  refine ⟨hK, ?_⟩
  have hraw : ∀ s > 0, |w.radial s| ^ params.p = rho s :=
    fun s hs => ground_density_eq_reaction hu w theta hs (Or.inl hp2)
  have hmass : radialMass params.N (fun s => |w.radial s| ^ params.p) r = radialMass params.N rho r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro s hs
    exact congrArg (fun y : ℝ => s ^ ((params.N : ℝ) - 1) * y) (hraw s hs.1)
  have htail : radialTail (fun s => |w.radial s| ^ params.p) r = radialTail rho r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact congrArg (fun y : ℝ => s * y) (hraw s (hr.trans hs))
  have hx : r • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [norm_positive_smul_sphere theta hr]; exact hr)
  have hV : rayPotential params u theta r =
      (r ^ (2 - (params.N : ℝ)) * radialMass params.N rho r + radialTail rho r) / ((params.N : ℝ) - 2) := by
    change potential params u (r • theta.1) = _
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      norm_positive_smul_sphere theta hr, radialPotential, hmass, htail]
  have hrest : (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * rho s) =
      ((params.N : ℝ) - 2) * tailCoefficient params u - radialMass params.N rho r := by
    have h := setIntegral_sdiff measurableSet_Ioc hM0
      (show Ioc (0 : ℝ) r ⊆ Ioi (0 : ℝ) from fun _ hs => hs.1)
    rw [Ioi_sdiff_Ioc, max_eq_right hr.le, htotal] at h
    simpa only [radialMass, intervalIntegral.integral_of_le hr.le] using h
  have hkernel : (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) =
      r ^ (2 - (params.N : ℝ)) * (((params.N : ℝ) - 2) * tailCoefficient params u - radialMass params.N rho r) - radialTail rho r := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - (params.N : ℝ)) * (s ^ ((params.N : ℝ) - 1) * rho s) - s * rho s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = r ^ (2 - (params.N : ℝ)) * (∫ s in Ioi r, s ^ ((params.N : ℝ) - 1) * rho s) - radialTail rho r := by
        rw [integral_sub (hM.const_mul _) hT, integral_const_mul]
        rfl
      _ = _ := by rw [hrest]
  change rayPotential params u theta r = tailCoefficient params u * r ^ (2 - (params.N : ℝ)) -
    (∫ s in Ioi r, (r ^ (2 - (params.N : ℝ)) * s ^ ((params.N : ℝ) - 1) - s) * rho s) / ((params.N : ℝ) - 2)
  rw [hV, hkernel]
  have hm : (params.N : ℝ) - 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 2 < params.N))).ne'
  field_simp [hm] <;> ring

end TfcTf000.NewtonSubcriticalTailInputs
