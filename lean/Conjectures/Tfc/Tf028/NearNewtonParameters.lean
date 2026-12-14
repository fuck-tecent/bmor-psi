import Conjectures.Tfc.Tf028.NewtonInverseRadius
import Conjectures.Tfc.Tf028.NewtonPrimitive
import Conjectures.Tfc.Tf028.NewtonTail
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual subcritical source endpoint asymptotics

F027 / the p<2 inputs of G3 and G4. The literal amplitude right inverse
factorizes t=s^(2-p)(1+s^(q-2)). Actual normalized H/F then gives the leading
F, H and K coefficients at zero. No source asymptotic or tail is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace TfcTf000.NewtonSourceAsymptotics

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive TfcTf000.NewtonPohozaev

def sourceDensityExponent (params : Parameters) : ℝ := params.p / (2 - params.p)

def sourcePrimitiveExponent (params : Parameters) : ℝ := 2 / (2 - params.p)

theorem sourcePrimitiveExponent_eq_density_add_one {params : Parameters} (hp2 : params.p < 2) :
    sourcePrimitiveExponent params = sourceDensityExponent params + 1 := by
  unfold sourcePrimitiveExponent sourceDensityExponent
  field_simp [(sub_pos.mpr hp2).ne'] <;> ring

theorem sourceAmplitude_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    sourceAmplitude params 0 = 0 := by
  have h := branchInverse_left (boundary_strictMonoOn_le_two hp2.le hp.q_gt_p)
    (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [boundary_zero_p_lt_two hp2 hp.q_gt_p] at h
  simpa only [sourceAmplitude, if_pos hp2] using h

theorem sourceAmplitude_tendsto_zero {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt (sourceAmplitude params) (Ici (0 : ℝ)) 0 := by
    simpa only [sourceLevel, if_pos hp2] using
      (sourceAmplitude_continuousOn hp) (sourceLevel params) self_mem_Ici
  have h : Tendsto (sourceAmplitude params) (𝓝[>] 0) (𝓝 (sourceAmplitude params 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  simpa only [sourceAmplitude_zero hp hp2] using h

private theorem amplitude_inputs {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    0 < sourceAmplitude params t ∧
      t = (sourceAmplitude params t) ^ (2 - params.p) *
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := sourceAmplitude_branch_properties hp (show sourceLevel params < t by
    simpa only [sourceLevel, if_pos hp2] using ht)
  refine ⟨hs.1, ?_⟩
  have hpow : (sourceAmplitude params t) ^ (2 - params.p) *
      (sourceAmplitude params t) ^ (params.q - 2) =
      (sourceAmplitude params t) ^ (params.q - params.p) := by
    rw [← Real.rpow_add hs.1]
    congr 1
    ring
  calc
    t = boundaryNonlinearity params.p params.q (sourceAmplitude params t) := hs.2.1.symm
    _ = _ := by rw [boundaryNonlinearity, ← hpow]; ring

/-- The exact factorized actual density ratio above zero. -/
theorem sourceReaction_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceReaction params t / t ^ sourceDensityExponent params =
      1 / (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourceDensityExponent params = params.p := by
    unfold sourceDensityExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hden : t ^ sourceDensityExponent params = (sourceAmplitude params t) ^ params.p *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourceDensityExponent params :=
        congrArg (fun z : ℝ => z ^ sourceDensityExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he]
  rw [sourceReaction_eq_amplitude_power, hden]
  field_simp [(Real.rpow_pos_of_pos hs.1 params.p).ne',
    (Real.rpow_pos_of_pos hbase (sourceDensityExponent params)).ne'] <;> ring

/-- The exact factorized normalized primitive ratio above zero. -/
theorem sourcePrimitive_scaled_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourcePrimitive params t / t ^ sourcePrimitiveExponent params =
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) /
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourcePrimitiveExponent params := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have he : (2 - params.p) * sourcePrimitiveExponent params = 2 := by
    unfold sourcePrimitiveExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hden : t ^ sourcePrimitiveExponent params = (sourceAmplitude params t) ^ (2 : ℕ) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourcePrimitiveExponent params := by
    calc
      _ = ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) ^ sourcePrimitiveExponent params :=
        congrArg (fun z : ℝ => z ^ sourcePrimitiveExponent params) hs.2
      _ = _ := by rw [Real.mul_rpow (Real.rpow_pos_of_pos hs.1 _).le hbase.le,
        ← Real.rpow_mul hs.1.le, he, Real.rpow_ofNat]
  have hnum : sourcePrimitive params t = (sourceAmplitude params t) ^ (2 : ℕ) *
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [sourcePrimitive, amplitudePrimitive, hqpow]
    ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')

/-- The exact factorized literal H/F ratio divided by its actual level. -/
theorem sourceRatio_div_level_eq {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {t : ℝ} (ht : 0 < t) :
    sourceRatio params t / t =
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) /
        (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
  have hs := amplitude_inputs hp hp2 ht
  have hbase : 0 < 1 + (sourceAmplitude params t) ^ (params.q - 2) := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _)
  have hpow : (sourceAmplitude params t) ^ params.p * (sourceAmplitude params t) ^ (2 - params.p) =
      (sourceAmplitude params t) ^ (2 : ℕ) := by
    rw [← Real.rpow_add hs.1]
    have he : params.p + (2 - params.p) = 2 := by ring
    rw [he, Real.rpow_ofNat]
  have hFt : sourceReaction params t * t = (sourceAmplitude params t) ^ (2 : ℕ) *
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) := by
    calc
      _ = (sourceAmplitude params t) ^ params.p * t := by rw [sourceReaction_eq_amplitude_power]
      _ = (sourceAmplitude params t) ^ params.p * ((sourceAmplitude params t) ^ (2 - params.p) *
          (1 + (sourceAmplitude params t) ^ (params.q - 2))) :=
        congrArg (fun z : ℝ => (sourceAmplitude params t) ^ params.p * z) hs.2
      _ = _ := by rw [← mul_assoc, hpow]
  have hqpow : (sourceAmplitude params t) ^ params.q =
      (sourceAmplitude params t) ^ (2 : ℕ) * (sourceAmplitude params t) ^ (params.q - 2) := by
    rw [← Real.rpow_natCast (sourceAmplitude params t) 2, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hnum : sourcePrimitive params t = (sourceAmplitude params t) ^ (2 : ℕ) *
      ((2 - params.p) / 2 + (params.q - params.p) / params.q *
        (sourceAmplitude params t) ^ (params.q - 2)) := by
    rw [sourcePrimitive, amplitudePrimitive, hqpow]
    ring
  rw [sourceRatio, div_div, hFt, hnum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.1.ne')

private theorem amplitudePower_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 0) :=
  (sourceAmplitude_tendsto_zero hp hp2).rpow_const_nhds_zero (sub_pos.mpr hp.q_gt_two)

/-- Actual F(t)~t^k with its exact leading coefficient one. -/
theorem sourceReaction_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (amplitudePower_tendsto_zero hp hp2).const_add 1
  have h : Tendsto (fun t : ℝ => 1 /
      (1 + (sourceAmplitude params t) ^ (params.q - 2)) ^ sourceDensityExponent params)
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.one_rpow, inv_one, one_div] using
      (hb.rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceReaction_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- Actual normalized H(t)~(2-p)t^(k+1)/2. -/
theorem sourcePrimitive_scaled_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourcePrimitive params t / t ^ sourcePrimitiveExponent params)
      (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
  have hx := amplitudePower_tendsto_zero hp hp2
  have hn : Tendsto (fun t : ℝ => (2 - params.p) / 2 + (params.q - params.p) / params.q *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
    simpa only [mul_zero, add_zero] using (hx.const_mul ((params.q - params.p) / params.q)).const_add ((2 - params.p) / 2)
  have hb : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have hd := hb.rpow_const (p := sourcePrimitiveExponent params) (Or.inl one_ne_zero)
  have h := hn.div hd (by simp)
  simp only [Real.one_rpow, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourcePrimitive_scaled_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- The actual common K is retained: its leading linear coefficient is
proved here, without discarding any later common terms in G4.4. -/
theorem sourceRatio_div_level_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceRatio params t / t) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
  have hx := amplitudePower_tendsto_zero hp hp2
  have hn : Tendsto (fun t : ℝ => (2 - params.p) / 2 + (params.q - params.p) / params.q *
      (sourceAmplitude params t) ^ (params.q - 2)) (𝓝[>] 0) (𝓝 ((2 - params.p) / 2)) := by
    simpa only [mul_zero, add_zero] using (hx.const_mul ((params.q - params.p) / params.q)).const_add ((2 - params.p) / 2)
  have hd : Tendsto (fun t : ℝ => 1 + (sourceAmplitude params t) ^ (params.q - 2))
      (𝓝[>] 0) (𝓝 1) := by simpa only [add_zero] using hx.const_add 1
  have h := hn.div hd one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceRatio_div_level_eq hp hp2 (mem_Ioi.mp ht)).symm

/-- Actual K tends to zero at the subcritical lower source endpoint. -/
theorem sourceRatio_tendsto_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Tendsto (sourceRatio params) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (sourceRatio_div_level_tendsto_zero hp hp2).mul ht
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  exact div_mul_cancel₀ _ (mem_Ioi.mp ht0).ne'

end TfcTf000.NewtonSourceAsymptotics
end
end


section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# One parameter-only admissible neighborhood and a fixed weaker weight

F043 / TF008, weighted-map Section 1. Strict original N,p,q assumptions
produce the neighborhood; alpha admissibility and the shared sigma are
conclusions. The accepted Newton exponent bounds are reused. No selected
ground state or source asymptotic enters the choices. This file does not
claim the additional strict-loss Young/finite-bootstrap choices are paid.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace TfcTf000.NearNewtonParameters

open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonSubcriticalTailInputs

/-- The original parameter tuple changes only alpha. -/
def nearParameters (N : ℕ) (p q alpha : ℝ) : Parameters :=
  { N := N, alpha := alpha, p := p, q := q }

theorem newton_admissible {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    (nearParameters N p q 2).IsAdmissible := by
  change 1 ≤ N ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) < (N : ℝ) ∧
    ((N : ℝ) + 2) / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have heq : ((N : ℝ) + 2) / (N : ℝ) = 1 + 2 / (N : ℝ) := by
    field_simp [hN0.ne'] <;> ring
  exact ⟨by omega, by norm_num, by change (2 : ℝ) < (N : ℝ); linarith,
    by simpa only [nearParameters, heq] using hpLower,
    by simpa only [nearParameters] using hq⟩

/-- All strict original inequalities hold on an actual two-sided open
neighborhood, without an alpha-admissibility premise. -/
theorem eventually_admissible_near_two {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∀ᶠ alpha : ℝ in 𝓝 2, (nearParameters N p q alpha).IsAdmissible := by
  have hp := newton_admissible hN hpLower hq
  have hden : (N : ℝ) + 2 ≠ 0 := hp.N_add_alpha_pos.ne'
  have hlo : ContinuousAt (fun alpha : ℝ => ((N : ℝ) + alpha) / (N : ℝ)) 2 := by
    fun_prop
  have hhi : ContinuousAt (fun alpha : ℝ =>
      2 * (N : ℝ) * p / ((N : ℝ) + alpha)) 2 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hden
  have hlow : ∀ᶠ alpha : ℝ in 𝓝 2, ((N : ℝ) + alpha) / (N : ℝ) < p :=
    hlo.tendsto.eventually (gt_mem_nhds hp.2.2.2.1)
  have hhigh : ∀ᶠ alpha : ℝ in 𝓝 2,
      2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q :=
    hhi.tendsto.eventually (gt_mem_nhds hq)
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 2 by norm_num),
    gt_mem_nhds (show (2 : ℝ) < (N : ℝ) from hp.2.2.1), hlow, hhigh] with alpha ha0 haN hpalpha hqalpha
  exact ⟨hp.1, ha0, haN, hpalpha, hqalpha⟩

/-- Uniformity is before alpha and before any original ground-state choice. -/
theorem exists_admissible_window {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ alpha : ℝ, |alpha - 2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible := by
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible} ∈ 𝓝 2 :=
    eventually_admissible_near_two hN hpLower hq
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, hepsilon, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

/-- The one fixed sigma needed simultaneously by the weighted Riesz map
and the actual weaker Newton-kernel consumer exists from the original source
sector. The physical exponent m is deliberately not used as the map weight. -/
theorem exists_fixed_weight_window {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon sigma : ℝ, 0 < epsilon ∧ 0 < sigma ∧ sigma < (N : ℝ) - 2 ∧
      (N : ℝ) < sigma + ((N : ℝ) - 2) * (sourceDensityExponent (nearParameters N p q 2) - 1) ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma ∧
        sigma < (N : ℝ) - alpha := by
  have hp := newton_admissible hN hpLower hq
  obtain ⟨hk, hkm⟩ := sourceDensityExponent_subcritical_bounds hp hN rfl hpUpper
  have hk0 : 0 < sourceDensityExponent (nearParameters N p q 2) := zero_lt_one.trans hk
  have hbetween : ((N : ℝ) + 2) / sourceDensityExponent (nearParameters N p q 2) < (N : ℝ) - 2 :=
    (div_lt_iff₀ hk0).mpr hkm
  obtain ⟨sigma, hslo, hshi⟩ := exists_between hbetween
  have hs0 : 0 < sigma :=
    (div_pos hp.N_add_alpha_pos hk0).trans hslo
  have hsk : (N : ℝ) + 2 < sourceDensityExponent (nearParameters N p q 2) * sigma := by
    have h := (div_lt_iff₀ hk0).mp hslo
    nlinarith
  have hgamma : (N : ℝ) < sigma + ((N : ℝ) - 2) *
      (sourceDensityExponent (nearParameters N p q 2) - 1) := by
    have hprod : 0 < ((N : ℝ) - 2 - sigma) *
        (sourceDensityExponent (nearParameters N p q 2) - 1) :=
      mul_pos (sub_pos.mpr hshi) (sub_pos.mpr hk)
    nlinarith
  have hleft : ∀ᶠ alpha : ℝ in 𝓝 2,
      (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma :=
    (continuousAt_const.add continuousAt_id).tendsto.eventually (gt_mem_nhds hsk)
  have hright : ∀ᶠ alpha : ℝ in 𝓝 2, sigma < (N : ℝ) - alpha :=
    (continuousAt_const.sub continuousAt_id).tendsto.eventually (lt_mem_nhds hshi)
  have hs : {alpha : ℝ | (nearParameters N p q alpha).IsAdmissible ∧
      (N : ℝ) + alpha < sourceDensityExponent (nearParameters N p q 2) * sigma ∧
      sigma < (N : ℝ) - alpha} ∈ 𝓝 2 := by
    filter_upwards [eventually_admissible_near_two hN hpLower hq, hleft, hright] with alpha ha hl hr
    exact ⟨ha, hl, hr⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, sigma, hepsilon, hs0, hshi, hgamma, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

end TfcTf000.NearNewtonParameters
end
end
