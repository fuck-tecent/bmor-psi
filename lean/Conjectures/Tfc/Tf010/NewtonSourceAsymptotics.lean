import Conjectures.Tfc.Tf010.NewtonPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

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
