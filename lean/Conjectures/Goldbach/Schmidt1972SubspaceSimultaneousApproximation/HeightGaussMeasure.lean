import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.GaussMeasure
section

open MeasureTheory Measure Set Metric ENNReal
open scoped Real

noncomputable def gaussDensity {E : Type*} [NormedAddCommGroup E] (x : E) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2))

theorem gaussDensity_def {E : Type*} [NormedAddCommGroup E] (x : E) :
    gaussDensity x = ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2)) := rfl

@[simp]
theorem gaussDensity_zero {E : Type*} [NormedAddCommGroup E] : gaussDensity (0 : E) = 1 := by
  rw [gaussDensity_def, norm_zero]
  norm_num

theorem measurable_gaussDensity {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : Measurable (gaussDensity : E → ℝ≥0∞) := by
  unfold gaussDensity; fun_prop

theorem gaussDensity_le_one {E : Type*} [NormedAddCommGroup E] (x : E) : gaussDensity x ≤ 1 := by
  rw [gaussDensity, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, sq_nonneg ‖x‖]

theorem gaussDensity_neg {E : Type*} [NormedAddCommGroup E] (x : E) :
    gaussDensity (-x) = gaussDensity x := by
  rw [gaussDensity, gaussDensity, norm_neg]

theorem lintegral_eq_lintegral_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  have h1 : ∫⁻ x, f x ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f x.1 ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  rw [h1, ← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) (fun p => f ((p.2 : ℝ) • (p.1 : E)))]
  refine lintegral_congr fun x => ?_
  have hx : (x : E) ≠ 0 := x.2
  have hn : (0 : ℝ) < ‖(x : E)‖ := by simpa using hx
  rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
    mul_inv_cancel₀ hn.ne', one_smul]

theorem lintegral_eq_lintegral_sphere' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ), f ((r : ℝ) • (u : E))
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) ∂μ.toSphere := by
  rw [lintegral_eq_lintegral_sphere μ f, lintegral_prod]
  exact (hf.comp (by fun_prop)).aemeasurable

set_option maxHeartbeats 1600000 in
theorem lintegral_gaussian_pi (ι : Type*) [Fintype ι] :
    ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2)) = 1 := by
  have hprod : ∀ y : ι → ℝ, Real.exp (-π * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-π * (y i) ^ 2) := by
    intro y
    rw [← Real.exp_sum, Finset.mul_sum]
  have hint : Integrable (fun y : ι → ℝ => ∏ i, Real.exp (-π * (y i) ^ 2)) :=
    Integrable.fintype_prod (f := fun (_ : ι) (t : ℝ) ↦ Real.exp (-π * t ^ 2))
      (μ := fun _ ↦ volume) (fun _ => integrable_exp_neg_mul_sq Real.pi_pos)
  have hone : (∫ t : ℝ, Real.exp (-π * t ^ 2)) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  have hval : ∫ y : ι → ℝ, ∏ i, Real.exp (-π * (y i) ^ 2) = 1 := by
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-π * t ^ 2)), hone, one_pow]
  calc ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2))
      = ∫⁻ y : ι → ℝ, ENNReal.ofReal (∏ i, Real.exp (-π * (y i) ^ 2)) :=
        lintegral_congr fun y => by rw [hprod]
    _ = ENNReal.ofReal (∫ y : ι → ℝ, ∏ i, Real.exp (-π * (y i) ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

theorem lintegral_gaussDensity_euclidean (ι : Type*) [Fintype ι] :
    ∫⁻ x : EuclideanSpace ℝ ι, gaussDensity x = 1 := by
  have hm : Measurable fun y : ι → ℝ => ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2)) := by
    fun_prop
  rw [← lintegral_gaussian_pi ι, ← (PiLp.volume_preserving_ofLp ι).lintegral_comp hm]
  refine lintegral_congr fun x => ?_
  rw [gaussDensity, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem lintegral_gaussDensity_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ x : E, gaussDensity x = 1 := by
  have hm : Measurable (gaussDensity : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞) := by
    unfold gaussDensity; fun_prop
  rw [← lintegral_gaussDensity_euclidean (Fin (Module.finrank ℝ E)),
    ← (stdOrthonormalBasis ℝ E).measurePreserving_repr.lintegral_comp hm]
  exact lintegral_congr fun x => by
    rw [gaussDensity, gaussDensity, (stdOrthonormalBasis ℝ E).repr.norm_map]

noncomputable def unitVolumeRadius (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : ℝ :=
  (volume (ball (0 : E) 1)).toReal ^ (-(1 / (Module.finrank ℝ E : ℝ)))

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

theorem volume_ball_one_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

theorem unitVolumeRadius_pos : 0 < unitVolumeRadius E :=
  Real.rpow_pos_of_pos volume_ball_one_pos _

theorem volume_closedBall_unitVolumeRadius :
    volume (closedBall (0 : E) (unitVolumeRadius E)) = 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h1 : closedBall (0 : E) (unitVolumeRadius E) = univ := by
      ext x; simp [Subsingleton.elim x (0 : E), unitVolumeRadius_pos.le]
    have hg : ∀ x : E, gaussDensity x = 1 := fun x => by
      rw [Subsingleton.elim x (0 : E), gaussDensity_zero]
    calc volume (closedBall (0 : E) (unitVolumeRadius E)) = ∫⁻ _ : E, 1 := by
          rw [lintegral_one, h1]
      _ = ∫⁻ x : E, gaussDensity x := lintegral_congr fun x => (hg x).symm
      _ = 1 := lintegral_gaussDensity_eq_one
  have hv : 0 < (volume (ball (0 : E) 1)).toReal := volume_ball_one_pos
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  rw [Measure.addHaar_closedBall volume 0 unitVolumeRadius_pos.le, unitVolumeRadius,
    ← Real.rpow_natCast ((volume (ball (0 : E) 1)).toReal ^ (-(1 / (Module.finrank ℝ E : ℝ))))
      (Module.finrank ℝ E),
    ← Real.rpow_mul hv.le,
    show -(1 / (Module.finrank ℝ E : ℝ)) * (Module.finrank ℝ E : ℝ) = -1 by field_simp,
    Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ENNReal.inv_mul_cancel (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]

end
