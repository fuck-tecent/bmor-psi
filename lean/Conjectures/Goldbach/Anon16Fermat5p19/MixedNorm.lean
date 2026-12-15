import Conjectures.Goldbach.Anon16Fermat5p19.MixedVol

noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Algebra Module MeasureTheory
open scoped nonZeroDivisors Classical
namespace Fermat519.Mixed
variable {K : Type*} [Field K] [NumberField K]

def cNorm (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  Real.sqrt |(NumberField.discr K : ℝ)| * (FractionalIdeal.absNorm I.val : ℝ)

theorem cNorm_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : 0 < cNorm I := by
  apply mul_pos
  · exact Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  exact Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.val)
    (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero)))

theorem cNorm_dualI (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    cNorm (dualI I) = (cNorm I)⁻¹ := by
  have h : ((NumberField.discr K).natAbs : ℝ) = |(NumberField.discr K : ℝ)| := by simp
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  unfold cNorm
  rw [norm_dualI, Rat.cast_mul, Rat.cast_inv, Rat.cast_inv, Rat.cast_natCast, h]
  have hx : Real.sqrt |(NumberField.discr K : ℝ)| * |(NumberField.discr K : ℝ)|⁻¹ =
      (Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ := by
    apply mul_right_cancel₀ (Real.sqrt_pos.mpr hd).ne'
    rw [mul_right_comm, Real.mul_self_sqrt hd.le, mul_inv_cancel₀ hd.ne', inv_mul_cancel₀ (Real.sqrt_pos.mpr hd).ne']
  rw [← mul_assoc, hx, mul_inv]

@[simp] theorem dualI_dualI (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : dualI (dualI I) = I := by
  apply Units.ext
  exact FractionalIdeal.dual_dual ℤ ℚ I.val

def archFactor (t : InfinitePlace K → ℝ) : ℝ := ∏ v, t v ^ v.mult

def scaleWeight (t : InfinitePlace K → ℝ) (v : InfinitePlace K) : ℝ :=
  if v.IsReal then t v else Real.sqrt 2 * t v

omit [NumberField K] in
theorem scaleWeight_real (t : InfinitePlace K → ℝ) (v : {v : InfinitePlace K // IsReal v}) :
    scaleWeight t v.val = t v.val := ite_eq_left v.property

omit [NumberField K] in
theorem scaleWeight_complex (t : InfinitePlace K → ℝ) (v : {v : InfinitePlace K // IsComplex v}) :
    scaleWeight t v.val = Real.sqrt 2 * t v.val :=
  ite_eq_right (not_isReal_iff_isComplex.mpr v.property)

omit [NumberField K] in
theorem scaleWeight_pos {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v)
    (v : InfinitePlace K) : 0 < scaleWeight t v := by
  unfold scaleWeight
  split
  · exact ht v
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (ht v)

theorem archFactor_pos {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) : 0 < archFactor t :=
  Finset.prod_pos fun i _ => pow_pos (ht i) _

theorem archFactor_scaleWeight (t : InfinitePlace K → ℝ) :
    archFactor (scaleWeight t) = 2 ^ nrComplexPlaces K * archFactor t := by
  unfold archFactor
  rw [prod_eq_prod_mul_prod, prod_eq_prod_mul_prod (fun v => t v ^ v.mult)]
  simp only [scaleWeight_real, scaleWeight_complex, mult_isComplex, mul_pow,
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, nrComplexPlaces]
  ring

theorem covolume_scaleWeight (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ) :
    (ZLattice.covolume (idealLattice K I))⁻¹ *
      (∏ v, scaleWeight t v ^ v.mult)⁻¹ = (cNorm I * archFactor t)⁻¹ := by
  change _ * (archFactor (scaleWeight t))⁻¹ = _
  rw [covolume_idealLattice, archFactor_scaleWeight, ← mul_inv, inv_pow]
  unfold cNorm
  congr 1
  have h2 : (2:ℝ)^nrComplexPlaces K ≠ 0 := by positivity
  field_simp

end Fermat519.Mixed
