import Conjectures.Tfc.Route252Part01.Spectral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route252Helpers

abbrev X3 := EuclideanSpace ℝ (Fin 3)

noncomputable def KFun (z : X3) : ℝ :=
  if z = 0 then 0 else
    Real.Gamma (((3 : ℕ) - (1 : ℝ)) / 2) /
      (Real.pi ^ (((3 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) / 2)) *
      ‖z‖ ^ ((1 : ℝ) - (3 : ℕ))

noncomputable def vfFun (x : X3) : ℝ := (1 + ‖x‖ ^ 2 / 100)⁻¹

noncomputable def tpFun (x : X3) : ISet :=
  ⟨max (-1) (min 1 (2 * vfFun x - 1)),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma KFun_eq {z : X3} (hz : z ≠ 0) :
    KFun z = 1 / (2 * Real.pi ^ 2 * ‖z‖ ^ 2) := by
  dsimp only [KFun]
  rw [if_neg hz]
  have h1 : (((3 : ℕ) : ℝ) - (1 : ℝ)) / 2 = 1 := by norm_num
  have h2 : (1 : ℝ) - ((3 : ℕ) : ℝ) = -2 := by norm_num
  have h3 : (((3 : ℕ) : ℝ) / 2) = 3 / 2 := by norm_num
  rw [h1, h2, h3, Real.Gamma_one, Real.Gamma_one_half_eq, Real.rpow_one]
  have hpi : Real.pi ^ (3 / 2 : ℝ) * Real.sqrt Real.pi = Real.pi ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hz_pos.le]
    norm_cast
  rw [hpow]
  have hden : Real.pi ^ (3 / 2 : ℝ) * 2 * Real.sqrt Real.pi = 2 * Real.pi ^ 2 := by
    linarith [show Real.pi ^ (3 / 2 : ℝ) * 2 * Real.sqrt Real.pi =
      2 * (Real.pi ^ (3 / 2 : ℝ) * Real.sqrt Real.pi) by ring, hpi]
  rw [hden]
  ring

lemma KFun_nonneg (z : X3) : 0 ≤ KFun z := by
  by_cases hz : z = 0
  · simp [KFun, hz]
  · rw [KFun_eq hz]; positivity

lemma KFun_symm (z : X3) : KFun (-z) = KFun z := by
  by_cases hz : z = 0
  · simp [KFun, hz]
  · rw [KFun_eq (neg_ne_zero.mpr hz), KFun_eq hz, norm_neg]

lemma KFun_of_norm_eq {z₁ z₂ : X3} (h : ‖z₁‖ = ‖z₂‖) : KFun z₁ = KFun z₂ := by
  by_cases h1 : z₁ = 0
  · subst h1
    have h2 : z₂ = 0 := norm_eq_zero.mp (by simpa using h.symm)
    subst h2; rfl
  · have h2 : z₂ ≠ 0 := by intro hz; subst hz; exact h1 (norm_eq_zero.mp (by simpa using h))
    rw [KFun_eq h1, KFun_eq h2, h]

lemma measurable_KFun : Measurable KFun := by
  refine Measurable.ite (measurableSet_singleton (0 : X3)) measurable_const ?_
  fun_prop

lemma vfFun_pos (x : X3) : 0 < vfFun x := by
  dsimp only [vfFun]; positivity

lemma vfFun_le_one (x : X3) : vfFun x ≤ 1 := by
  dsimp only [vfFun]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])

lemma tpFun_val (x : X3) : (tpFun x).val = 2 * vfFun x - 1 := by
  dsimp only [tpFun]
  have h1 : 0 < vfFun x := vfFun_pos x
  have h2 : vfFun x ≤ 1 := vfFun_le_one x
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma vFun_tpFun (x : X3) : vFun (tpFun x) = vfFun x := by
  dsimp only [vFun]
  rw [tpFun_val]
  ring

lemma continuous_vfFun : Continuous vfFun := by
  unfold vfFun
  exact Continuous.inv₀ (continuous_const.add ((continuous_norm.pow 2).div_const 100))
    (fun x => (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2 / 100).ne')

lemma continuous_tpFun : Continuous tpFun := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min ((continuous_const.mul continuous_vfFun).sub continuous_const))

/-! ### Section 1: Householder Reflection and 3D Spherical Coordinates -/

noncomputable def e2 : X3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

lemma norm_e2 : ‖e2‖ = 1 := by
  have hsq : ‖e2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [e2, EuclideanSpace.single, PiLp.single_apply]
  nlinarith [norm_nonneg e2]

lemma inner_e2 (y : X3) : @inner ℝ X3 _ e2 y = y 2 := by
  dsimp only [e2]
  rw [EuclideanSpace.inner_single_left]
  simp

noncomputable def householder (w : X3) (hw : ‖w‖ = 1) : X3 ≃ₗᵢ[ℝ] X3 :=
  let hw_inner : @inner ℝ X3 _ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  let f : X3 →ₗ[ℝ] X3 := LinearMap.id - (2 : ℝ) • ((innerSL ℝ w).toLinearMap.smulRight w)
  have hf_apply : ∀ y : X3, f y = y - (2 * @inner ℝ X3 _ w y) • w := fun y => by
    simp [f, mul_smul]
  have hf_invol : Function.Involutive f := fun y => by
    rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, hw_inner, mul_one, sub_sub, ← add_smul]
    have : 2 * @inner ℝ X3 _ w y + 2 * (@inner ℝ X3 _ w y - 2 * @inner ℝ X3 _ w y) = 0 := by ring
    rw [this, zero_smul, sub_zero]
  have hf_norm : ∀ y : X3, ‖f y‖ = ‖y‖ := fun y => by
    have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hf_apply,
        inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hw_inner, real_inner_comm w y]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (f y), norm_nonneg y]
  { LinearEquiv.ofInvolutive f hf_invol with norm_map' := hf_norm }

lemma householder_apply (w : X3) (hw : ‖w‖ = 1) (y : X3) :
    householder w hw y = y - (2 * @inner ℝ X3 _ w y) • w := by
  simp [householder, mul_smul]

lemma exists_rot_to_e2 (x : X3) : ∃ R : X3 ≃ₗᵢ[ℝ] X3, R x = ‖x‖ • e2 := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨LinearIsometryEquiv.refl ℝ X3, by simp⟩
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : X3 := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    by_cases hue : u = e2
    · refine ⟨LinearIsometryEquiv.refl ℝ X3, ?_⟩
      change x = ‖x‖ • e2
      rw [← hue]
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    · set d : X3 := u - e2
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hue
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      set w : X3 := ‖d‖⁻¹ • d
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos),
          inv_mul_cancel₀ hd_pos.ne']
      refine ⟨householder w hw_norm, ?_⟩
      have hfu : householder w hw_norm u = e2 := by
        rw [householder_apply]
        have h2wu : 2 * @inner ℝ X3 _ w u = ‖d‖ := by
          dsimp only [w]
          rw [inner_smul_left]
          simp only [conj_trivial]
          have hdu : 2 * @inner ℝ X3 _ d u = ‖d‖ ^ 2 := by
            have hd2 : ‖d‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ X3 _ u e2 + ‖e2‖ ^ 2 := by
              dsimp only [d]; rw [norm_sub_sq_real]
            rw [hu_norm, norm_e2] at hd2
            have h1 : @inner ℝ X3 _ d u = ‖u‖ ^ 2 - @inner ℝ X3 _ e2 u := by
              dsimp only [d]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
            rw [hu_norm, real_inner_comm u e2] at h1
            linarith
          have : 2 * (‖d‖⁻¹ * @inner ℝ X3 _ d u) = ‖d‖⁻¹ * (2 * @inner ℝ X3 _ d u) := by ring
          rw [this, hdu, sq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
        rw [h2wu]
        dsimp only [w, d]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
        abel
      have hx_eq : x = ‖x‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      conv_lhs => rw [hx_eq]
      rw [map_smul, hfu]

/-- Volume-preserving measurable equivalence X3 ≃ᵐ ℝ × (ℝ × ℝ), x ↦ (x 2, (x 0, x 1)). -/
noncomputable def e3ToProd : X3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow)))

lemma e3ToProd_apply (y : X3) : e3ToProd y = (y 2, (y 0, y 1)) := rfl

lemma norm_sq_e3ToProd (y : X3) :
    ‖y‖ ^ 2 = (y 2) ^ 2 + ((y 0) ^ 2 + (y 1) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

lemma measurePreserving_e3ToProd : MeasurePreserving e3ToProd volume volume := by
  dsimp only [e3ToProd]
  refine ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp ?_
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

/-- 3D axisymmetric lintegral in spherical coordinates:
    ∫⁻ y : X3, H ‖y‖ (y 2) = 2π * ∫⁻ s ∈ (0, ∞), ∫⁻ θ ∈ (0, π), s^2 sin θ * H s (s cos θ). -/
lemma lintegral_spherical_3d {H : ℝ → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ y : X3, H ‖y‖ (y 2) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (s ^ 2 * Real.sin θ) * H s (s * Real.cos θ) := by
  have h1 : ∫⁻ y : X3, H ‖y‖ (y 2) =
      ∫⁻ p : ℝ × (ℝ × ℝ), H (Real.sqrt (p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))) p.1 := by
    have hcomp : (fun y : X3 => H ‖y‖ (y 2)) =
        fun y => (fun p : ℝ × (ℝ × ℝ) => H (Real.sqrt (p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))) p.1) (e3ToProd y) := by
      ext y
      simp only [e3ToProd_apply, ← norm_sq_e3ToProd y, Real.sqrt_sq (norm_nonneg y)]
    rw [hcomp]
    exact measurePreserving_e3ToProd.lintegral_comp_emb e3ToProd.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => H (Real.sqrt (p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))) p.1)
  rw [h1]
  have hmeas_prod : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      H (Real.sqrt (p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))) p.1) := by
    have hpair : Measurable (fun p : ℝ × (ℝ × ℝ) =>
        (Real.sqrt (p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)), p.1)) := by fun_prop
    exact hH.comp hpair
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ z : ℝ,
      ∫⁻ q : ℝ × ℝ, H (Real.sqrt (z ^ 2 + (q.1 ^ 2 + q.2 ^ 2))) z =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * H (Real.sqrt (z ^ 2 + ρ ^ 2)) z := by
    intro z
    rw [← lintegral_comp_polarCoord_symm]
    simp only [polarCoord_target, polarCoord_symm_apply]
    have hsq : ∀ p : ℝ × ℝ, (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      intro p
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    simp_rw [hsq]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp only [smul_eq_mul]
    have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * H (Real.sqrt (z ^ 2 + p.1 ^ 2)) z) := by
      have hp : Measurable (fun p : ℝ × ℝ => (Real.sqrt (z ^ 2 + p.1 ^ 2), z)) := by fun_prop
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (hH.comp hp)
    rw [lintegral_prod _ hm1.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have hvol : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
      congr 1; ring
    simp_rw [hvol, mul_comm _ (ENNReal.ofReal (2 * Real.pi))]
    have hm2 : Measurable (fun ρ : ℝ => ENNReal.ofReal ρ * H (Real.sqrt (z ^ 2 + ρ ^ 2)) z) := by
      have hp : Measurable (fun ρ : ℝ => (Real.sqrt (z ^ 2 + ρ ^ 2), z)) := by fun_prop
      exact ENNReal.measurable_ofReal.mul (hH.comp hp)
    rw [lintegral_const_mul _ hm2]
  simp_rw [hinner]
  rw [lintegral_const_mul]
  swap
  · have hm_zr : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.2 * H (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) p.1) := by
      have hp : Measurable (fun p : ℝ × ℝ => (Real.sqrt (p.1 ^ 2 + p.2 ^ 2), p.1)) := by fun_prop
      exact (ENNReal.measurable_ofReal.comp measurable_snd).mul (hH.comp hp)
    exact hm_zr.lintegral_prod_right'
  congr 1
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if 0 < p.2 then ENNReal.ofReal p.2 * H (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) p.1 else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    have hp : Measurable (fun p : ℝ × ℝ => (Real.sqrt (p.1 ^ 2 + p.2 ^ 2), p.1)) := by fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_snd).mul (hH.comp hp)
  have hstep3a : (∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * H (Real.sqrt (z ^ 2 + ρ ^ 2)) z) =
      ∫⁻ p : ℝ × ℝ, F p := by
    rw [Measure.volume_eq_prod, lintegral_prod F hF_meas.aemeasurable]
    refine lintegral_congr (fun z => ?_)
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr (fun ρ => ?_)
    dsimp only [F, Set.indicator, Set.mem_Ioi]
    by_cases hρ : 0 < ρ <;> simp [hρ]
  rw [hstep3a, ← lintegral_comp_polarCoord_symm]
  simp only [polarCoord_target, polarCoord_symm_apply, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hF_comp : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    refine Measurable.mul (by fun_prop) (hF_meas.comp (by fun_prop))
  rw [lintegral_prod _ hF_comp.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  dsimp only
  have hs_pos : 0 < s := hs
  have hsub : Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hrestrict : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal s * F (s * Real.cos θ, s * Real.sin θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        (Ioo (0 : ℝ) Real.pi).indicator
          (fun θ => ENNReal.ofReal (s ^ 2 * Real.sin θ) * H s (s * Real.cos θ)) θ := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    dsimp only [F, Set.indicator, Set.mem_Ioo]
    have hsin_iff : 0 < s * Real.sin θ ↔ 0 < θ ∧ θ < Real.pi := by
      rw [mul_pos_iff_of_pos_left hs_pos]
      constructor
      · intro hsin
        refine ⟨?_, hθ.2⟩
        by_contra hle
        push Not at hle
        have hsin_le : Real.sin θ ≤ 0 := by
          have h1 : 0 ≤ Real.sin (-θ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1])
          rw [Real.sin_neg] at h1
          linarith
        linarith
      · rintro ⟨h1, h2⟩
        exact Real.sin_pos_of_pos_of_lt_pi h1 h2
    by_cases hθ0 : θ ∈ Ioo (0 : ℝ) Real.pi
    · have h1 : 0 < s * Real.sin θ := hsin_iff.mpr hθ0
      rw [if_pos h1, if_pos hθ0]
      have hsq : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
        calc (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2
            = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hs_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul hs_pos.le]
      congr 2; ring
    · have h1 : ¬ 0 < s * Real.sin θ := mt hsin_iff.mp hθ0
      rw [if_neg h1, if_neg hθ0, mul_zero]
  rw [hrestrict, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub]

lemma lintegral_radial_3d {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : X3, h ‖y‖ =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * h s := by
  have hH : Measurable (Function.uncurry (fun r (_ : ℝ) => h r)) := hh.comp measurable_fst
  have hsph := lintegral_spherical_3d hH
  rw [hsph]
  have hsin_int : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) = ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Real.continuous_sin.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall
        (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)))]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (s ^ 2 * Real.sin θ) * h s =
        ENNReal.ofReal 2 * (ENNReal.ofReal (s ^ 2) * h s) := by
    intro s _
    have hrew : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (s ^ 2 * Real.sin θ) * h s =
          (ENNReal.ofReal (s ^ 2) * h s) * ENNReal.ofReal (Real.sin θ) := by
      intro θ _
      rw [ENNReal.ofReal_mul (sq_nonneg s)]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hrew, lintegral_const_mul _ (by fun_prop), hsin_int, mul_comm]
  have hm_rad : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2) * h x) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul hh
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul _ hm_rad,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 2; ring

lemma integral_radial_3d_of_nonneg {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ r, 0 ≤ g r) (hg_int : Integrable (fun y : X3 => g ‖y‖)) :
    IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Ioi 0) ∧
    ∫ y : X3, g ‖y‖ = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * g s := by
  have hlint := lintegral_radial_3d (h := fun s => ENNReal.ofReal (g s)) (by fun_prop)
  have hlt : ∫⁻ y : X3, ENNReal.ofReal (g ‖y‖) < ∞ := by
    have h1 := hg_int.2
    refine lt_of_le_of_lt ?_ h1
    refine lintegral_mono (fun y => ?_)
    rw [Real.enorm_eq_ofReal (hg_nn ‖y‖)]
  rw [hlint] at hlt
  have hpi_ne : ENNReal.ofReal (4 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  have hs_lt : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (g s) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpi_ne] at hlt
    exact lt_irrefl _ hlt
  have hs_int : IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Ioi 0) := by
    refine ⟨(Measurable.mul (by fun_prop) hg_meas).aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ s in Ioi (0 : ℝ), ‖s ^ 2 * g s‖ₑ =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (g s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      rw [Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg s) (hg_nn s)), ENNReal.ofReal_mul (sq_nonneg s)]
    rw [HasFiniteIntegral, heq]; exact hs_lt
  refine ⟨hs_int, ?_⟩
  have hL : ∫ y : X3, g ‖y‖ = (∫⁻ y : X3, ENNReal.ofReal (g ‖y‖)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun y => hg_nn ‖y‖))
      (hg_meas.comp continuous_norm.measurable).aestronglyMeasurable
  have hR : ∫ s in Ioi (0 : ℝ), s ^ 2 * g s =
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (g s)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun s => mul_nonneg (sq_nonneg s) (hg_nn s)))
      (Measurable.mul (by fun_prop) hg_meas).aestronglyMeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [ENNReal.ofReal_mul (sq_nonneg s)]
  rw [hL, hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hR]

lemma integral_radial_3d {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun y : X3 => g ‖y‖)) :
    IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Ioi 0) ∧
    ∫ y : X3, g ‖y‖ = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * g s := by
  let gp : ℝ → ℝ := fun s => max (g s) 0
  let gm : ℝ → ℝ := fun s => max (-g s) 0
  have hgp_int : Integrable (fun y : X3 => gp ‖y‖) := hg_int.pos_part
  have hgm_int : Integrable (fun y : X3 => gm ‖y‖) := hg_int.neg.pos_part
  have hp := integral_radial_3d_of_nonneg (hg_meas.max measurable_const) (fun r => le_max_right _ _) hgp_int
  have hgm_meas : Measurable gm := hg_meas.neg.max measurable_const
  have hm := integral_radial_3d_of_nonneg hgm_meas (fun r => le_max_right _ _) hgm_int
  have hsplit_y : (fun y : X3 => g ‖y‖) = fun y => gp ‖y‖ - gm ‖y‖ := by
    ext y; dsimp only [gp, gm]; rcases le_total 0 (g ‖y‖) with h | h <;> simp [max_eq_left, max_eq_right, h] <;> linarith
  have hsplit_s : (fun s : ℝ => s ^ 2 * g s) = fun s => s ^ 2 * gp s - s ^ 2 * gm s := by
    ext s; dsimp only [gp, gm]; rcases le_total 0 (g s) with h | h <;> simp [max_eq_left, max_eq_right, h] <;> ring
  refine ⟨by rw [hsplit_s]; exact hp.1.sub hm.1, ?_⟩
  rw [hsplit_y, integral_sub hgp_int hgm_int, hp.2, hm.2, hsplit_s, integral_sub hp.1 hm.1]
  ring

/-! ### Section 2: Exact Spherical Average of the Riesz Kernel 1 / (2 π² ‖x - y‖²) -/

lemma integral_sin_div_quad {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : s ≠ r) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ) =
      (1 / (r * s)) * Real.log (|(r + s) / (r - s)|) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hden_pos : ∀ θ : ℝ, 0 < r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
    intro θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 < (r - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    nlinarith [mul_pos hr hs]
  let F : ℝ → ℝ := fun θ => (1 / (2 * r * s)) * Real.log (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) θ := by
    intro θ _
    have hinner : HasDerivAt (fun t => r ^ 2 + s ^ 2 - 2 * r * s * Real.cos t)
        (2 * r * s * Real.sin θ) θ := by
      have h1 := ((Real.hasDerivAt_cos θ).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
      refine h1.congr_deriv ?_; ring
    have hlog := (hinner.log (hden_pos θ).ne').const_mul (1 / (2 * r * s))
    refine hlog.congr_deriv ?_
    field_simp [hr.ne', hs.ne', (hden_pos θ).ne']
  have hcont : Continuous (fun θ => Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) :=
    Real.continuous_sin.div (by fun_prop) (fun θ => (hden_pos θ).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  rw [Real.cos_pi, Real.cos_zero]
  have hadd : r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (r + s) ^ 2 := by ring
  have hsub : r ^ 2 + s ^ 2 - 2 * r * s * 1 = (r - s) ^ 2 := by ring
  rw [hadd, hsub]
  have hlog1 : Real.log ((r + s) ^ 2) = 2 * Real.log |r + s| := by
    rw [← sq_abs (r + s), Real.log_pow]; ring
  have hlog2 : Real.log ((r - s) ^ 2) = 2 * Real.log |r - s| := by
    rw [← sq_abs (r - s), Real.log_pow]; ring
  rw [hlog1, hlog2, abs_div, Real.log_div (abs_ne_zero.mpr (by linarith)) (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm))]
  ring

/-- Spherical average of KFun (x - y) * g ‖y‖ in lintegral form for x ≠ 0. -/
lemma lintegral_K_radial_3d {x : X3} (hx : x ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * g ‖y‖ =
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (Real.pi * ‖x‖) * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * g s := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  obtain ⟨R, hRx⟩ := exists_rot_to_e2 x
  -- Rotate y ↦ R.symm y
  have hrot : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * g ‖y‖ =
      ∫⁻ y : X3, ENNReal.ofReal (KFun (r • e2 - y)) * g ‖y‖ := by
    have hcomp : (fun y : X3 => ENNReal.ofReal (KFun (x - y)) * g ‖y‖) =
        fun y => (fun z : X3 => ENNReal.ofReal (KFun (r • e2 - z)) * g ‖z‖) (R y) := by
      ext y
      simp only [LinearIsometryEquiv.norm_map]
      congr 2
      apply KFun_of_norm_eq
      rw [← hRx, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hcomp]
    convert R.measurePreserving.lintegral_comp_emb R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : X3 => ENNReal.ofReal (KFun (r • e2 - z)) * g ‖z‖)
  rw [hrot]
  -- Express KFun (r • e2 - y) as a function of (‖y‖, y 2)
  let H : ℝ → ℝ → ℝ≥0∞ := fun s z =>
    if s ^ 2 + r ^ 2 - 2 * r * z = 0 then 0
    else ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * (s ^ 2 + r ^ 2 - 2 * r * z))) * g s
  have hH_meas : Measurable (Function.uncurry H) := by
    refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const ?_
    exact Measurable.mul (by fun_prop) (hg.comp measurable_fst)
  have hrew_y : ∀ y : X3, ENNReal.ofReal (KFun (r • e2 - y)) * g ‖y‖ = H ‖y‖ (y 2) := by
    intro y
    have hnsq : ‖r • e2 - y‖ ^ 2 = ‖y‖ ^ 2 + r ^ 2 - 2 * r * y 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_e2, mul_one,
        inner_smul_left, inner_e2]
      simp only [conj_trivial]; ring
    dsimp only [H]
    by_cases h0 : r • e2 - y = 0
    · have hsq0 : ‖y‖ ^ 2 + r ^ 2 - 2 * r * y 2 = 0 := by rw [← hnsq, h0, norm_zero, zero_pow (by decide)]
      rw [h0, KFun, if_pos rfl, ENNReal.ofReal_zero, zero_mul, if_pos hsq0]
    · have hsq_pos : 0 < ‖y‖ ^ 2 + r ^ 2 - 2 * r * y 2 := by
        rw [← hnsq]; exact sq_pos_of_pos (norm_pos_iff.mpr h0)
      rw [KFun_eq h0, hnsq, if_neg hsq_pos.ne']
  simp_rw [hrew_y]
  rw [lintegral_spherical_3d hH_meas, ← lintegral_const_mul]
  swap
  · have hm_st : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2) * H p.1 (p.1 * Real.cos p.2)) := by
      have hp1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2)) := by fun_prop
      have hp2 : Measurable (fun p : ℝ × ℝ => (p.1, p.1 * Real.cos p.2)) := by fun_prop
      exact hp1.mul (hH_meas.comp hp2)
    exact hm_st.lintegral_prod_right'
  refine lintegral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hae : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
  filter_upwards [hae] with s hne hs
  have hs_pos : 0 < s := hs
  have hden_pos : ∀ θ : ℝ, 0 < r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
    intro θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 < (r - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    nlinarith [mul_pos hr hs_pos]
  have hinner_eq : ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (s ^ 2 * Real.sin θ) * H s (s * Real.cos θ) =
      ENNReal.ofReal (s ^ 2 / (2 * Real.pi ^ 2)) * g s *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
    have hdp := hden_pos θ
    have hdp' : s ^ 2 + r ^ 2 - 2 * r * (s * Real.cos θ) = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by ring
    dsimp only [H]
    rw [hdp', if_neg hdp.ne']
    have hcomb1 : ENNReal.ofReal (s ^ 2 * Real.sin θ) *
        (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ))) * g s) =
        (ENNReal.ofReal (s ^ 2 * Real.sin θ) *
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)))) * g s := by ring
    have hcomb2 : ENNReal.ofReal (s ^ 2 / (2 * Real.pi ^ 2)) * g s *
        ENNReal.ofReal (Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) =
        (ENNReal.ofReal (s ^ 2 / (2 * Real.pi ^ 2)) *
          ENNReal.ofReal (Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ))) * g s := by ring
    rw [hcomb1, hcomb2, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg s) hsin_nn),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [Real.pi_pos.ne', hdp.ne']
  rw [hinner_eq]
  have hθ_int : ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) =
      ENNReal.ofReal ((1 / (r * s)) * Real.log (|(r + s) / (r - s)|)) := by
    have hcont : Continuous (fun θ => Real.sin θ / (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)) :=
      Real.continuous_sin.div (by fun_prop) (fun θ => (hden_pos θ).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall
        (fun θ hθ => div_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le (hden_pos θ).le)))]
    rw [integral_sin_div_quad hr hs_pos hne]
  rw [hθ_int]
  have hlog_nn : 0 ≤ Real.log (|(r + s) / (r - s)|) := by
    apply Real.log_nonneg
    rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (add_pos hr hs_pos)]
    rcases le_total r s with h | h
    · rw [abs_of_nonpos (by linarith : r - s ≤ 0)]; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ r - s)]; linarith
  have hreord : ENNReal.ofReal (2 * Real.pi) *
      (ENNReal.ofReal (s ^ 2 / (2 * Real.pi ^ 2)) * g s *
        ENNReal.ofReal (1 / (r * s) * Real.log |(r + s) / (r - s)|)) =
      (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (s ^ 2 / (2 * Real.pi ^ 2)) *
        ENNReal.ofReal (1 / (r * s) * Real.log |(r + s) / (r - s)|)) * g s := by ring
  rw [hreord, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [Real.pi_pos.ne', hr.ne', hs_pos.ne']

lemma lintegral_K_radial_zero {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : X3, ENNReal.ofReal (KFun (0 - y)) * g ‖y‖ =
      ENNReal.ofReal (2 / Real.pi) * ∫⁻ s in Ioi (0 : ℝ), g s := by
  let h : ℝ → ℝ≥0∞ := fun s => if s = 0 then 0 else ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2)) * g s
  have hh : Measurable h :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (Measurable.mul (by fun_prop) hg)
  have hrew : ∀ y : X3, ENNReal.ofReal (KFun (0 - y)) * g ‖y‖ = h ‖y‖ := by
    intro y
    rw [zero_sub, KFun_symm]
    dsimp only [h]
    by_cases hy : y = 0
    · subst hy; simp [KFun]
    · rw [KFun_eq hy, if_neg (norm_ne_zero_iff.mpr hy)]
  simp_rw [hrew]
  rw [lintegral_radial_3d hh]
  have hsim : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * h s = ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) * g s := by
    intro s hs
    have hs_pos : 0 < s := hs
    dsimp only [h]
    rw [if_neg hs_pos.ne', ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg s)]
    congr 2
    field_simp [Real.pi_pos.ne', hs_pos.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hsim, lintegral_const_mul _ hg, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [Real.pi_pos.ne']
  ring

lemma integral_K_radial_3d_of_nonneg {x : X3} (hx : x ≠ 0) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_int : Integrable (fun y : X3 => KFun (x - y) * g ‖y‖)) :
    IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) (Ioi 0) ∧
    ∫ y : X3, KFun (x - y) * g ‖y‖ =
      (1 / (Real.pi * ‖x‖)) * ∫ s in Ioi (0 : ℝ), s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlint := lintegral_K_radial_3d hx (g := fun s => ENNReal.ofReal (g s)) (by fun_prop)
  have hker_nn : ∀ s ∈ Ioi (0 : ℝ), s ≠ ‖x‖ →
      0 ≤ s / (Real.pi * ‖x‖) * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) := by
    intro s hs hne
    have hs_pos : 0 < s := hs
    have hlog : 0 ≤ Real.log (|(‖x‖ + s) / (‖x‖ - s)|) := by
      apply Real.log_nonneg
      rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (add_pos hr hs_pos)]
      rcases le_total ‖x‖ s with h | h
      · rw [abs_of_nonpos (by linarith : ‖x‖ - s ≤ 0)]; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - s)]; linarith
    exact mul_nonneg (div_nonneg hs_pos.le (by positivity)) hlog
  have hlt : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (g ‖y‖) < ∞ := by
    refine lt_of_le_of_lt ?_ hg_int.2
    refine lintegral_mono (fun y => ?_)
    rw [← ENNReal.ofReal_mul (KFun_nonneg _), Real.enorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (hg_nn ‖y‖))]
  rw [hlint] at hlt
  have hmeas_s : Measurable (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) := by fun_prop
  have hae : ∀ᵐ s ∂volume, s ≠ ‖x‖ := by rw [ae_iff]; simp
  have hs_lt : ∫⁻ s in Ioi (0 : ℝ), ‖s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s‖ₑ < ∞ := by
    have heq : ENNReal.ofReal (1 / (Real.pi * ‖x‖)) *
        ∫⁻ s in Ioi (0 : ℝ), ‖s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s‖ₑ =
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s / (Real.pi * ‖x‖) * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * ENNReal.ofReal (g s) := by
      rw [← lintegral_const_mul _ hmeas_s.eNorm]
      refine lintegral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with s hne hs
      have hs_pos : 0 < s := hs
      have hlog_nn : 0 ≤ Real.log (|(‖x‖ + s) / (‖x‖ - s)|) := by
        have hk := hker_nn s hs hne
        exact nonneg_of_mul_nonneg_right hk (div_pos hs_pos (by positivity))
      rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg hs_pos.le hlog_nn) (hg_nn s)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hker_nn s hs hne)]
      congr 1; ring
    have hc_ne : ENNReal.ofReal (1 / (Real.pi * ‖x‖)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [div_pos one_pos (mul_pos Real.pi_pos hr)]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_ne] at heq
    rw [← heq] at hlt
    exact lt_irrefl _ hlt
  have hs_int : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) (Ioi 0) :=
    ⟨hmeas_s.aestronglyMeasurable, hs_lt⟩
  refine ⟨hs_int, ?_⟩
  have hL : ∫ y : X3, KFun (x - y) * g ‖y‖ =
      (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (g ‖y‖)).toReal := by
    have hmeas_y : Measurable (fun y : X3 => KFun (x - y) * g ‖y‖) :=
      (measurable_KFun.comp (measurable_const.sub measurable_id)).mul (hg_meas.comp continuous_norm.measurable)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (hg_nn ‖y‖)))
      hmeas_y.aestronglyMeasurable]
    congr 1
    refine lintegral_congr (fun y => ENNReal.ofReal_mul (KFun_nonneg _))
  have hR : (1 / (Real.pi * ‖x‖)) * ∫ s in Ioi (0 : ℝ), s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s =
      (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (Real.pi * ‖x‖) * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * ENNReal.ofReal (g s)).toReal := by
    rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      refine lintegral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with s hne hs
      rw [← ENNReal.ofReal_mul (hker_nn s hs hne)]
      congr 1; ring
    · change ∀ᵐ s ∂volume.restrict (Ioi 0), 0 ≤ 1 / (Real.pi * ‖x‖) * (s * Real.log |(‖x‖ + s) / (‖x‖ - s)| * g s)
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with s hne hs
      have hk := hker_nn s hs hne
      have hrew : 1 / (Real.pi * ‖x‖) * (s * Real.log |(‖x‖ + s) / (‖x‖ - s)| * g s) =
          (s / (Real.pi * ‖x‖) * Real.log |(‖x‖ + s) / (‖x‖ - s)|) * g s := by ring
      rw [hrew]; exact mul_nonneg hk (hg_nn s)
    · exact (measurable_const.mul hmeas_s).aestronglyMeasurable
  rw [hL, hlint, hR]

lemma integral_K_radial_3d {x : X3} (hx : x ≠ 0) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun y : X3 => KFun (x - y) * g ‖y‖)) :
    IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) (Ioi 0) ∧
    ∫ y : X3, KFun (x - y) * g ‖y‖ =
      (1 / (Real.pi * ‖x‖)) * ∫ s in Ioi (0 : ℝ), s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s := by
  let gp : ℝ → ℝ := fun s => max (g s) 0
  let gm : ℝ → ℝ := fun s => max (-g s) 0
  have hgp_int : Integrable (fun y : X3 => KFun (x - y) * gp ‖y‖) := by
    have heq : (fun y : X3 => KFun (x - y) * gp ‖y‖) = fun y => max (KFun (x - y) * g ‖y‖) 0 := by
      ext y; dsimp only [gp]
      rw [mul_max_of_nonneg _ _ (KFun_nonneg _), mul_zero]
    rw [heq]; exact hg_int.pos_part
  have hgm_int : Integrable (fun y : X3 => KFun (x - y) * gm ‖y‖) := by
    have heq : (fun y : X3 => KFun (x - y) * gm ‖y‖) = fun y => max (-(KFun (x - y) * g ‖y‖)) 0 := by
      ext y; dsimp only [gm]
      rw [mul_max_of_nonneg _ _ (KFun_nonneg _), mul_zero, mul_neg]
    rw [heq]; exact hg_int.neg.pos_part
  have hp := integral_K_radial_3d_of_nonneg hx (hg_meas.max measurable_const) (fun _ => le_max_right _ _) hgp_int
  have hgm_meas : Measurable gm := hg_meas.neg.max measurable_const
  have hm := integral_K_radial_3d_of_nonneg hx hgm_meas (fun _ => le_max_right _ _) hgm_int
  have hsplit_y : (fun y : X3 => KFun (x - y) * g ‖y‖) =
      fun y => KFun (x - y) * gp ‖y‖ - KFun (x - y) * gm ‖y‖ := by
    ext y; dsimp only [gp, gm]
    rcases le_total 0 (g ‖y‖) with h | h <;> simp [max_eq_left, max_eq_right, h] <;> ring
  have hsplit_s : (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) =
      fun s => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * gp s -
        s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * gm s := by
    ext s; dsimp only [gp, gm]
    rcases le_total 0 (g s) with h | h <;> simp [max_eq_left, max_eq_right, h] <;> ring
  refine ⟨by rw [hsplit_s]; exact hp.1.sub hm.1, ?_⟩
  rw [hsplit_y, integral_sub hgp_int hgm_int, hp.2, hm.2, hsplit_s, integral_sub hp.1 hm.1]
  ring

/-! ### Section 3: 1D Poisson Fourier Kernel Identity -/

lemma poisson_log_series {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ => ρ ^ (n + 1) / ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * θ))
      (-(1 / 2 : ℝ) * Real.log (1 - 2 * ρ * Real.cos θ + ρ ^ 2)) := by
  let z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ1
  have hcs := Complex.hasSum_taylorSeries_neg_log' hz_norm
  have hre := (Complex.reCLM.hasSum hcs)
  have h1z_norm : ‖1 - z‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
    dsimp only [z]
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h1z_pos : 0 < 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have h1z_ne : 1 - z ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by decide)] at h1z_norm
    linarith
  have hrhs : Complex.reCLM (-Complex.log (1 - z)) =
      -(1 / 2 : ℝ) * Real.log (1 - 2 * ρ * Real.cos θ + ρ ^ 2) := by
    change (-Complex.log (1 - z)).re = _
    rw [Complex.neg_re, Complex.log_re]
    have hlog : Real.log (1 - 2 * ρ * Real.cos θ + ρ ^ 2) = 2 * Real.log ‖1 - z‖ := by
      rw [← h1z_norm, Real.log_pow]; ring
    linarith
  rw [hrhs] at hre
  refine hre.congr_fun (fun n => ?_)
  symm
  change (z ^ (n + 1) / ((n : ℂ) + 1)).re = _
  have hz_pow : z ^ (n + 1) = ((ρ ^ (n + 1) : ℝ) : ℂ) * Complex.exp ((((n : ℝ) + 1) * θ : ℝ) * Complex.I) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2; ring
  rw [hz_pow, Complex.exp_mul_I, div_eq_mul_inv]
  have hinv : (((n : ℂ) + 1)⁻¹) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
    Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ring

lemma sin_abs_eq_abs_sin {x : ℝ} (hx : |x| ≤ Real.pi) : Real.sin |x| = |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by rwa [abs_of_nonneg h] at hx))]
  · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
    have h1 : 0 ≤ Real.sin (-x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rwa [abs_of_nonpos h] at hx)
    rw [Real.sin_neg] at h1
    linarith

lemma integrableOn_abs_log_abs_sin_half (c : ℝ) :
    IntegrableOn (fun β : ℝ => |Real.log (|Real.sin ((β - c) / 2)|)|) (Ioo (0 : ℝ) Real.pi) := by
  have hlog_int : ∀ a : ℝ, IntegrableOn (fun x : ℝ => |Real.log (|x - a|)|) (Ioo (0 : ℝ) Real.pi) := by
    intro a
    have hbase : IntervalIntegrable (fun x : ℝ => |Real.log x|) volume (0 - a) (Real.pi - a) :=
      (intervalIntegral.intervalIntegrable_log' (a := 0 - a) (b := Real.pi - a)).abs
    have hshift : IntervalIntegrable (fun x : ℝ => |Real.log (x - a)|) volume 0 Real.pi := by
      simpa [sub_eq_add_neg] using hbase.comp_sub_right a
    have hshift' : IntervalIntegrable (fun x : ℝ => |Real.log (|x - a|)|) volume 0 Real.pi := by
      simpa only [Real.log_abs] using hshift
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hshift'
  -- Periodically reduce (β - c)/2 mod π: there exists k : ℤ such that for all β ∈ (0, π),
  -- (β - c)/2 - k * π ∈ [-π/2, 3π/2], so sin((β-c)/2) vanishes at most at k*π and (k+1)*π!
  let k : ℤ := ⌊(-c) / (2 * Real.pi)⌋
  let a₁ : ℝ := c + 2 * (k : ℝ) * Real.pi
  let a₂ : ℝ := c + 2 * ((k : ℝ) + 1) * Real.pi
  have hbound : ∀ β ∈ Ioo (0 : ℝ) Real.pi,
      |Real.log (|Real.sin ((β - c) / 2)|)| ≤
        Real.log Real.pi + |Real.log (|β - a₁|)| + |Real.log (|β - a₂|)| := by
    intro β hβ
    have hk_le : (k : ℝ) ≤ (-c) / (2 * Real.pi) := Int.floor_le _
    have hk_gt : (-c) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : 2 * (k : ℝ) * Real.pi ≤ -c := by
      have := (le_div_iff₀ h2pi).mp hk_le; linarith
    have h2 : -c < 2 * ((k : ℝ) + 1) * Real.pi := by
      have := (div_lt_iff₀ h2pi).mp hk_gt; linarith
    set u : ℝ := (β - c) / 2 - (k : ℝ) * Real.pi
    have hu_pos : 0 < u := by dsimp only [u]; linarith [hβ.1]
    have hu_lt : u < 3 * Real.pi / 2 := by dsimp only [u]; linarith [hβ.2]
    have hsin_eq : |Real.sin ((β - c) / 2)| = |Real.sin u| := by
      have hrew : (β - c) / 2 = u + (k : ℝ) * Real.pi := by dsimp only [u]; ring
      rw [hrew, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [hsin_eq]
    have hsin_le1 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
    have hlog_pi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    by_cases hu_half : u ≤ Real.pi / 2
    · -- 0 < u <= π/2: (2/π) * u <= sin u <= 1, and u = (β - a₁)/2
      have hsin_ge : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu_pos.le hu_half
      have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le (by positivity) hsin_ge
      rw [abs_of_pos hsin_pos, abs_of_nonpos (Real.log_nonpos hsin_pos.le (by linarith [Real.sin_le_one u]))]
      have hu_eq : (2 / Real.pi) * u = (β - a₁) / Real.pi := by dsimp only [u, a₁]; ring
      have hba1_pos : 0 < β - a₁ := by dsimp only [a₁]; linarith [hβ.1]
      have hlog_le : Real.log ((β - a₁) / Real.pi) ≤ Real.log (Real.sin u) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div hba1_pos.ne' Real.pi_pos.ne'] at hlog_le
      have habs : |β - a₁| = β - a₁ := abs_of_pos hba1_pos
      rw [habs]
      linarith [neg_abs_le (Real.log (β - a₁)), abs_nonneg (Real.log |β - a₂|)]
    · -- π/2 < u < 3π/2: |sin u| = |sin (u - π)| >= (2/π) * |u - π| = |β - a₂| / π
      push Not at hu_half
      set v := u - Real.pi
      have hv_abs : |v| ≤ Real.pi / 2 := by
        rw [abs_le]; dsimp only [v]; constructor <;> linarith
      have hsin_v : |Real.sin u| = |Real.sin v| := by
        have : u = v + Real.pi := by dsimp only [v]; ring
        rw [this, Real.sin_add_pi, abs_neg]
      rw [hsin_v]
      by_cases hv0 : v = 0
      · -- impossible? Wait: u = π means β = a₂, where log |sin 0| = log 0 = 0!
        rw [hv0, Real.sin_zero, abs_zero, Real.log_zero, abs_zero]
        linarith [abs_nonneg (Real.log |β - a₁|), abs_nonneg (Real.log |β - a₂|)]
      · have hv_pos : 0 < |v| := abs_pos.mpr hv0
        have hsin_ge : (2 / Real.pi) * |v| ≤ |Real.sin v| := by
          have := Real.mul_le_sin (abs_nonneg v) hv_abs
          rwa [sin_abs_eq_abs_sin (by linarith [Real.pi_pos])] at this
        have hsin_pos : 0 < |Real.sin v| := lt_of_lt_of_le (by positivity) hsin_ge
        rw [abs_of_nonpos (Real.log_nonpos hsin_pos.le (Real.abs_sin_le_one v))]
        have hv_eq : (2 / Real.pi) * |v| = |β - a₂| / Real.pi := by
          have : v = (β - a₂) / 2 := by dsimp only [v, u, a₂]; ring
          rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        have hba2_pos : 0 < |β - a₂| := by
          have : |v| = |β - a₂| / 2 := by
            have : v = (β - a₂) / 2 := by dsimp only [v, u, a₂]; ring
            rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hlog_le : Real.log (|β - a₂| / Real.pi) ≤ Real.log |Real.sin v| :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_div hba2_pos.ne' Real.pi_pos.ne'] at hlog_le
        linarith [neg_abs_le (Real.log |β - a₂|), abs_nonneg (Real.log |β - a₁|)]
  have hdom : IntegrableOn (fun β : ℝ => Real.log Real.pi + |Real.log (|β - a₁|)| + |Real.log (|β - a₂|)|)
      (Ioo (0 : ℝ) Real.pi) :=
    ((integrableOn_const (by simp : volume (Ioo (0 : ℝ) Real.pi) ≠ ∞)).add (hlog_int a₁)).add (hlog_int a₂)
  have hmeas_f : Measurable (fun β : ℝ => |Real.log (|Real.sin ((β - c) / 2)|)|) :=
    continuous_abs.measurable.comp (Real.measurable_log.comp (by fun_prop))
  refine hdom.mono' hmeas_f.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with β hβ
  rw [Real.norm_eq_abs, abs_abs]
  exact hbound β hβ

/-- Core 1D Fourier kernel identity:
    ∫ β ∈ (0, π), log |sin((α + β)/2) / sin((α - β)/2)| * sin((l + 1) β) = (π / (l + 1)) * sin((l + 1) α). -/
lemma fourier_log_sin_kernel (l : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi) :
    ∫ β in Ioo (0 : ℝ) Real.pi,
      Real.log (|Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)|) * Real.sin (((l : ℝ) + 1) * β) =
      (Real.pi / ((l : ℝ) + 1)) * Real.sin (((l : ℝ) + 1) * α) := by
  let ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hρ_lo : ∀ k : ℕ, 1 / 2 ≤ ρ k := by
    intro k; dsimp only [ρ]
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hρ_hi : ∀ k : ℕ, ρ k < 1 := by
    intro k; dsimp only [ρ]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
    dsimp only [ρ]
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have hc := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
      refine hc.congr (fun k => ?_); simp [Nat.cast_add]
    simpa using tendsto_const_nhds.sub h0
  let F : ℕ → ℝ → ℝ := fun k β =>
    (1 / 2 : ℝ) * (Real.log (1 - 2 * ρ k * Real.cos (α + β) + (ρ k) ^ 2) -
      Real.log (1 - 2 * ρ k * Real.cos (α - β) + (ρ k) ^ 2)) * Real.sin (((l : ℝ) + 1) * β)
  -- Step 1: Compute exact integral of F k for each k via Poisson series + integral_tsum
  have hFk_int : ∀ k : ℕ, ∫ β in Ioo (0 : ℝ) Real.pi, F k β =
      (Real.pi / ((l : ℝ) + 1)) * (ρ k) ^ (l + 1) * Real.sin (((l : ℝ) + 1) * α) := by
    intro k
    have hρ0 : 0 ≤ ρ k := by linarith [hρ_lo k]
    have hρ1 : ρ k < 1 := hρ_hi k
    have hF_series : ∀ β : ℝ, F k β =
        ∑' n : ℕ, (2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1) * α)) *
          (Real.sin (((n : ℝ) + 1) * β) * Real.sin (((l : ℝ) + 1) * β)) := by
      intro β
      have hs1 := poisson_log_series hρ0 hρ1 (θ := α - β)
      have hs2 := poisson_log_series hρ0 hρ1 (θ := α + β)
      have hdiff := hs1.sub hs2
      have hmul := hdiff.mul_right (Real.sin (((l : ℝ) + 1) * β))
      have hrhs_eq : (-(1 / 2 : ℝ) * Real.log (1 - 2 * ρ k * Real.cos (α - β) + (ρ k) ^ 2) -
          -(1 / 2 : ℝ) * Real.log (1 - 2 * ρ k * Real.cos (α + β) + (ρ k) ^ 2)) *
          Real.sin (((l : ℝ) + 1) * β) = F k β := by
        dsimp only [F]; ring
      rw [hrhs_eq] at hmul
      rw [← hmul.tsum_eq]
      congr 1; ext n
      have htrig : Real.cos (((n : ℝ) + 1) * (α - β)) - Real.cos (((n : ℝ) + 1) * (α + β)) =
          2 * Real.sin (((n : ℝ) + 1) * α) * Real.sin (((n : ℝ) + 1) * β) := by
        have h1 : ((n : ℝ) + 1) * (α - β) = ((n : ℝ) + 1) * α - ((n : ℝ) + 1) * β := by ring
        have h2 : ((n : ℝ) + 1) * (α + β) = ((n : ℝ) + 1) * α + ((n : ℝ) + 1) * β := by ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
      calc
        ((ρ k) ^ (n + 1) / ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * (α - β)) -
          (ρ k) ^ (n + 1) / ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * (α + β))) *
          Real.sin (((l : ℝ) + 1) * β)
          = (ρ k) ^ (n + 1) / ((n : ℝ) + 1) *
            (Real.cos (((n : ℝ) + 1) * (α - β)) - Real.cos (((n : ℝ) + 1) * (α + β))) *
            Real.sin (((l : ℝ) + 1) * β) := by ring
        _ = (2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1) * α)) *
            (Real.sin (((n : ℝ) + 1) * β) * Real.sin (((l : ℝ) + 1) * β)) := by rw [htrig]; ring
    simp_rw [hF_series]
    let T : ℕ → ℝ → ℝ := fun n β =>
      (2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1) * α)) *
        (Real.sin (((n : ℝ) + 1) * β) * Real.sin (((l : ℝ) + 1) * β))
    have hT_int : ∀ n : ℕ, IntegrableOn (T n) (Ioo (0 : ℝ) Real.pi) := fun n =>
      (Continuous.integrableOn_Icc (by dsimp only [T]; fun_prop)).mono_set Ioo_subset_Icc_self
    have hT_norm_le : ∀ n : ℕ, ∫ β in Ioo (0 : ℝ) Real.pi, ‖T n β‖ ≤ 2 * Real.pi * (ρ k) ^ n := by
      intro n
      have hpt : ∀ β ∈ Ioo (0 : ℝ) Real.pi, ‖T n β‖ ≤ 2 * (ρ k) ^ n := by
        intro β _
        dsimp only [T]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_nonneg hρ0,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 : (ρ k) ^ (n + 1) ≤ (ρ k) ^ n := by
          rw [pow_succ]; nlinarith [pow_nonneg hρ0 n]
        have h2 : 2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) ≤ 2 * (ρ k) ^ n := by
          have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [mul_div_assoc]
          have := le_trans (div_le_self (pow_nonneg hρ0 _) this) h1
          linarith
        have h2_nn : 0 ≤ 2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) := by positivity
        have hs1 := Real.abs_sin_le_one (((n : ℝ) + 1) * α)
        have hs2 := Real.abs_sin_le_one (((n : ℝ) + 1) * β)
        have hs3 := Real.abs_sin_le_one (((l : ℝ) + 1) * β)
        have hprod1 : |Real.sin (((n : ℝ) + 1) * β)| * |Real.sin (((l : ℝ) + 1) * β)| ≤ 1 := by
          nlinarith [abs_nonneg (Real.sin (((n : ℝ) + 1) * β)), abs_nonneg (Real.sin (((l : ℝ) + 1) * β))]
        have hprod0 : 0 ≤ |Real.sin (((n : ℝ) + 1) * β)| * |Real.sin (((l : ℝ) + 1) * β)| :=
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
        have hstep1 : 2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) * |Real.sin (((n : ℝ) + 1) * α)| ≤ 2 * (ρ k) ^ n := by
          nlinarith [abs_nonneg (Real.sin (((n : ℝ) + 1) * α)), pow_nonneg hρ0 n]
        have hstep1_nn : 0 ≤ 2 * (ρ k) ^ (n + 1) / ((n : ℝ) + 1) * |Real.sin (((n : ℝ) + 1) * α)| :=
          mul_nonneg h2_nn (abs_nonneg _)
        nlinarith [pow_nonneg hρ0 n]
      calc
        ∫ β in Ioo (0 : ℝ) Real.pi, ‖T n β‖
          ≤ ∫ _ in Ioo (0 : ℝ) Real.pi, (2 * (ρ k) ^ n : ℝ) :=
            setIntegral_mono_on (hT_int n).norm (integrableOn_const (by simp)) measurableSet_Ioo hpt
        _ = 2 * Real.pi * (ρ k) ^ n := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
            ring
    have hT_sum : Summable (fun n : ℕ => ∫ β in Ioo (0 : ℝ) Real.pi, ‖T n β‖) :=
      Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) hT_norm_le
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (2 * Real.pi))
    rw [← integral_tsum_of_summable_integral_norm hT_int hT_sum]
    have heval : ∀ n : ℕ, ∫ β in Ioo (0 : ℝ) Real.pi, T n β =
        if n = l then (Real.pi / ((l : ℝ) + 1)) * (ρ k) ^ (l + 1) * Real.sin (((l : ℝ) + 1) * α) else 0 := by
      intro n
      dsimp only [T]
      rw [integral_const_mul, MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hss := integral_sin_mul_sin n l
      have hint_ss : ∫ θ in (0 : ℝ)..Real.pi, Real.sin (((n : ℝ) + 1) * θ) * Real.sin (((l : ℝ) + 1) * θ) =
          (Real.pi / 2) * (if n = l then (1 : ℝ) else 0) := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have := congrArg (fun z => (Real.pi / 2) * z) hss
        rw [← mul_assoc] at this
        have hcan : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [hpi_ne]
        rw [hcan, one_mul] at this
        exact this
      rw [hint_ss]
      by_cases hnl : n = l
      · subst hnl; simp; ring
      · simp [hnl]
    simp_rw [heval]
    rw [tsum_ite_eq]
  -- Step 2: Take k → ∞ by Dominated Convergence
  have hlim_rhs : Tendsto (fun k : ℕ =>
      (Real.pi / ((l : ℝ) + 1)) * (ρ k) ^ (l + 1) * Real.sin (((l : ℝ) + 1) * α))
      atTop (𝓝 ((Real.pi / ((l : ℝ) + 1)) * Real.sin (((l : ℝ) + 1) * α))) := by
    have hpow : Tendsto (fun k : ℕ => (ρ k) ^ (l + 1)) atTop (𝓝 ((1 : ℝ) ^ (l + 1))) :=
      hρ_tend.pow (l + 1)
    simpa only [one_pow, mul_one] using (tendsto_const_nhds.mul hpow).mul_const _
  let bound : ℝ → ℝ := fun β =>
    Real.log 4 + |Real.log (|Real.sin ((β - (-α)) / 2)|)| + |Real.log (|Real.sin ((β - α) / 2)|)|
  have hbound_int : IntegrableOn bound (Ioo (0 : ℝ) Real.pi) :=
    ((integrableOn_const (by simp : volume (Ioo (0 : ℝ) Real.pi) ≠ ∞)).add
      (integrableOn_abs_log_abs_sin_half (-α))).add
      (integrableOn_abs_log_abs_sin_half α)
  have hlim_int : Tendsto (fun k : ℕ => ∫ β in Ioo (0 : ℝ) Real.pi, F k β) atTop
      (𝓝 (∫ β in Ioo (0 : ℝ) Real.pi,
        Real.log (|Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)|) * Real.sin (((l : ℝ) + 1) * β))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      exact (Continuous.aestronglyMeasurable (by
        dsimp only [F]
        have hpos : ∀ θ : ℝ, 1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2 ≠ 0 := fun θ => by
          have hcos := Real.cos_le_one θ
          have hsq : 0 < (1 - ρ k) ^ 2 := sq_pos_of_pos (by linarith [hρ_hi k])
          nlinarith [hρ_lo k]
        exact ((continuous_const.mul ((Continuous.log (by fun_prop) (fun β => hpos (α + β))).sub
          (Continuous.log (by fun_prop) (fun β => hpos (α - β))))).mul (by fun_prop))))
    · intro k
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hae : ∀ᵐ β ∂volume, β ≠ α := by rw [ae_iff]; simp
      filter_upwards [hae] with β hne hβ
      -- Bound |1/2 log(1 - 2 ρ cos θ + ρ^2)| <= (1/2) log 4 + |log |sin(θ/2)||
      have hlog_bd : ∀ θ : ℝ, Real.sin (θ / 2) ≠ 0 →
          |(1 / 2 : ℝ) * Real.log (1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2)| ≤
            (1 / 2 : ℝ) * Real.log 4 + |Real.log (|Real.sin (θ / 2)|)| := by
        intro θ hsin
        have hrew : 1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2 =
            (1 - ρ k) ^ 2 + 4 * ρ k * (Real.sin (θ / 2)) ^ 2 := by
          have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
            have := Real.cos_two_mul' (θ / 2)
            rw [show 2 * (θ / 2) = θ by ring] at this
            nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
          rw [hcos]; ring
        have hlo : 2 * (Real.sin (θ / 2)) ^ 2 ≤ 1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2 := by
          rw [hrew]
          nlinarith [sq_nonneg (1 - ρ k), hρ_lo k, sq_nonneg (Real.sin (θ / 2))]
        have hhi : 1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2 ≤ 4 := by
          rw [hrew]
          have h1 : (1 - ρ k) ^ 2 ≤ 1 := by nlinarith [hρ_lo k, hρ_hi k]
          have h2 : (Real.sin (θ / 2)) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
          nlinarith [hρ_lo k, hρ_hi k]
        have h2s_pos : 0 < 2 * (Real.sin (θ / 2)) ^ 2 := by positivity
        have hpos : 0 < 1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2 := lt_of_lt_of_le h2s_pos hlo
        have hll : Real.log (2 * (Real.sin (θ / 2)) ^ 2) ≤ Real.log (1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2) :=
          Real.log_le_log h2s_pos hlo
        have hlu : Real.log (1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2) ≤ Real.log 4 :=
          Real.log_le_log hpos hhi
        have h2s_log : Real.log (2 * (Real.sin (θ / 2)) ^ 2) = Real.log 2 + 2 * Real.log |Real.sin (θ / 2)| := by
          rw [Real.log_mul (by norm_num) (sq_pos_of_ne_zero hsin).ne', ← sq_abs (Real.sin (θ / 2)), Real.log_pow]
          ring
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have habs : |Real.log (1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2)| ≤
            Real.log 4 + 2 * |Real.log (|Real.sin (θ / 2)|)| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log |Real.sin (θ / 2)|)]
          · linarith [abs_nonneg (Real.log |Real.sin (θ / 2)|)]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have hsin1_ne : Real.sin ((α + β) / 2) ≠ 0 := by
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2])).ne'
      have hsin2_ne : Real.sin ((α - β) / 2) ≠ 0 := by
        have hlt : |(α - β) / 2| < Real.pi := by
          rw [abs_lt]; constructor <;> linarith [hβ.1, hβ.2]
        intro h0
        have habs0 : Real.sin |(α - β) / 2| = 0 := by rw [sin_abs_eq_abs_sin hlt.le, h0, abs_zero]
        have hpos : 0 < |(α - β) / 2| := abs_pos.mpr (by intro h; exact hne (by linarith))
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' habs0
      have hb1 := hlog_bd (α + β) hsin1_ne
      have hb2 := hlog_bd (α - β) hsin2_ne
      have heq1 : (α + β) / 2 = (β - (-α)) / 2 := by ring
      have heq2 : |Real.sin ((α - β) / 2)| = |Real.sin ((β - α) / 2)| := by
        have : (α - β) / 2 = -((β - α) / 2) := by ring
        rw [this, Real.sin_neg, abs_neg]
      rw [heq1] at hb1
      rw [heq2] at hb2
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul]
      have hsin_le : |Real.sin (((l : ℝ) + 1) * β)| ≤ 1 := Real.abs_sin_le_one _
      have htri : |(1 / 2 : ℝ) * (Real.log (1 - 2 * ρ k * Real.cos (α + β) + (ρ k) ^ 2) -
            Real.log (1 - 2 * ρ k * Real.cos (α - β) + (ρ k) ^ 2))| ≤
          Real.log 4 + |Real.log (|Real.sin ((β - (-α)) / 2)|)| + |Real.log (|Real.sin ((β - α) / 2)|)| := by
        have hsp : (1 / 2 : ℝ) * (Real.log (1 - 2 * ρ k * Real.cos (α + β) + (ρ k) ^ 2) -
            Real.log (1 - 2 * ρ k * Real.cos (α - β) + (ρ k) ^ 2)) =
            (1 / 2 : ℝ) * Real.log (1 - 2 * ρ k * Real.cos (α + β) + (ρ k) ^ 2) -
            (1 / 2 : ℝ) * Real.log (1 - 2 * ρ k * Real.cos (α - β) + (ρ k) ^ 2) := by ring
        rw [hsp]
        exact le_trans (abs_sub _ _) (by linarith)
      have hnn : 0 ≤ Real.log 4 + |Real.log (|Real.sin ((β - (-α)) / 2)|)| + |Real.log (|Real.sin ((β - α) / 2)|)| := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith [abs_nonneg (Real.log |Real.sin ((β - (-α)) / 2)|), abs_nonneg (Real.log |Real.sin ((β - α) / 2)|)]
      calc
        |(1 / 2 : ℝ) * (Real.log (1 - 2 * ρ k * Real.cos (α + β) + (ρ k) ^ 2) -
            Real.log (1 - 2 * ρ k * Real.cos (α - β) + (ρ k) ^ 2))| * |Real.sin (((l : ℝ) + 1) * β)|
          ≤ (Real.log 4 + |Real.log (|Real.sin ((β - (-α)) / 2)|)| + |Real.log (|Real.sin ((β - α) / 2)|)|) * 1 :=
            mul_le_mul htri hsin_le (abs_nonneg _) hnn
        _ = _ := mul_one _
    · rw [ae_restrict_iff' measurableSet_Ioo]
      have hae : ∀ᵐ β ∂volume, β ≠ α := by rw [ae_iff]; simp
      filter_upwards [hae] with β hne hβ
      have hlim_th : ∀ θ : ℝ, Real.sin (θ / 2) ≠ 0 →
          Tendsto (fun k : ℕ => Real.log (1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2)) atTop
            (𝓝 (Real.log (4 * (Real.sin (θ / 2)) ^ 2))) := by
        intro θ hsin
        have hlim0 : Tendsto (fun k : ℕ => 1 - 2 * ρ k * Real.cos θ + (ρ k) ^ 2) atTop
            (𝓝 (1 - 2 * 1 * Real.cos θ + 1 ^ 2)) :=
          ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul hρ_tend).mul_const _)).add (hρ_tend.pow 2))
        have heq0 : 1 - 2 * 1 * Real.cos θ + 1 ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
        rw [heq0] at hlim0
        exact hlim0.log (by positivity)
      have hsin1_ne : Real.sin ((α + β) / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2])).ne'
      have hsin2_ne : Real.sin ((α - β) / 2) ≠ 0 := by
        have hlt : |(α - β) / 2| < Real.pi := by rw [abs_lt]; constructor <;> linarith [hβ.1, hβ.2]
        intro h0
        have hpos : 0 < |(α - β) / 2| := abs_pos.mpr (by intro h; exact hne (by linarith))
        have habs0 : Real.sin |(α - β) / 2| = 0 := by rw [sin_abs_eq_abs_sin hlt.le, h0, abs_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' habs0
      have hcomb := ((hlim_th (α + β) hsin1_ne).sub (hlim_th (α - β) hsin2_ne)).const_mul (1 / 2 : ℝ)
        |>.mul_const (Real.sin (((l : ℝ) + 1) * β))
      have hval : (1 / 2 : ℝ) * (Real.log (4 * (Real.sin ((α + β) / 2)) ^ 2) -
            Real.log (4 * (Real.sin ((α - β) / 2)) ^ 2)) =
          Real.log (|Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)|) := by
        rw [Real.log_mul (by norm_num) (sq_pos_of_ne_zero hsin1_ne).ne',
          Real.log_mul (by norm_num) (sq_pos_of_ne_zero hsin2_ne).ne',
          ← sq_abs (Real.sin ((α + β) / 2)), ← sq_abs (Real.sin ((α - β) / 2)),
          Real.log_pow, Real.log_pow, abs_div,
          Real.log_div (abs_ne_zero.mpr hsin1_ne) (abs_ne_zero.mpr hsin2_ne)]
        ring
      rw [hval] at hcomb
      exact hcomb
  simp_rw [hFk_int] at hlim_int
  exact tendsto_nhds_unique hlim_int hlim_rhs

/-! ### Section 4: Stereographic Change of Variables and Intertwining Theorem -/

noncomputable def stereoR (β : ℝ) : ℝ := 10 * Real.tan (β / 2)

lemma stereoR_pos {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Real.pi) : 0 < stereoR β := by
  dsimp only [stereoR]
  have h1 : 0 < β / 2 := by linarith [hβ.1]
  have h2 : β / 2 < Real.pi / 2 := by linarith [hβ.2]
  exact mul_pos (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2)

lemma cos_half_pos {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Real.pi) : 0 < Real.cos (β / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩

lemma vf_stereoR {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Real.pi) :
    (1 + (stereoR β) ^ 2 / 100)⁻¹ = (Real.cos (β / 2)) ^ 2 := by
  have hc := cos_half_pos hβ
  dsimp only [stereoR]
  rw [Real.tan_eq_sin_div_cos]
  have h1 : 1 + (10 * (Real.sin (β / 2) / Real.cos (β / 2))) ^ 2 / 100 =
      ((Real.cos (β / 2)) ^ 2)⁻¹ := by
    field_simp [hc.ne']
    nlinarith [Real.sin_sq_add_cos_sq (β / 2)]
  rw [h1, inv_inv]

lemma cos_sq_half (β : ℝ) : (Real.cos (β / 2)) ^ 2 = (1 + Real.cos β) / 2 := by
  have h := Real.cos_two_mul (β / 2)
  rw [show 2 * (β / 2) = β by ring] at h
  linarith

lemma tp_stereoR_val {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Real.pi) :
    2 * (1 + (stereoR β) ^ 2 / 100)⁻¹ - 1 = Real.cos β := by
  rw [vf_stereoR hβ, cos_sq_half]; ring

lemma hasDerivAt_stereoR {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt stereoR (5 / (Real.cos (β / 2)) ^ 2) β := by
  have hc := cos_half_pos hβ
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) β := by
    simpa using (hasDerivAt_id β).div_const 2
  have h2 := ((Real.hasDerivAt_tan hc.ne').comp β h1).const_mul 10
  refine h2.congr_deriv ?_
  field_simp [hc.ne']; ring

lemma stereoR_image : stereoR '' Ioo (0 : ℝ) Real.pi = Ioi (0 : ℝ) := by
  ext s
  constructor
  · rintro ⟨β, hβ, rfl⟩; exact stereoR_pos hβ
  · intro hs
    refine ⟨2 * Real.arctan (s / 10), ?_, ?_⟩
    · have h1 : 0 < Real.arctan (s / 10) := Real.arctan_pos.mpr (by linarith [hs.out])
      have h2 : Real.arctan (s / 10) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      exact ⟨by linarith, by linarith⟩
    · dsimp only [stereoR]
      rw [show 2 * Real.arctan (s / 10) / 2 = Real.arctan (s / 10) by ring, Real.tan_arctan]
      ring

lemma stereoR_injOn : InjOn stereoR (Ioo (0 : ℝ) Real.pi) := by
  intro a ha b hb hab
  dsimp only [stereoR] at hab
  have htan : Real.tan (a / 2) = Real.tan (b / 2) := by linarith
  have hhalf := Real.strictMonoOn_tan.injOn
    (⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩ : a / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩ : b / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    htan
  linarith

lemma stereoR_ratio {α β : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi) (hβ : β ∈ Ioo (0 : ℝ) Real.pi) :
    (stereoR α + stereoR β) / (stereoR α - stereoR β) =
      Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2) := by
  have hca := (cos_half_pos hα).ne'
  have hcb := (cos_half_pos hβ).ne'
  dsimp only [stereoR]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hs1 : Real.sin ((α + β) / 2) =
      Real.sin (α / 2) * Real.cos (β / 2) + Real.cos (α / 2) * Real.sin (β / 2) := by
    rw [show (α + β) / 2 = α / 2 + β / 2 by ring, Real.sin_add]
  have hs2 : Real.sin ((α - β) / 2) =
      Real.sin (α / 2) * Real.cos (β / 2) - Real.cos (α / 2) * Real.sin (β / 2) := by
    rw [show (α - β) / 2 = α / 2 - β / 2 by ring, Real.sin_sub]
  rw [hs1, hs2]
  field_simp [hca, hcb]

/-- Stereographic pullback of ∫ vf(x)^3 * F(tp(x)) dx = 250 π^2 ∫ F dμ. -/
lemma integral_vf3_comp_tp {F : ISet → ℝ} (hF : Continuous F) :
    Integrable (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) ∧
    ∫ x : X3, (vfFun x) ^ 3 * F (tpFun x) = 250 * Real.pi ^ 2 * ∫ t, F t ∂mu := by
  -- First prove integrability via upper bound |F| <= M
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t : ISet, |F t| ≤ M := by
    have hcomp : IsCompact (Set.univ : Set ISet) := isCompact_univ
    obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩ hF.abs.continuousOn
    exact ⟨|F t₀|, fun t => ht₀ (Set.mem_univ t)⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (F ⟨0, by norm_num⟩)) (hM _)
  let g : ℝ → ℝ := fun s => (1 + s ^ 2 / 100)⁻¹ ^ 3 * F ⟨max (-1) (min 1 (2 * (1 + s ^ 2 / 100)⁻¹ - 1)),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hg_cont : Continuous g := by
    have hv : Continuous (fun s : ℝ => (1 + s ^ 2 / 100)⁻¹) :=
      Continuous.inv₀ (continuous_const.add ((continuous_pow 2).div_const 100))
        (fun s => (by positivity : (0 : ℝ) < 1 + s ^ 2 / 100).ne')
    have htp : Continuous (fun s : ℝ => (⟨max (-1) (min 1 (2 * (1 + s ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : ISet)) :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min ((continuous_const.mul hv).sub continuous_const))) _
    exact (hv.pow 3).mul (hF.comp htp)
  have hfn_eq : (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) = fun x => g ‖x‖ := by
    ext x; rfl
  -- Prove integrability of (vfFun x)^3 on X3 via lintegral_radial_3d + stereoR
  have hvf3_int : Integrable (fun x : X3 => (vfFun x) ^ 3) := by
    refine ⟨(continuous_vfFun.pow 3).aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ x : X3, ‖(vfFun x) ^ 3‖ₑ = ∫⁻ x : X3, ENNReal.ofReal ((1 + ‖x‖ ^ 2 / 100)⁻¹ ^ 3) := by
      refine lintegral_congr (fun x => ?_)
      rw [Real.enorm_eq_ofReal (pow_nonneg (vfFun_pos x).le 3)]; rfl
    rw [HasFiniteIntegral, heq, lintegral_radial_3d (h := fun s => ENNReal.ofReal ((1 + s ^ 2 / 100)⁻¹ ^ 3)) (by fun_prop)]
    rw [← stereoR_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun β hβ => (hasDerivAt_stereoR hβ).hasDerivWithinAt) stereoR_injOn]
    have hbd : ∫⁻ β in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal |5 / (Real.cos (β / 2)) ^ 2| *
          (ENNReal.ofReal ((stereoR β) ^ 2) * ENNReal.ofReal ((1 + (stereoR β) ^ 2 / 100)⁻¹ ^ 3)) ≤
        ENNReal.ofReal (125 * Real.pi) := by
      calc
        ∫⁻ β in Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal |5 / (Real.cos (β / 2)) ^ 2| *
              (ENNReal.ofReal ((stereoR β) ^ 2) * ENNReal.ofReal ((1 + (stereoR β) ^ 2 / 100)⁻¹ ^ 3))
          ≤ ∫⁻ _ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal 125 := by
            refine setLIntegral_mono_ae (by fun_prop) ?_
            filter_upwards with β hβ
            have hc := cos_half_pos hβ
            rw [abs_of_pos (by positivity), vf_stereoR hβ,
              ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [stereoR]
            rw [Real.tan_eq_sin_div_cos]
            have hsin2 : 5 / (Real.cos (β / 2)) ^ 2 *
                ((10 * (Real.sin (β / 2) / Real.cos (β / 2))) ^ 2 * ((Real.cos (β / 2)) ^ 2) ^ 3) =
                125 * (Real.sin β) ^ 2 := by
              have hs := Real.sin_two_mul (β / 2)
              rw [show 2 * (β / 2) = β by ring] at hs
              field_simp [hc.ne']
              rw [hs]; ring
            rw [hsin2]
            have hle1 : (Real.sin β) ^ 2 ≤ 1 := by
              nlinarith [Real.sin_sq_add_cos_sq β, sq_nonneg (Real.cos β)]
            nlinarith
        _ = ENNReal.ofReal (125 * Real.pi) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 125)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top)
  have hint : Integrable (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) := by
    refine (hvf3_int.const_mul M).mono' ((continuous_vfFun.pow 3).mul (hF.comp continuous_tpFun)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (vfFun_pos x) 3)]
    have := mul_le_mul_of_nonneg_left (hM (tpFun x)) (pow_pos (vfFun_pos x) 3).le
    linarith
  refine ⟨hint, ?_⟩
  rw [hfn_eq] at hint ⊢
  rw [(integral_radial_3d hg_cont.measurable hint).2]
  rw [← stereoR_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun β hβ => (hasDerivAt_stereoR hβ).hasDerivWithinAt) stereoR_injOn]
  have hcongr : EqOn
      (fun β => |5 / (Real.cos (β / 2)) ^ 2| • ((stereoR β) ^ 2 * g (stereoR β)))
      (fun β => 125 * (F (cosI β) * (Real.sin β) ^ 2)) (Ioo (0 : ℝ) Real.pi) := by
    intro β hβ
    have hc := cos_half_pos hβ
    simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 5 / (Real.cos (β / 2)) ^ 2)]
    dsimp only [g]
    have htp : (⟨max (-1) (min 1 (2 * (1 + (stereoR β) ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : ISet) = cosI β := by
      apply Subtype.ext
      dsimp only [cosI]
      rw [tp_stereoR_val hβ, min_eq_right (Real.cos_le_one β), max_eq_right (Real.neg_one_le_cos β)]
    rw [htp, vf_stereoR hβ]
    dsimp only [stereoR]
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at hs
    have hjac : 5 / (Real.cos (β / 2)) ^ 2 *
        ((10 * (Real.sin (β / 2) / Real.cos (β / 2))) ^ 2 * ((Real.cos (β / 2)) ^ 2) ^ 3) =
        125 * (Real.sin β) ^ 2 := by
      field_simp [hc.ne']
      rw [hs]; ring
    calc
      5 / (Real.cos (β / 2)) ^ 2 *
          ((10 * (Real.sin (β / 2) / Real.cos (β / 2))) ^ 2 *
            (((Real.cos (β / 2)) ^ 2) ^ 3 * F (cosI β)))
        = (5 / (Real.cos (β / 2)) ^ 2 *
            ((10 * (Real.sin (β / 2) / Real.cos (β / 2))) ^ 2 * ((Real.cos (β / 2)) ^ 2) ^ 3)) *
          F (cosI β) := by ring
      _ = 125 * (F (cosI β) * (Real.sin β) ^ 2) := by rw [hjac]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_mu_eq F hF]
  field_simp [Real.pi_pos.ne']
  ring

/-- Integrability and exact value of ∫ K(x - y) * vf(y)^2 dy = 5 * vf(x) for ALL x ∈ ℝ³. -/
lemma integral_K_vf2 (x : X3) :
    Integrable (fun y : X3 => KFun (x - y) * (vfFun y) ^ 2) ∧
    ∫ y : X3, KFun (x - y) * (vfFun y) ^ 2 = 5 * vfFun x := by
  by_cases hx : x = 0
  · subst hx
    have hlint := lintegral_K_radial_zero (g := fun s => ENNReal.ofReal ((1 + s ^ 2 / 100)⁻¹ ^ 2)) (by fun_prop)
    have hval : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((1 + s ^ 2 / 100)⁻¹ ^ 2) = ENNReal.ofReal (5 * Real.pi / 2) := by
      rw [← stereoR_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun β hβ => (hasDerivAt_stereoR hβ).hasDerivWithinAt) stereoR_injOn]
      have hcongr : ∀ β ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal |5 / (Real.cos (β / 2)) ^ 2| * ENNReal.ofReal ((1 + (stereoR β) ^ 2 / 100)⁻¹ ^ 2) =
          ENNReal.ofReal (5 * (Real.cos (β / 2)) ^ 2) := by
        intro β hβ
        have hc := cos_half_pos hβ
        rw [abs_of_pos (by positivity), vf_stereoR hβ, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hc.ne']
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        ← ofReal_integral_eq_lintegral_ofReal
          ((Continuous.integrableOn_Icc (by fun_prop : Continuous (fun β : ℝ => 5 * (Real.cos (β / 2)) ^ 2))).mono_set Ioo_subset_Icc_self)
          (Filter.Eventually.of_forall (fun β => mul_nonneg (by norm_num) (sq_nonneg _)))]
      congr 1
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hrew : (fun β : ℝ => 5 * (Real.cos (β / 2)) ^ 2) = fun β => (5 / 2 : ℝ) + (5 / 2 : ℝ) * Real.cos β := by
        ext β; rw [cos_sq_half]; ring
      rw [hrew, intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        integral_cos, Real.sin_pi, Real.sin_zero]
      ring
    have hlt : ∫⁻ y : X3, ‖KFun (0 - y) * (vfFun y) ^ 2‖ₑ < ∞ := by
      have heq : ∫⁻ y : X3, ‖KFun (0 - y) * (vfFun y) ^ 2‖ₑ =
          ∫⁻ y : X3, ENNReal.ofReal (KFun (0 - y)) * ENNReal.ofReal ((1 + ‖y‖ ^ 2 / 100)⁻¹ ^ 2) := by
        refine lintegral_congr (fun y => ?_)
        rw [Real.enorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_mul (KFun_nonneg _)]; rfl
      rw [heq, hlint, hval]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hint : Integrable (fun y : X3 => KFun (0 - y) * (vfFun y) ^ 2) :=
      ⟨((measurable_KFun.comp (measurable_const.sub measurable_id)).mul (continuous_vfFun.pow 2).measurable).aestronglyMeasurable, hlt⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (sq_nonneg _)))
      hint.aestronglyMeasurable]
    have heq2 : ∫⁻ y : X3, ENNReal.ofReal (KFun (0 - y) * (vfFun y) ^ 2) =
        ∫⁻ y : X3, ENNReal.ofReal (KFun (0 - y)) * ENNReal.ofReal ((1 + ‖y‖ ^ 2 / 100)⁻¹ ^ 2) :=
      lintegral_congr (fun y => ENNReal.ofReal_mul (KFun_nonneg _))
    rw [heq2, hlint, hval, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    simp [vfFun]
  · -- x ≠ 0: compute lintegral directly via lintegral_K_radial_3d + stereoR + fourier_log_sin_kernel 0!
    set r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    set α : ℝ := 2 * Real.arctan (r / 10)
    have hα : α ∈ Ioo (0 : ℝ) Real.pi := by
      have h1 : 0 < Real.arctan (r / 10) := Real.arctan_pos.mpr (by linarith)
      have h2 : Real.arctan (r / 10) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      exact ⟨by linarith, by linarith⟩
    have hr_eq : stereoR α = r := by
      dsimp only [stereoR, α]
      rw [show 2 * Real.arctan (r / 10) / 2 = Real.arctan (r / 10) by ring, Real.tan_arctan]; ring
    have hlint := lintegral_K_radial_3d hx (g := fun s => ENNReal.ofReal ((1 + s ^ 2 / 100)⁻¹ ^ 2)) (by fun_prop)
    have hker_int : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (Real.pi * r) * Real.log (|(r + s) / (r - s)|)) *
          ENNReal.ofReal ((1 + s ^ 2 / 100)⁻¹ ^ 2) = ENNReal.ofReal (5 * vfFun x) := by
      rw [← stereoR_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun β hβ => (hasDerivAt_stereoR hβ).hasDerivWithinAt) stereoR_injOn]
      have hcongr : ∀ β ∈ Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal |5 / (Real.cos (β / 2)) ^ 2| *
            (ENNReal.ofReal (stereoR β / (Real.pi * r) * Real.log |(r + stereoR β) / (r - stereoR β)|) *
              ENNReal.ofReal ((1 + (stereoR β) ^ 2 / 100)⁻¹ ^ 2)) =
          ENNReal.ofReal ((5 * vfFun x / (Real.pi * Real.sin α)) *
            (Real.log |Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)| * Real.sin β)) := by
        intro β hβ
        have hc := cos_half_pos hβ
        have hca := cos_half_pos hα
        rw [abs_of_pos (by positivity), vf_stereoR hβ, ← hr_eq, stereoR_ratio hα hβ]
        have hlog_nn : 0 ≤ Real.log |Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)| := by
          by_cases hba : β = α
          · subst hba; simp
          · apply Real.log_nonneg
            rw [← stereoR_ratio hα hβ, abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr (fun h => hba (stereoR_injOn hβ hα h.symm)))),
              abs_of_pos (add_pos (stereoR_pos hα) (stereoR_pos hβ))]
            rcases le_total (stereoR α) (stereoR β) with h | h
            · rw [abs_of_nonpos (by linarith)]; linarith [stereoR_pos hα]
            · rw [abs_of_nonneg (by linarith)]; linarith [stereoR_pos hβ]
        rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (stereoR_pos hβ).le (mul_pos Real.pi_pos (stereoR_pos hα)).le) hlog_nn),
          ← ENNReal.ofReal_mul (div_pos (by norm_num) (sq_pos_of_pos hc)).le]
        congr 1
        have hvfx : vfFun x = (Real.cos (α / 2)) ^ 2 := by
          dsimp only [vfFun]; change (1 + r ^ 2 / 100)⁻¹ = _; rw [← hr_eq]; exact vf_stereoR hα
        have hsin_a : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
          have := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at this
        have hsin_b : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
          have := Real.sin_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at this
        have hsin_a_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
        have hsa : stereoR α = 10 * (Real.sin (α / 2) / Real.cos (α / 2)) := by
          dsimp only [stereoR]; rw [Real.tan_eq_sin_div_cos]
        have hsb : stereoR β = 10 * (Real.sin (β / 2) / Real.cos (β / 2)) := by
          dsimp only [stereoR]; rw [Real.tan_eq_sin_div_cos]
        rw [hvfx, hsa, hsb]
        have hsa_ne : Real.sin (α / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
        field_simp [hc.ne', hca.ne', hsa_ne, Real.pi_pos.ne', hsin_a_pos.ne']
        rw [hsin_a, hsin_b]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      have hfk := fourier_log_sin_kernel 0 hα.1 hα.2
      simp only [Nat.cast_zero, zero_add, one_mul, div_one] at hfk
      have hdom : IntegrableOn
          (fun β => (5 * vfFun x / (Real.pi * Real.sin α)) *
            (Real.log |Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)| * Real.sin β))
          (Ioo (0 : ℝ) Real.pi) := by
        refine Integrable.const_mul ?_ _
        have h1 := integrableOn_abs_log_abs_sin_half (-α)
        have h2 := integrableOn_abs_log_abs_sin_half α
        have hmeas_int : Measurable (fun β : ℝ =>
            Real.log |Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)| * Real.sin β) :=
          (Real.measurable_log.comp (by fun_prop)).mul Real.continuous_sin.measurable
        refine (h1.add h2).mono' hmeas_int.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hae : ∀ᵐ β ∂volume, β ≠ α := by rw [ae_iff]; simp
        filter_upwards [hae] with β hne hβ
        have hsin1_ne : Real.sin ((α + β) / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1, hα.1]) (by linarith [hβ.2, hα.2])).ne'
        have hsin2_ne : Real.sin ((α - β) / 2) ≠ 0 := by
          have hlt : |(α - β) / 2| < Real.pi := by rw [abs_lt]; constructor <;> linarith [hβ.1, hβ.2, hα.1, hα.2]
          intro h0
          have hpos : 0 < |(α - β) / 2| := abs_pos.mpr (by intro h; exact hne (by linarith))
          exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' (by rw [sin_abs_eq_abs_sin hlt.le, h0, abs_zero])
        rw [Real.norm_eq_abs, abs_mul, abs_div, Real.log_div (abs_ne_zero.mpr hsin1_ne) (abs_ne_zero.mpr hsin2_ne)]
        have heq1 : (α + β) / 2 = (β - (-α)) / 2 := by ring
        have heq2 : |Real.sin ((α - β) / 2)| = |Real.sin ((β - α) / 2)| := by
          have : (α - β) / 2 = -((β - α) / 2) := by ring
          rw [this, Real.sin_neg, abs_neg]
        rw [heq1, heq2]
        have htri := abs_sub (Real.log |Real.sin ((β - (-α)) / 2)|) (Real.log |Real.sin ((β - α) / 2)|)
        calc
          |Real.log (|Real.sin ((β - (-α)) / 2)|) - Real.log (|Real.sin ((β - α) / 2)|)| * |Real.sin β|
            ≤ (|Real.log (|Real.sin ((β - (-α)) / 2)|)| + |Real.log (|Real.sin ((β - α) / 2)|)|) * 1 :=
              mul_le_mul htri (Real.abs_sin_le_one β) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      rw [← ofReal_integral_eq_lintegral_ofReal hdom]
      · rw [integral_const_mul, hfk]
        congr 1
        have hsin_a_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
        field_simp [Real.pi_pos.ne', hsin_a_pos.ne']
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with β hβ
        have hsin_a_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
        have hsin_b_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2
        have hlog_nn : 0 ≤ Real.log |Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)| := by
          by_cases hba : β = α
          · subst hba; simp
          · apply Real.log_nonneg
            rw [← stereoR_ratio hα hβ, abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr (fun h => hba (stereoR_injOn hβ hα h.symm)))),
              abs_of_pos (add_pos (stereoR_pos hα) (stereoR_pos hβ))]
            rcases le_total (stereoR α) (stereoR β) with h | h
            · rw [abs_of_nonpos (by linarith)]; linarith [stereoR_pos hα]
            · rw [abs_of_nonneg (by linarith)]; linarith [stereoR_pos hβ]
        exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (vfFun_pos x).le) (mul_pos Real.pi_pos hsin_a_pos).le)
          (mul_nonneg hlog_nn hsin_b_pos.le)
    have hlt : ∫⁻ y : X3, ‖KFun (x - y) * (vfFun y) ^ 2‖ₑ < ∞ := by
      have heq : ∫⁻ y : X3, ‖KFun (x - y) * (vfFun y) ^ 2‖ₑ =
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal ((1 + ‖y‖ ^ 2 / 100)⁻¹ ^ 2) := by
        refine lintegral_congr (fun y => ?_)
        rw [Real.eNorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (sq_nonneg _)),
          ENNReal.ofReal_mul (KFun_nonneg _)]; rfl
      rw [heq, hlint, hker_int]
      exact ENNReal.ofReal_lt_top
    have hint : Integrable (fun y : X3 => KFun (x - y) * (vfFun y) ^ 2) :=
      ⟨((measurable_KFun.comp (measurable_const.sub measurable_id)).mul (continuous_vfFun.pow 2).measurable).aestronglyMeasurable, hlt⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (sq_nonneg _)))
      hint.aestronglyMeasurable]
    have heq2 : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * (vfFun y) ^ 2) =
        ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal ((1 + ‖y‖ ^ 2 / 100)⁻¹ ^ 2) :=
      lintegral_congr (fun y => ENNReal.ofReal_mul (KFun_nonneg _))
    rw [heq2, hlint, hker_int, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (vfFun_pos x).le)]

/-- Stereographic Intertwining Theorem:
    For every l : ℕ and x ≠ 0,
    ∫ y : ℝ³, K(x - y) * vf(y)^2 * U_l(tp(y)) dy = (5 / (l + 1)) * vf(x) * U_l(tp(x)). -/
theorem integral_K_vf2_U (l : ℕ) {x : X3} (hx : x ≠ 0) :
    Integrable (fun y : X3 => KFun (x - y) * (vfFun y) ^ 2 * UFun l (tpFun y)) ∧
    ∫ y : X3, KFun (x - y) * (vfFun y) ^ 2 * UFun l (tpFun y) =
      (5 / ((l : ℝ) + 1)) * vfFun x * UFun l (tpFun x) := by
  have hint0 := (integral_K_vf2 x).1
  have hint : Integrable (fun y : X3 => KFun (x - y) * (vfFun y) ^ 2 * UFun l (tpFun y)) := by
    refine (hint0.const_mul ((l : ℝ) + 1)).mono'
      (((measurable_KFun.comp (measurable_const.sub measurable_id)).mul
        (continuous_vfFun.pow 2).measurable).mul ((continuous_U l).comp continuous_tpFun).measurable).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (KFun_nonneg _) (sq_nonneg _))]
    have := mul_le_mul_of_nonneg_left (abs_U_le l (tpFun y)) (mul_nonneg (KFun_nonneg (x - y)) (sq_nonneg (vfFun y)))
    linarith
  refine ⟨hint, ?_⟩
  let g : ℝ → ℝ := fun s => (1 + s ^ 2 / 100)⁻¹ ^ 2 * UFun l ⟨max (-1) (min 1 (2 * (1 + s ^ 2 / 100)⁻¹ - 1)),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hg_cont : Continuous g := by
    have hv : Continuous (fun s : ℝ => (1 + s ^ 2 / 100)⁻¹) :=
      Continuous.inv₀ (continuous_const.add ((continuous_pow 2).div_const 100))
        (fun s => (by positivity : (0 : ℝ) < 1 + s ^ 2 / 100).ne')
    have htp : Continuous (fun s : ℝ => (⟨max (-1) (min 1 (2 * (1 + s ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : ISet)) :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min ((continuous_const.mul hv).sub continuous_const))) _
    exact (hv.pow 2).mul ((continuous_U l).comp htp)
  have hfn_eq : (fun y : X3 => KFun (x - y) * (vfFun y) ^ 2 * UFun l (tpFun y)) =
      fun y => KFun (x - y) * g ‖y‖ := by
    ext y; dsimp only [g]; rw [mul_assoc]; rfl
  rw [hfn_eq] at hint ⊢
  rw [(integral_K_radial_3d hx hg_cont.measurable hint).2]
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  set α : ℝ := 2 * Real.arctan (r / 10)
  have hα : α ∈ Ioo (0 : ℝ) Real.pi := by
    have h1 : 0 < Real.arctan (r / 10) := Real.arctan_pos.mpr (by linarith)
    have h2 : Real.arctan (r / 10) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    exact ⟨by linarith, by linarith⟩
  have hr_eq : stereoR α = r := by
    dsimp only [stereoR, α]
    rw [show 2 * Real.arctan (r / 10) / 2 = Real.arctan (r / 10) by ring, Real.tan_arctan]; ring
  rw [← stereoR_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun β hβ => (hasDerivAt_stereoR hβ).hasDerivWithinAt) stereoR_injOn]
  have hcongr : EqOn
      (fun β => |5 / (Real.cos (β / 2)) ^ 2| •
        (stereoR β * Real.log |(r + stereoR β) / (r - stereoR β)| * g (stereoR β)))
      (fun β => (5 * Real.pi * r * vfFun x / (Real.pi * Real.sin α)) *
        (Real.log |Real.sin ((α + β) / 2) / Real.sin ((α - β) / 2)| * Real.sin (((l : ℝ) + 1) * β)))
      (Ioo (0 : ℝ) Real.pi) := by
    intro β hβ
    have hc := cos_half_pos hβ
    have hca := cos_half_pos hα
    have hsin_a_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
    simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < 5 / (Real.cos (β / 2)) ^ 2)]
    dsimp only [g]
    have htp : (⟨max (-1) (min 1 (2 * (1 + (stereoR β) ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : ISet) = cosI β := by
      apply Subtype.ext
      dsimp only [cosI]
      rw [tp_stereoR_val hβ, min_eq_right (Real.cos_le_one β), max_eq_right (Real.neg_one_le_cos β)]
    rw [htp, vf_stereoR hβ, ← hr_eq, stereoR_ratio hα hβ]
    have hvfx : vfFun x = (Real.cos (α / 2)) ^ 2 := by
      dsimp only [vfFun]; change (1 + r ^ 2 / 100)⁻¹ = _; rw [← hr_eq]; exact vf_stereoR hα
    have hsin_a : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      have := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at this
    have hsin_b : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
      have := Real.sin_two_mul (β / 2); rwa [show 2 * (β / 2) = β by ring] at this
    have hUb : UFun l (cosI β) * Real.sin β = Real.sin (((l : ℝ) + 1) * β) := U_cos_mul_sin l β
    have hsa : stereoR α = 10 * (Real.sin (α / 2) / Real.cos (α / 2)) := by
      dsimp only [stereoR]; rw [Real.tan_eq_sin_div_cos]
    have hsb : stereoR β = 10 * (Real.sin (β / 2) / Real.cos (β / 2)) := by
      dsimp only [stereoR]; rw [Real.tan_eq_sin_div_cos]
    rw [hvfx, ← hUb, hsa, hsb]
    field_simp [hc.ne', hca.ne', Real.pi_pos.ne', hsin_a_pos.ne']
    rw [hsin_a, hsin_b]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    fourier_log_sin_kernel l hα.1 hα.2]
  have htpx : tpFun x = cosI α := by
    apply Subtype.ext
    dsimp only [cosI]
    rw [tpFun_val]
    have : vfFun x = (1 + (stereoR α) ^ 2 / 100)⁻¹ := by dsimp only [vfFun]; rw [hr_eq]
    rw [this, tp_stereoR_val hα]
  have hUa : UFun l (cosI α) * Real.sin α = Real.sin (((l : ℝ) + 1) * α) := U_cos_mul_sin l α
  rw [htpx, ← hUa]
  have hsin_a_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  field_simp [Real.pi_pos.ne', hr.ne', hsin_a_pos.ne', (show (l : ℝ) + 1 ≠ 0 by positivity)]



/-! ### Section 5: Measurable Lintegral and Bochner Pullback for Stereographic Projection -/

lemma lintegral_vf3_comp_tp {F : ISet → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : X3, ENNReal.ofReal ((vfFun x) ^ 3) * F (tpFun x) =
      ENNReal.ofReal (250 * Real.pi ^ 2) * ∫⁻ t, F t ∂mu := by
  let g : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal ((1 + s ^ 2 / 100)⁻¹ ^ 3) *
      F ⟨max (-1) (min 1 (2 * (1 + s ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hg_meas : Measurable g := by
    have hv : Continuous (fun s : ℝ => (1 + s ^ 2 / 100)⁻¹) :=
      Continuous.inv₀ (continuous_const.add ((continuous_pow 2).div_const 100))
        (fun s => (by positivity : (0 : ℝ) < 1 + s ^ 2 / 100).ne')
    have htp : Continuous (fun s : ℝ => (⟨max (-1) (min 1 (2 * (1 + s ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : ISet)) :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min ((continuous_const.mul hv).sub continuous_const))) _
    exact ((hv.pow 3).measurable.ennreal_ofReal).mul (hF.comp htp.measurable)
  have hfn_eq : (fun x : X3 => ENNReal.ofReal ((vfFun x) ^ 3) * F (tpFun x)) = fun x => g ‖x‖ := by
    ext x; rfl
  rw [hfn_eq, lintegral_radial_3d hg_meas]
  rw [← stereoR_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun β hβ => (hasDerivAt_stereoR hβ).hasDerivWithinAt) stereoR_injOn]
  have hcongr : ∫⁻ β in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |5 / (Real.cos (β / 2)) ^ 2| * (ENNReal.ofReal ((stereoR β) ^ 2) * g (stereoR β)) =
      ∫⁻ β in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (125 * (Real.sin β) ^ 2) * F (cosI β) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun β hβ => ?_)
    have hc := cos_half_pos hβ
    dsimp only [g]
    have htp : (⟨max (-1) (min 1 (2 * (1 + (stereoR β) ^ 2 / 100)⁻¹ - 1)),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : ISet) = cosI β := by
      apply Subtype.ext
      dsimp only [cosI]
      rw [tp_stereoR_val hβ, min_eq_right (Real.cos_le_one β), max_eq_right (Real.neg_one_le_cos β)]
    rw [htp, vf_stereoR hβ, abs_of_pos (by positivity : (0 : ℝ) < 5 / (Real.cos (β / 2)) ^ 2)]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    apply congrArg ENNReal.ofReal
    dsimp only [stereoR]
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at hs
    field_simp [hc.ne']
    rw [hs]; ring
  rw [hcongr, lintegral_mu_eq hF]
  have hmeas_rhs : Measurable (fun β : ℝ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin β) ^ 2) * F (cosI β)) :=
    (by fun_prop : Measurable (fun β : ℝ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin β) ^ 2))).mul
      (hF.comp continuous_cosI.measurable)
  have hmeas_lhs : Measurable (fun β : ℝ => ENNReal.ofReal (125 * (Real.sin β) ^ 2) * F (cosI β)) :=
    (by fun_prop : Measurable (fun β : ℝ => ENNReal.ofReal (125 * (Real.sin β) ^ 2))).mul
      (hF.comp continuous_cosI.measurable)
  rw [← lintegral_const_mul _ hmeas_rhs, ← lintegral_const_mul _ hmeas_lhs]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun β _ => ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  apply congrArg ENNReal.ofReal
  field_simp [Real.pi_pos.ne']
  ring

lemma integrable_mu_iff_vf3_comp_tp {F : ISet → ℝ} (hF : Measurable F) :
    Integrable F mu ↔ Integrable (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) := by
  have hm1 : AEStronglyMeasurable F mu := hF.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) volume :=
    ((continuous_vfFun.pow 3).measurable.mul (hF.comp continuous_tpFun.measurable)).aestronglyMeasurable
  have hlint : ∫⁻ x : X3, ‖(vfFun x) ^ 3 * F (tpFun x)‖ₑ =
      ENNReal.ofReal (250 * Real.pi ^ 2) * ∫⁻ t, ‖F t‖ₑ ∂mu := by
    have hrew : (fun x : X3 => ‖(vfFun x) ^ 3 * F (tpFun x)‖ₑ) =
        fun x => ENNReal.ofReal ((vfFun x) ^ 3) * ‖F (tpFun x)‖ₑ := by
      ext x
      rw [enorm_mul, Real.enorm_eq_ofReal (pow_nonneg (vfFun_pos x).le 3)]
    rw [hrew]
    exact lintegral_vf3_comp_tp hF.enorm
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (250 * Real.pi ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hc_top : ENNReal.ofReal (250 * Real.pi ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  constructor
  · intro h
    refine ⟨hm2, ?_⟩
    rw [HasFiniteIntegral, hlint]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc_top) h.2
  · intro h
    refine ⟨hm1, ?_⟩
    have hlt : ENNReal.ofReal (250 * Real.pi ^ 2) * ∫⁻ t, ‖F t‖ₑ ∂mu < ∞ := by
      rw [← hlint]; exact h.2
    by_contra hge
    have htop : ∫⁻ t, ‖F t‖ₑ ∂mu = ∞ := top_unique (le_of_not_gt hge)
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hlt
    exact (lt_irrefl ∞) hlt

lemma integral_vf3_comp_tp_of_measurable_nonneg {F : ISet → ℝ} (hF : Measurable F)
    (hF_nn : ∀ t : ISet, 0 ≤ F t) (hF_int : Integrable F mu) :
    ∫ x : X3, (vfFun x) ^ 3 * F (tpFun x) = 250 * Real.pi ^ 2 * ∫ t, F t ∂mu := by
  have hX_int : Integrable (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) :=
    (integrable_mu_iff_vf3_comp_tp hF).mp hF_int
  have h1 := ofReal_integral_eq_lintegral_ofReal hX_int
    (Filter.Eventually.of_forall (fun x => mul_nonneg (pow_nonneg (vfFun_pos x).le 3) (hF_nn (tpFun x))))
  have h2 := ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall hF_nn)
  have hrew : ∫⁻ x : X3, ENNReal.ofReal ((vfFun x) ^ 3 * F (tpFun x)) =
      ENNReal.ofReal (250 * Real.pi ^ 2) * ∫⁻ t, ENNReal.ofReal (F t) ∂mu := by
    have hpt : (fun x : X3 => ENNReal.ofReal ((vfFun x) ^ 3 * F (tpFun x))) =
        fun x => ENNReal.ofReal ((vfFun x) ^ 3) * ENNReal.ofReal (F (tpFun x)) := by
      ext x; exact ENNReal.ofReal_mul (pow_nonneg (vfFun_pos x).le 3)
    rw [hpt]
    exact lintegral_vf3_comp_tp (F := fun t => ENNReal.ofReal (F t)) hF.ennreal_ofReal
  have hEq : ENNReal.ofReal (∫ x : X3, (vfFun x) ^ 3 * F (tpFun x)) =
      ENNReal.ofReal (250 * Real.pi ^ 2 * ∫ t, F t ∂mu) := by
    rw [h1, hrew, ← h2, ← ENNReal.ofReal_mul (by positivity)]
  have hL_nn : 0 ≤ ∫ x : X3, (vfFun x) ^ 3 * F (tpFun x) :=
    integral_nonneg (fun x => mul_nonneg (pow_nonneg (vfFun_pos x).le 3) (hF_nn (tpFun x)))
  have hR_nn : 0 ≤ 250 * Real.pi ^ 2 * ∫ t, F t ∂mu :=
    mul_nonneg (by positivity) (integral_nonneg hF_nn)
  exact (ENNReal.ofReal_eq_ofReal_iff hL_nn hR_nn).mp hEq

lemma integral_vf3_comp_tp_of_measurable {F : ISet → ℝ} (hF : Measurable F)
    (hF_int : Integrable F mu) :
    ∫ x : X3, (vfFun x) ^ 3 * F (tpFun x) = 250 * Real.pi ^ 2 * ∫ t, F t ∂mu := by
  let Fp : ISet → ℝ := fun t => max (F t) 0
  let Fm : ISet → ℝ := fun t => max (-F t) 0
  have hFp_m : Measurable Fp := hF.max measurable_const
  have hFm_m : Measurable Fm := hF.neg.max measurable_const
  have hFp_int : Integrable Fp mu := by
    refine hF_int.norm.mono' hFp_m.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hFm_int : Integrable Fm mu := by
    refine hF_int.norm.mono' hFm_m.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit : ∀ t : ISet, F t = Fp t - Fm t := fun t => by
    dsimp only [Fp, Fm]
    rcases le_total 0 (F t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hX_p : Integrable (fun x : X3 => (vfFun x) ^ 3 * Fp (tpFun x)) :=
    (integrable_mu_iff_vf3_comp_tp hFp_m).mp hFp_int
  have hX_m : Integrable (fun x : X3 => (vfFun x) ^ 3 * Fm (tpFun x)) :=
    (integrable_mu_iff_vf3_comp_tp hFm_m).mp hFm_int
  have hL : (fun x : X3 => (vfFun x) ^ 3 * F (tpFun x)) =
      fun x => (vfFun x) ^ 3 * Fp (tpFun x) - (vfFun x) ^ 3 * Fm (tpFun x) := by
    ext x; rw [hsplit (tpFun x)]; ring
  have hR : F = fun t => Fp t - Fm t := funext hsplit
  rw [hL, integral_sub hX_p hX_m,
    integral_vf3_comp_tp_of_measurable_nonneg hFp_m (fun _ => le_max_right _ _) hFp_int,
    integral_vf3_comp_tp_of_measurable_nonneg hFm_m (fun _ => le_max_right _ _) hFm_int]
  conv_rhs => rw [hR, integral_sub hFp_int hFm_int]
  ring

end Route252Helpers
