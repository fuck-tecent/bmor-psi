import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace Tf078Helpers

abbrev X3 := EuclideanSpace ℝ (Fin 3)

noncomputable def KFun (z : X3) : ℝ :=
  if z = 0 then 0 else
    Real.Gamma (((3 : ℕ) - (1 : ℝ)) / 2) /
      (Real.pi ^ (((3 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) / 2)) *
      ‖z‖ ^ ((1 : ℝ) - (3 : ℕ))

noncomputable def potFun (u : X3 → ℝ) (x : X3) : ℝ :=
  ∫ y : X3, KFun (x - y) * |u y| ^ (6 : ℝ)

noncomputable def AFun (u : X3 → ℝ) : ℝ :=
  ∫ x : X3, |u x| ^ (2 : ℕ)

noncomputable def BFun (u : X3 → ℝ) : ℝ :=
  ∫ x : X3, |u x| ^ (10 : ℝ)

noncomputable def DFun (u : X3 → ℝ) : ℝ :=
  ∫ x : X3, potFun u x * |u x| ^ (6 : ℝ)

noncomputable def CFun (u : X3 → ℝ) : ℝ :=
  (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (10 : ℝ)) / (10 : ℝ)

noncomputable def EFun (u : X3 → ℝ) : ℝ :=
  CFun u - DFun u / (2 * (6 : ℝ))

noncomputable def PFun (u : X3 → ℝ) : ℝ :=
  ((3 : ℕ) : ℝ) * CFun u - (((3 : ℕ) : ℝ) + (1 : ℝ)) * DFun u / (2 * (6 : ℝ))

def admissibleFun (u : X3 → ℝ) : Prop :=
  MeasureTheory.MemLp u 2 MeasureTheory.volume ∧
    MeasureTheory.MemLp u (ENNReal.ofReal (10 : ℝ)) MeasureTheory.volume ∧
    ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧
    PFun u = 0

def groundFun (u : X3 → ℝ) : Prop :=
  admissibleFun u ∧
    (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂MeasureTheory.volume, u x + (u x) ^ ((10 : ℝ) - 1) = potFun u x * (u x) ^ ((6 : ℝ) - 1)) ∧
    (∀ w, admissibleFun w → EFun u ≤ EFun w)

def centeredFun (u : X3 → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x = f ‖x‖)

/-! ### Section 1: Kernel Simplification and Basic Properties -/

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

lemma KFun_smul {c : ℝ} (hc : 0 < c) (z : X3) :
    KFun (c • z) = c⁻¹ ^ 2 * KFun z := by
  by_cases hz : z = 0
  · subst hz; simp [KFun]
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [KFun_eq hcz, KFun_eq hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    field_simp [hc.ne', Real.pi_pos.ne', (norm_pos_iff.mpr hz).ne']

lemma measurable_KFun : Measurable KFun := by
  refine Measurable.ite (measurableSet_singleton (0 : X3)) measurable_const ?_
  fun_prop

/-! ### Section 2: 3D Spherical Coordinates and Radial Integration -/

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

lemma integrable_radial_3d_iff {g : ℝ → ℝ} (hg_meas : Measurable g) :
    Integrable (fun y : X3 => g ‖y‖) ↔ IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Ioi 0) := by
  have hlint := lintegral_radial_3d (h := fun s => ‖g s‖ₑ) hg_meas.eNorm
  have hpi_ne : ENNReal.ofReal (4 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  have hpi_top : ENNReal.ofReal (4 * Real.pi) ≠ ∞ := ENNReal.ofReal_ne_top
  have hEq : ∫⁻ s in Ioi (0 : ℝ), ‖s ^ 2 * g s‖ₑ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ‖g s‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal (sq_nonneg s)]
  constructor
  · intro hg_int
    refine ⟨(Measurable.mul (by fun_prop) hg_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hEq]
    have hlt : ∫⁻ y : X3, ‖g ‖y‖‖ₑ < ∞ := hg_int.2
    rw [hlint] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpi_ne] at hlt
    exact lt_irrefl _ hlt
  · intro hs_int
    refine ⟨(hg_meas.comp continuous_norm.measurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hlint]
    have hlt : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ‖g s‖ₑ < ∞ := by
      rw [← hEq]; exact hs_int.2
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hpi_top) hlt

lemma integral_radial_3d_of_nonneg {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ r, 0 ≤ g r) (hg_int : Integrable (fun y : X3 => g ‖y‖)) :
    IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Ioi 0) ∧
    ∫ y : X3, g ‖y‖ = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * g s := by
  have hlint := lintegral_radial_3d (h := fun s => ENNReal.ofReal (g s)) (by fun_prop)
  have hs_int : IntegrableOn (fun s : ℝ => s ^ 2 * g s) (Ioi 0) :=
    (integrable_radial_3d_iff hg_meas).mp hg_int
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

lemma volume_preimage_norm_zero_iff {S : Set ℝ} (hS : MeasurableSet S) :
    volume ((fun x : X3 => ‖x‖) ⁻¹' S) = 0 ↔ volume (S ∩ Ioi (0 : ℝ)) = 0 := by
  have h1 := lintegral_radial_3d (h := S.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hS)
  have hL : ∫⁻ y : X3, S.indicator (fun _ => (1 : ℝ≥0∞)) ‖y‖ = volume ((fun x : X3 => ‖x‖) ⁻¹' S) := by
    have hcongr : ∫⁻ y : X3, S.indicator (fun _ => (1 : ℝ≥0∞)) ‖y‖ =
        ∫⁻ y : X3, ((fun x : X3 => ‖x‖) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      refine lintegral_congr (fun y => ?_)
      by_cases hy : ‖y‖ ∈ S
      · simp [Set.indicator, hy]
      · simp [Set.indicator, hy]
    rw [hcongr, lintegral_indicator (hS.preimage continuous_norm.measurable)]
    simp
  rw [hL] at h1
  have hpi_ne : ENNReal.ofReal (4 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  rw [h1, mul_eq_zero, or_iff_right hpi_ne]
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 2) * S.indicator (fun _ => (1 : ℝ≥0∞)) s) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul (measurable_const.indicator hS)
  rw [lintegral_eq_zero_iff hm]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hiff : (∀ᵐ s ∂volume, s ∈ Ioi (0 : ℝ) → ENNReal.ofReal (s ^ 2) * S.indicator (fun _ => (1 : ℝ≥0∞)) s = (0 : ℝ → ℝ≥0∞) s) ↔
      (∀ᵐ s ∂volume, s ∉ S ∩ Ioi (0 : ℝ)) := by
    refine Filter.eventually_congr (Filter.Eventually.of_forall (fun s => ?_))
    simp only [Pi.zero_apply]
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · have hs_pos : 0 < s := hs
      have hne : ENNReal.ofReal (s ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; nlinarith
      by_cases hmem : s ∈ S
      · simp [hs, hmem, hne]
      · simp [hs, hmem]
    · simp [hs]
  rw [hiff]
  simp only [ae_iff, not_not]
  rfl

lemma ae_radial_of_ae_X3 {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ᵐ x : X3 ∂volume, ‖x‖ ∈ S) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∈ S := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have h0 : volume ((fun x : X3 => ‖x‖) ⁻¹' Sᶜ) = 0 := by
    rw [ae_iff] at h
    exact h
  have h1 := (volume_preimage_norm_zero_iff hS.compl).mp h0
  rw [ae_iff]
  have hset : {a : ℝ | ¬(a ∈ Ioi (0 : ℝ) → a ∈ S)} = Sᶜ ∩ Ioi (0 : ℝ) := by
    ext r; simp [and_comm]
  rw [hset]
  exact h1

lemma ae_X3_of_ae_radial {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∈ S) :
    ∀ᵐ x : X3 ∂volume, ‖x‖ ∈ S := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at h
  have h1 : volume (Sᶜ ∩ Ioi (0 : ℝ)) = 0 := by
    have hset : {a : ℝ | ¬(a ∈ Ioi (0 : ℝ) → a ∈ S)} = Sᶜ ∩ Ioi (0 : ℝ) := by
      ext r; simp [and_comm]
    rw [← hset]; exact h
  have h0 := (volume_preimage_norm_zero_iff hS.compl).mpr h1
  rw [ae_iff]
  exact h0

/-! ### Section 3: Spherical Average of Riesz Kernel KFun -/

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

lemma lintegral_K_radial_3d {x : X3} (hx : x ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * g ‖y‖ =
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (Real.pi * ‖x‖) * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * g s := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  obtain ⟨R, hRx⟩ := exists_rot_to_e2 x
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

lemma log_abs_ratio_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : s ≠ r) :
    0 ≤ Real.log (|(r + s) / (r - s)|) := by
  apply Real.log_nonneg
  rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (add_pos hr hs)]
  rcases le_total r s with h | h
  · rw [abs_of_nonpos (by linarith : r - s ≤ 0)]; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ r - s)]; linarith

lemma integral_K_radial_3d_of_nonneg {x : X3} (hx : x ≠ 0) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s)
    (hs_int : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) (Ioi 0)) :
    Integrable (fun y : X3 => KFun (x - y) * g ‖y‖) ∧
    ∫ y : X3, KFun (x - y) * g ‖y‖ =
      (1 / (Real.pi * ‖x‖)) * ∫ s in Ioi (0 : ℝ), s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlint := lintegral_K_radial_3d hx (g := fun s => ENNReal.ofReal (g s)) (by fun_prop)
  have hae : ∀ᵐ s ∂volume, s ≠ ‖x‖ := by rw [ae_iff]; simp
  have hmeas_s : Measurable (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s) := by fun_prop
  have hmeas_y : Measurable (fun y : X3 => KFun (x - y) * g ‖y‖) :=
    (measurable_KFun.comp (measurable_const.sub measurable_id)).mul (hg_meas.comp continuous_norm.measurable)
  have heq : ENNReal.ofReal (1 / (Real.pi * ‖x‖)) *
      ∫⁻ s in Ioi (0 : ℝ), ‖s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * g s‖ₑ =
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / (Real.pi * ‖x‖) * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) * ENNReal.ofReal (g s) := by
    rw [← lintegral_const_mul _ hmeas_s.eNorm]
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with s hne hs
    have hs_pos : 0 < s := hs
    have hlog_nn := log_abs_ratio_nonneg hr hs_pos hne
    rw [Real.enorm_eq_ofReal (mul_nonneg (mul_nonneg hs_pos.le hlog_nn) (hg_nn s)),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hs_pos.le (by positivity)) hlog_nn)]
    congr 1; ring
  have hy_int : Integrable (fun y : X3 => KFun (x - y) * g ‖y‖) := by
    refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∫⁻ y : X3, ‖KFun (x - y) * g ‖y‖‖ₑ =
        ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (g ‖y‖) := by
      refine lintegral_congr (fun y => ?_)
      rw [Real.enorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (hg_nn ‖y‖)),
        ENNReal.ofReal_mul (KFun_nonneg _)]
    rw [hrew, hlint, ← heq]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hs_int.2
  refine ⟨hy_int, ?_⟩
  have hL : ∫ y : X3, KFun (x - y) * g ‖y‖ =
      (∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (g ‖y‖)).toReal := by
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
      have hlog_nn := log_abs_ratio_nonneg hr hs hne
      rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (le_of_lt hs) (by positivity)) hlog_nn)]
      congr 1; ring
    · change ∀ᵐ s ∂volume.restrict (Ioi 0), 0 ≤ 1 / (Real.pi * ‖x‖) * (s * Real.log |(‖x‖ + s) / (‖x‖ - s)| * g s)
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with s hne hs
      have hlog_nn := log_abs_ratio_nonneg hr hs hne
      have hrew : 1 / (Real.pi * ‖x‖) * (s * Real.log |(‖x‖ + s) / (‖x‖ - s)| * g s) =
          (s / (Real.pi * ‖x‖) * Real.log |(‖x‖ + s) / (‖x‖ - s)|) * g s := by ring
      rw [hrew]; exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hs) (by positivity)) hlog_nn) (hg_nn s)
    · exact (measurable_const.mul hmeas_s).aestronglyMeasurable
  rw [hL, hlint, hR]

/-! ### Section 4: Antitone Measurability and Radial Support Helpers -/

lemma measurable_of_antitoneOn_Ici {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) :
    Measurable (fun r : ℝ => if 0 ≤ r then f r else f 0) := by
  have hant : Antitone (fun r : ℝ => if 0 ≤ r then f r else f 0) := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      simp only [ha, hb, if_true]
      exact hf ha hb hab
    · by_cases hb : 0 ≤ b
      · simp only [ha, hb, ite_true, ite_false]
        exact hf (le_refl (0 : ℝ)) hb hb
      · simp only [ha, hb, ite_false, le_refl]
  exact hant.measurable

lemma integrableOn_log_abs_ratio {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IntegrableOn (fun s : ℝ => s * Real.log (|(r + s) / (r - s)|)) (Ioo 0 R) := by
  have h1 : IntegrableOn (fun s : ℝ => Real.log (r + s)) (Ioo 0 R) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioo_subset_Icc_self
    exact ContinuousOn.log (by fun_prop) (fun s hs => by linarith [hs.1])
  have h2 : IntegrableOn (fun s : ℝ => Real.log |r - s|) (Ioo 0 R) := by
    have hlog_int : IntervalIntegrable (fun t : ℝ => Real.log t) volume (r - R) r :=
      intervalIntegral.intervalIntegrable_log'
    have hcomp : IntervalIntegrable (fun s : ℝ => Real.log |r - s|) volume 0 R := by
      have hsub : IntervalIntegrable (fun s : ℝ => Real.log (r - s)) volume 0 R := by
        simpa using (hlog_int.comp_sub_left r).symm
      exact hsub.congr (fun s _ => (Real.log_abs (r - s)).symm)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hcomp
  have hdiff : IntegrableOn (fun s : ℝ => Real.log (r + s) - Real.log |r - s|) (Ioo 0 R) :=
    h1.sub h2
  have hmul : IntegrableOn (fun s : ℝ => s * (Real.log (r + s) - Real.log |r - s|)) (Ioo 0 R) := by
    refine hdiff.bdd_mul (c := R) (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun s hs => by
      rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2.le)
  refine hmul.congr_fun_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  have hae : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
  filter_upwards [hae] with s hne hs
  rw [abs_div, abs_of_pos (add_pos hr hs.1),
    Real.log_div (add_pos hr hs.1).ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm))]

lemma potFun_radial_ball {R M : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s) (hg_bdd : ∀ s ∈ Ioo 0 R, g s ≤ M)
    (hg_zero : ∀ s, R ≤ s → g s = 0)
    {u : X3 → ℝ} (hu_eq : ∀ᵐ x : X3 ∂volume, u x = g ‖x‖)
    {x : X3} (hx : x ≠ 0) :
    potFun u x = (1 / (Real.pi * ‖x‖)) *
      ∫ s in Ioo 0 R, s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * (g s) ^ (6 : ℕ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hM : 0 ≤ M := by
    have hmid : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
    exact le_trans (hg_nn (R / 2)) (hg_bdd (R / 2) hmid)
  have hcongr : potFun u x = ∫ y : X3, KFun (x - y) * ((g ‖y‖) ^ (6 : ℕ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hu_eq] with y hy
    rw [hy, abs_of_nonneg (hg_nn ‖y‖)]
    norm_cast
  rw [hcongr]
  have hker_int : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) (Ioo 0 R) :=
    integrableOn_log_abs_ratio hr hR
  have hg6_meas : Measurable (fun s : ℝ => (g s) ^ (6 : ℕ)) := hg_meas.pow_const 6
  have hs_int_Ioo : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * (g s) ^ (6 : ℕ)) (Ioo 0 R) := by
    have hmul := hker_int.bdd_mul (c := M ^ 6) hg6_meas.aestronglyMeasurable (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg_nn s) 6)]
        exact pow_le_pow_left₀ (hg_nn s) (hg_bdd s hs) 6))
    exact Integrable.congr hmul (Filter.Eventually.of_forall (fun s => by ring))
  have hs_int_Ioi : IntegrableOn (fun s : ℝ => s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * (g s) ^ (6 : ℕ)) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := (Ioo_union_Ici_eq_Ioi hR).symm
    rw [IntegrableOn, hsplit]
    refine IntegrableOn.union hs_int_Ioo ?_
    refine (integrableOn_zero (μ := volume) (s := Ici R)).congr_fun (fun s hs => ?_) measurableSet_Ici
    rw [hg_zero s hs]; simp
  have hrad := integral_K_radial_3d_of_nonneg hx hg6_meas (fun s => pow_nonneg (hg_nn s) 6) hs_int_Ioi
  rw [hrad.2]
  congr 1
  have hsplit : Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R := (Ioo_union_Ici_eq_Ioi hR).symm
  have hdisj : Disjoint (Ioo 0 R) (Ici R) :=
    Set.disjoint_left.mpr (fun s hs1 hs2 => not_lt_of_ge hs2 hs1.2)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici hs_int_Ioo
    (hs_int_Ioi.mono_set (fun s hs => lt_of_lt_of_le hR hs))]
  have hzero : ∫ s in Ici R, s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * (g s) ^ (6 : ℕ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun s hs => ?_)
    rw [hg_zero s hs]; simp
  rw [hzero, add_zero]

/-! ### Section 5: Ground State Algebraic Identities and Dilation Scaling -/

lemma rpow_two_eq_sq (t : ℝ) : |t| ^ (2 : ℕ) = t ^ 2 := by
  exact sq_abs t

lemma memLp_two_integrable_sq {u : X3 → ℝ} (hu : MemLp u 2 volume) :
    Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) := by
  have h := hu.integrable_sq
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp [sq_abs]

lemma memLp_ten_integrable_rpow {u : X3 → ℝ} (hu : MemLp u (ENNReal.ofReal (10 : ℝ)) volume) :
    Integrable (fun x : X3 => |u x| ^ (10 : ℝ)) := by
  have hp0 : (ENNReal.ofReal (10 : ℝ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hp_top : (ENNReal.ofReal (10 : ℝ)) ≠ ∞ := ENNReal.ofReal_ne_top
  have h := hu.integrable_norm_rpow hp0 hp_top
  have htr : (ENNReal.ofReal (10 : ℝ)).toReal = (10 : ℝ) := ENNReal.toReal_ofReal (by norm_num)
  rw [htr] at h
  refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp [Real.norm_eq_abs]

lemma AFun_pos_of_memLp_ne_zero {u : X3 → ℝ} (hu2 : MemLp u 2 volume)
    (hnz : ¬ (u =ᵐ[volume] (fun _ => 0))) : 0 < AFun u := by
  have hint := memLp_two_integrable_sq hu2
  have hnn : 0 ≤ᵐ[volume] fun x : X3 => |u x| ^ (2 : ℕ) :=
    Filter.Eventually.of_forall (fun x => sq_nonneg |u x|)
  have hge : 0 ≤ AFun u := integral_nonneg_of_ae hnn
  rcases lt_or_eq_of_le hge with hpos | hzero
  · exact hpos
  · exfalso
    have hae0 : (fun x : X3 => |u x| ^ (2 : ℕ)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
    apply hnz
    filter_upwards [hae0] with x hx
    simp only [Pi.zero_apply] at hx
    have h0 : |u x| = 0 := by nlinarith
    exact abs_eq_zero.mp h0

lemma ground_identities {u : X3 → ℝ} (hu : groundFun u) :
    Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) ∧
    Integrable (fun x : X3 => |u x| ^ (10 : ℝ)) ∧
    Integrable (fun x : X3 => potFun u x * |u x| ^ (6 : ℝ)) ∧
    DFun u = AFun u + BFun u ∧
    BFun u = 35 * AFun u ∧
    CFun u = 4 * AFun u ∧
    DFun u = 36 * AFun u ∧
    EFun u = AFun u ∧
    0 < AFun u := by
  rcases hu with ⟨⟨hu2, hu10, hnz, hP⟩, hu_nn, hu_el, _⟩
  have hA_int := memLp_two_integrable_sq hu2
  have hB_int := memLp_ten_integrable_rpow hu10
  have hD_ae : ∀ᵐ x : X3 ∂volume, potFun u x * |u x| ^ (6 : ℝ) = |u x| ^ (2 : ℕ) + |u x| ^ (10 : ℝ) := by
    filter_upwards [hu_nn, hu_el] with x hnn hel
    rw [abs_of_nonneg hnn]
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]
      simp [Real.zero_rpow (by norm_num : (6 : ℝ) ≠ 0), Real.zero_rpow (by norm_num : (10 : ℝ) ≠ 0)]
    · have hmul : (u x + (u x) ^ ((10 : ℝ) - 1)) * u x = (potFun u x * (u x) ^ ((6 : ℝ) - 1)) * u x := by
        rw [hel]
      have h10 : (u x) ^ ((10 : ℝ) - 1) * u x = (u x) ^ (10 : ℝ) := by
        conv_rhs => rw [show (10 : ℝ) = ((10 : ℝ) - 1) + 1 by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have h6 : (u x) ^ ((6 : ℝ) - 1) * u x = (u x) ^ (6 : ℝ) := by
        conv_rhs => rw [show (6 : ℝ) = ((6 : ℝ) - 1) + 1 by ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have h2 : u x * u x = (u x) ^ (2 : ℕ) := by ring
      have hL : (u x + (u x) ^ ((10 : ℝ) - 1)) * u x = (u x) ^ (2 : ℕ) + (u x) ^ (10 : ℝ) := by
        rw [add_mul, h2, h10]
      have hR : (potFun u x * (u x) ^ ((6 : ℝ) - 1)) * u x = potFun u x * (u x) ^ (6 : ℝ) := by
        rw [mul_assoc, h6]
      linarith
  have hD_int : Integrable (fun x : X3 => potFun u x * |u x| ^ (6 : ℝ)) :=
    (hA_int.add hB_int).congr (hD_ae.mono (fun _ hx => hx.symm))
  have hD_eq : DFun u = AFun u + BFun u := by
    dsimp only [DFun, AFun, BFun]
    rw [← integral_add hA_int hB_int]
    exact integral_congr_ae hD_ae
  have hC_eq : CFun u = AFun u / 2 + BFun u / 10 := rfl
  have hP_eq : 3 * CFun u - 4 * DFun u / 12 = 0 := by
    dsimp only [PFun] at hP
    norm_num at hP ⊢
    linarith
  have hE_eq : EFun u = CFun u - DFun u / 12 := by
    dsimp only [EFun]; ring
  have hA_pos : 0 < AFun u := AFun_pos_of_memLp_ne_zero hu2 hnz
  refine ⟨hA_int, hB_int, hD_int, hD_eq, ?_, ?_, ?_, ?_, hA_pos⟩ <;> linarith

lemma finrank_X3 : Module.finrank ℝ X3 = 3 := by
  simp [X3]

lemma map_inv_smul_volume {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : X3 => c⁻¹ • x) volume = ENNReal.ofReal (c ^ 3) • (volume : Measure X3) := by
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hc.ne'), finrank_X3, inv_pow, inv_inv,
    abs_of_nonneg (pow_nonneg hc.le 3)]

lemma memLp_comp_inv_smul {w : X3 → ℝ} {p : ℝ≥0∞} (hw : MemLp w p volume)
    {c : ℝ} (hc : 0 < c) : MemLp (fun x : X3 => w (c⁻¹ • x)) p volume := by
  let e : X3 ≃ᵐ X3 := (Homeomorph.smul (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))).toMeasurableEquiv
  have hmp : MeasurePreserving e volume (ENNReal.ofReal (c ^ 3) • (volume : Measure X3)) :=
    ⟨e.measurable, map_inv_smul_volume hc⟩
  exact (hw.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp

lemma not_ae_zero_comp_inv_smul {w : X3 → ℝ} (hnz : ¬ (w =ᵐ[volume] (fun _ => 0)))
    {c : ℝ} (hc : 0 < c) : ¬ ((fun x : X3 => w (c⁻¹ • x)) =ᵐ[volume] (fun _ => 0)) := by
  intro h0
  apply hnz
  have hqmp : QuasiMeasurePreserving (fun y : X3 => c • y) volume volume := by
    refine ⟨(continuous_const_smul c).measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hc.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have h1 := hqmp.ae_eq_comp h0
  filter_upwards [h1] with y hy
  simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using hy

lemma AFun_dilate (w : X3 → ℝ) {c : ℝ} (hc : 0 < c) :
    AFun (fun x => w (c⁻¹ • x)) = c ^ 3 * AFun w := by
  dsimp only [AFun]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x : X3 => |w x| ^ (2 : ℕ)) hc.le,
    finrank_X3, smul_eq_mul]

lemma BFun_dilate (w : X3 → ℝ) {c : ℝ} (hc : 0 < c) :
    BFun (fun x => w (c⁻¹ • x)) = c ^ 3 * BFun w := by
  dsimp only [BFun]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x : X3 => |w x| ^ (10 : ℝ)) hc.le,
    finrank_X3, smul_eq_mul]

lemma CFun_dilate (w : X3 → ℝ) {c : ℝ} (hc : 0 < c) :
    CFun (fun x => w (c⁻¹ • x)) = c ^ 3 * CFun w := by
  dsimp only [CFun]
  have hA := AFun_dilate w hc
  have hB := BFun_dilate w hc
  dsimp only [AFun, BFun] at hA hB
  rw [hA, hB]; ring

lemma potFun_dilate (w : X3 → ℝ) {c : ℝ} (hc : 0 < c) (x : X3) :
    potFun (fun z => w (c⁻¹ • z)) x = c * potFun w (c⁻¹ • x) := by
  dsimp only [potFun]
  have h1 : (fun y : X3 => KFun (x - y) * |w (c⁻¹ • y)| ^ (6 : ℝ)) =
      fun y => (fun z : X3 => c⁻¹ ^ 2 * (KFun (c⁻¹ • x - z) * |w z| ^ (6 : ℝ))) (c⁻¹ • y) := by
    ext y
    have hsub : x - y = c • (c⁻¹ • x - c⁻¹ • y) := by
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, one_smul]
    rw [hsub, KFun_smul hc]
    ring
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : X3 => c⁻¹ ^ 2 * (KFun (c⁻¹ • x - z) * |w z| ^ (6 : ℝ))) hc.le,
    finrank_X3, smul_eq_mul, integral_const_mul]
  field_simp [hc.ne']

lemma DFun_dilate (w : X3 → ℝ) {c : ℝ} (hc : 0 < c) :
    DFun (fun x => w (c⁻¹ • x)) = c ^ 4 * DFun w := by
  dsimp only [DFun]
  have h1 : (fun x : X3 => potFun (fun z => w (c⁻¹ • z)) x * |w (c⁻¹ • x)| ^ (6 : ℝ)) =
      fun x => (fun z : X3 => c * (potFun w z * |w z| ^ (6 : ℝ))) (c⁻¹ • x) := by
    ext x; rw [potFun_dilate w hc x]; ring
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : X3 => c * (potFun w z * |w z| ^ (6 : ℝ))) hc.le,
    finrank_X3, smul_eq_mul, integral_const_mul]
  ring

lemma ground_energy_le_scaling {u w : X3 → ℝ} (hu : groundFun u)
    (hw2 : MemLp w 2 volume) (hw10 : MemLp w (ENNReal.ofReal (10 : ℝ)) volume)
    (hw_nz : ¬ (w =ᵐ[volume] (fun _ => 0)))
    (hC : 0 < CFun w) (hD : 0 < DFun w) :
    EFun u ≤ (729 / 4 : ℝ) * (CFun w) ^ 4 / (DFun w) ^ 3 := by
  set c : ℝ := 9 * CFun w / DFun w
  have hc : 0 < c := by positivity
  let wc : X3 → ℝ := fun x => w (c⁻¹ • x)
  have hwc_adm : admissibleFun wc := by
    refine ⟨memLp_comp_inv_smul hw2 hc, memLp_comp_inv_smul hw10 hc,
      not_ae_zero_comp_inv_smul hw_nz hc, ?_⟩
    dsimp only [PFun, wc]
    rw [CFun_dilate w hc, DFun_dilate w hc]
    dsimp only [c]
    field_simp [hD.ne']
    ring
  have hle := hu.2.2.2 wc hwc_adm
  have hEwc : EFun wc = (729 / 4 : ℝ) * (CFun w) ^ 4 / (DFun w) ^ 3 := by
    dsimp only [EFun, wc]
    rw [CFun_dilate w hc, DFun_dilate w hc]
    dsimp only [c]
    field_simp [hD.ne']
    ring
  linarith

end Tf078Helpers
