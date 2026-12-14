import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomKernel

/-! A positive subregion in the unfolded integral. Put the y integral
on the outside, so that the inner variable can be rescaled by z u
after using Fubini, with no exceptional sets to transform. -/

noncomputable section
open MeasureTheory
namespace Dwork.Tau.Mean.Geom

private lemma lower_unit {s : Set ℝ} (hs : volume.real s = 1)
    {g : ℝ → ℝ} (hi : Integrable g) (hn : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ᵐ x ∂volume.restrict s, a ≤ g x) : a ≤ ∫ x, g x := by
  calc
    a = ∫ _x in s, a := by rw [setIntegral_const, hs, one_smul]
    _ ≤ ∫ x in s, g x :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => ha)) hi.integrableOn hl
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall hn)

private lemma lower_scaled {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hi : Integrable g)
    (hn : ∀ x, 0 ≤ g x) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hl : ∀ t ∈ Set.Icc (1 : ℝ) 2, f t ≤ g (b * t)) :
    b * (∫ t in Set.Icc (1 : ℝ) 2, f t) ≤ ∫ x, g x := by
  have h := hi.comp_mul_left' hb.ne'
  have h' : (∫ t in Set.Icc (1 : ℝ) 2, f t) ≤ ∫ t, g (b * t) := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hf) h.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Icc hl)).trans ?_
    exact setIntegral_le_integral h (Filter.Eventually.of_forall (fun t => hn (b * t)))
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at h'
  exact (le_inv_mul_iff₀ hb).mp h'

theorem shifted_lower_aux {z : ℝ} (hz : 0 < z) {F : JPoint → ℝ} (hi : Integrable F)
    (hn : ∀ w, 0 ≤ F w) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hl : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      f t ≤ F ((u, z * u * t),y)) :
    z * (∫ t in Set.Icc (1 : ℝ) 2, f t) ≤ ∫ w, F w := by
  have hi' : Integrable F ((volume : Measure (ℝ × ℝ)).prod volume) := hi
  have hfn : 0 ≤ ∫ t in Set.Icc (1 : ℝ) 2, f t := integral_nonneg hf
  have hp := mul_nonneg hz.le hfn
  refine (lower_unit (s := Set.Icc (0 : ℝ) 1) (by norm_num [Real.volume_real_Icc])
    hi'.integral_prod_right (fun y => integral_nonneg fun p => hn (p,y)) hp ?_).trans_eq
    (integral_prod_symm F hi').symm
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hi'.prod_left_ae]
    with y hy hiy
  have hj : Integrable (fun p => F (p,y)) ((volume : Measure ℝ).prod volume) := hiy
  refine (lower_unit (s := Set.Icc (1 : ℝ) 2) (by norm_num [Real.volume_real_Icc])
    hj.integral_prod_left (fun u => integral_nonneg fun x => hn ((u,x),y)) hp ?_).trans_eq
    (integral_prod _ hj).symm
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hj.prod_right_ae]
    with u hu hiu
  have hzu : z ≤ z * u := le_mul_of_one_le_right hz.le hu.1
  exact (mul_le_mul_of_nonneg_right hzu hfn).trans
    (lower_scaled (hz.trans_le hzu) hiu (fun x => hn ((u,x),y)) hf (fun t ht => hl u hu t ht y hy))

end Dwork.Tau.Mean.Geom
