import Mathlib

open MeasureTheory Real Set
open scoped FourierTransform

namespace Conjectures.Goldbach.LiuSmoothBlog_aux

set_option maxHeartbeats 1000000 in
theorem pairing (g : ℝ → ℂ) (hs : HasCompactSupport g)
    (hd : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) g) :
    (∫ t : ℝ, deriv (fun t : ℝ => 𝓕 g (t / (2 * π))) t *
      star (𝓕 g (t / (2 * π)))) =
    ∫ x : ℝ, (-2 * (π : ℂ) * Complex.I * x) * g x * star (g x) := by
  let v := fun x : ℝ => (-2 * (π : ℂ) * Complex.I * x) * g x
  have vs : HasCompactSupport v :=
    hs.mul_left (f := fun x : ℝ => -2 * (π : ℂ) * Complex.I * x)
  have vd : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) v :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hd
  have hi : Integrable (fun x : ℝ => x • g x) :=
    (continuous_id.smul hd.continuous).integrable_of_hasCompactSupport
      (hs.smul_left (f := id))
  have hp : (∫ x : ℝ, 𝓕 v x * star (𝓕 g x)) = ∫ x : ℝ, v x * star (g x) := by
    have h := SchwartzMap.integral_inner_fourier_fourier (hs.toSchwartzMap hd) (vs.toSchwartzMap vd)
    simp only [RCLike.inner_apply] at h
    exact h
  have he (t : ℝ) : deriv (fun t : ℝ => 𝓕 g (t / (2 * π))) t =
      (1 / (2 * π) : ℝ) • 𝓕 v (t / (2 * π)) := by
    have hh : HasDerivAt (𝓕 g) (𝓕 v (t / (2 * π))) (t / (2 * π)) :=
      Real.hasDerivAt_fourier (hd.continuous.integrable_of_hasCompactSupport hs) hi _
    have ha := (hasDerivAt_id' t).div_const (2 * π)
    exact (hh.scomp (h := fun y : ℝ => y / (2 * π)) t ha).deriv
  simp_rw [he, smul_mul_assoc]
  rw [integral_smul, Measure.integral_comp_div (fun x => 𝓕 v x * star (𝓕 g x)),
    abs_of_pos (by positivity : 0 < 2 * π), smul_smul, one_div,
    inv_mul_cancel₀ (by positivity : 2 * π ≠ 0), one_smul, hp]

theorem substLog (W : ℝ → ℂ) :
    (∫ u in Ioi (0:ℝ), (‖W u‖ : ℂ)^2 * Real.log u) =
    ∫ x : ℝ, (Real.exp (-x) : ℂ) * ((‖W (Real.exp (-x))‖ : ℂ)^2 * (-(x : ℂ))) := by
  have him : Real.exp ∘ Neg.neg '' univ = Ioi (0:ℝ) := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]
  have hin : univ.InjOn (Real.exp ∘ Neg.neg) :=
    (Real.exp_injective.comp neg_injective).injOn
  have hder : ∀ x ∈ univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ => mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  rw [← him, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder hin]
  simp [abs_of_pos (Real.exp_pos _), Complex.real_smul]

end Conjectures.Goldbach.LiuSmoothBlog_aux
open Conjectures.Goldbach.LiuSmoothBlog_aux

theorem Conjectures.Goldbach.LiuSmoothBlog : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    ∀ W, Good W → (∫ t : ℝ, deriv (f W) t * star (f W t)) =
      2*(Real.pi:ℂ)*Complex.I*((∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u):ℂ)) := by
  dsimp only
  intro W h
  rcases h with ⟨hd, hs, ht⟩
  let g := fun x : ℝ => Real.exp (-(1/2 : ℝ) * x) • W (Real.exp (-x))
  have hg : HasCompactSupport g := by
    have hc : ContinuousOn (fun y : ℝ => -Real.log y) (tsupport W) :=
      (Real.continuousOn_log.mono (fun y hy => ne_of_gt (ht hy))).neg
    refine HasCompactSupport.of_support_subset_isCompact (IsCompact.image_of_continuousOn hs hc) ?_
    intro x hx
    refine ⟨Real.exp (-x), subset_closure ?_, by simp⟩
    change W (Real.exp (-x)) ≠ 0
    intro hz
    exact hx (by simp [g, hz])
  have hgd : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) g :=
    (contDiff_const.mul contDiff_id).exp.smul (hd.comp contDiff_id.neg.exp)
  have hm : (fun t : ℝ => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)) =
      fun t : ℝ => 𝓕 g (t / (2 * π)) := by
    funext t
    rw [mellin_eq_fourier]
    simp [g, Complex.div_re, Complex.div_im]
  change (∫ t : ℝ, deriv (fun t : ℝ => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)) t *
    star ((fun t : ℝ => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)) t)) = _
  rw [hm, pairing g hg hgd, substLog, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hn : ‖g x‖^2 = Real.exp (-x) * ‖W (Real.exp (-x))‖^2 := by
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_pow, sq, ← Real.exp_add]
    ring_nf
  rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  push_cast
  ring
