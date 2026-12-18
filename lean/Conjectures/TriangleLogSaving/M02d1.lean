import Mathlib

open scoped BigOperators
open MeasureTheory

namespace M02d1Proof

theorem main :
    ∀ (ρ1 ρ2 : ℝ) (f dZ Q : ℝ → ℝ),
      ρ1 ≠ ρ2 →
      ContDiff ℝ 2 f →
      ContDiff ℝ 1 dZ →
      ContDiff ℝ 1 Q →
      (∀ x ∈ Set.Icc (min ρ1 ρ2) (max ρ1 ρ2), Q x ≠ 0) →
      let g : ℝ → ℝ := fun x => deriv f x * dZ x / Q x
      deriv f ρ1 * (-dZ ρ1 / ((ρ1 - ρ2) * Q ρ1)) +
        deriv f ρ2 * (-dZ ρ2 / ((ρ2 - ρ1) * Q ρ2)) =
        -(∫ s in (0 : ℝ)..1, deriv g (ρ2 + s * (ρ1 - ρ2))) := by
  classical
  intro ρ1 ρ2 f dZ Q hne hf hdZ hQ hQnz g
  let L : ℝ := ρ1 - ρ2
  have hLne : L ≠ 0 := sub_ne_zero.mpr hne
  have hLne' : ρ2 - ρ1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let lin : ℝ → ℝ := fun s => ρ2 + s * L
  let F : ℝ → ℝ := fun s => g (lin s)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      lin s ∈ Set.Icc (min ρ1 ρ2) (max ρ1 ρ2) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hcomb : lin s = (1 - s) * ρ2 + s * ρ1 := by
      dsimp [lin, L]; ring
    constructor
    · have a1 : (1 - s) * min ρ1 ρ2 ≤ (1 - s) * ρ2 :=
        mul_le_mul_of_nonneg_left (min_le_right ρ1 ρ2) (by linarith)
      have a2 : s * min ρ1 ρ2 ≤ s * ρ1 :=
        mul_le_mul_of_nonneg_left (min_le_left ρ1 ρ2) hs0
      have hmin_eq : min ρ1 ρ2 = (1 - s) * min ρ1 ρ2 + s * min ρ1 ρ2 := by ring
      linarith only [a1, a2, hmin_eq, hcomb]
    · have b1 : (1 - s) * ρ2 ≤ (1 - s) * max ρ1 ρ2 :=
        mul_le_mul_of_nonneg_left (le_max_right ρ1 ρ2) (by linarith)
      have b2 : s * ρ1 ≤ s * max ρ1 ρ2 :=
        mul_le_mul_of_nonneg_left (le_max_left ρ1 ρ2) hs0
      have hmax_eq : max ρ1 ρ2 = (1 - s) * max ρ1 ρ2 + s * max ρ1 ρ2 := by ring
      linarith only [b1, b2, hmax_eq, hcomb]
  have hderf_cd : ContDiff ℝ 1 (deriv f) := by
    apply ContDiff.deriv'
    change ContDiff ℝ 2 f
    exact hf
  have hlin_cd : ContDiff ℝ 1 lin := by
    dsimp [lin]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  have hnum_cd : ContDiff ℝ 1 (fun s : ℝ => deriv f (lin s) * dZ (lin s)) :=
    (hderf_cd.comp hlin_cd).mul (hdZ.comp hlin_cd)
  have hden_cd : ContDiff ℝ 1 (fun s : ℝ => Q (lin s)) := hQ.comp hlin_cd
  have hQnz_comp : ∀ s ∈ Set.Icc (0 : ℝ) 1, Q (lin s) ≠ 0 := by
    intro s hs
    exact hQnz (lin s) (hseg s hs)
  have hF_cd : ContDiffOn ℝ 1 F (Set.Icc (0 : ℝ) 1) := by
    have hdiv : ContDiffOn ℝ 1
        (fun s : ℝ => deriv f (lin s) * dZ (lin s) / Q (lin s))
        (Set.Icc (0 : ℝ) 1) :=
      hnum_cd.contDiffOn.div hden_cd.contDiffOn hQnz_comp
    have hfun : F = fun s : ℝ => deriv f (lin s) * dZ (lin s) / Q (lin s) := by
      funext s
      rfl
    rw [hfun]
    exact hdiv
  have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc hF_cd (by norm_num : (0 : ℝ) ≤ 1)
  have hF1 : F 1 = g ρ1 := by
    dsimp [F, lin, L]
    ring_nf
  have hF0 : F 0 = g ρ2 := by
    dsimp [F, lin, L]
    ring_nf
  have hderiv_lin : ∀ s : ℝ, HasDerivAt lin L s := by
    intro s
    dsimp [lin]
    simpa [add_comm] using ((hasDerivAt_id s).mul_const L).const_add ρ2
  have hderiv_F : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv F s = deriv g (lin s) * L := by
    intro s hs
    have hx := hseg s hs
    have hxQ := hQnz (lin s) hx
    have hderf_diff : Differentiable ℝ (deriv f) := hderf_cd.differentiable one_ne_zero
    have hdZ_diff : Differentiable ℝ dZ := hdZ.differentiable one_ne_zero
    have hQ_diff : Differentiable ℝ Q := hQ.differentiable one_ne_zero
    have hg_diff : DifferentiableAt ℝ g (lin s) := by
      dsimp [g]
      exact ((hderf_diff (lin s)).mul (hdZ_diff (lin s))).div (hQ_diff (lin s)) hxQ
    have hcomp := (hg_diff.hasDerivAt).comp s (hderiv_lin s)
    change deriv (g ∘ lin) s = deriv g (lin s) * L
    exact hcomp.deriv
  have hInt_congr : (∫ s in (0 : ℝ)..1, deriv F s) =
      ∫ s in (0 : ℝ)..1, deriv g (lin s) * L := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
    exact hderiv_F s hsI
  have hInt_mul : (∫ s in (0 : ℝ)..1, deriv g (lin s) * L) =
      (∫ s in (0 : ℝ)..1, deriv g (lin s)) * L := by
    rw [intervalIntegral.integral_mul_const]
  have hrel : (∫ s in (0 : ℝ)..1, deriv g (lin s)) * L = g ρ1 - g ρ2 := by
    rw [← hInt_mul, ← hInt_congr, hFTC, hF1, hF0]
  have hI : (∫ s in (0 : ℝ)..1, deriv g (lin s)) = (g ρ1 - g ρ2) / L := by
    rw [eq_div_iff hLne]
    exact hrel
  rw [show (fun s : ℝ => deriv g (ρ2 + s * (ρ1 - ρ2))) =
      fun s : ℝ => deriv g (lin s) by rfl]
  rw [hI]
  have hQ1 : Q ρ1 ≠ 0 := hQnz ρ1 ⟨min_le_left _ _, le_max_left _ _⟩
  have hQ2 : Q ρ2 ≠ 0 := hQnz ρ2 ⟨min_le_right _ _, le_max_right _ _⟩
  dsimp [g, L]
  field_simp [hLne, hLne', hQ1, hQ2]
  ring

end M02d1Proof

theorem Conjectures.TriangleLogSaving.M02d1 : (∀ (ρ1 ρ2 : ℝ) (f dZ Q : ℝ → ℝ),
  ρ1 ≠ ρ2 →
  ContDiff ℝ 2 f →
  ContDiff ℝ 1 dZ →
  ContDiff ℝ 1 Q →
  (∀ x ∈ Set.Icc (min ρ1 ρ2) (max ρ1 ρ2), Q x ≠ 0) →
  let g : ℝ → ℝ := fun x => deriv f x * dZ x / Q x
  deriv f ρ1 * (-dZ ρ1 / ((ρ1 - ρ2) * Q ρ1)) +
    deriv f ρ2 * (-dZ ρ2 / ((ρ2 - ρ1) * Q ρ2)) =
    -(∫ s in (0 : ℝ)..1, deriv g (ρ2 + s * (ρ1 - ρ2))) ) := by
  classical
  exact M02d1Proof.main
