import Mathlib
/- The cubic sine remainder uses the public AlpogeRoutePrincipalSelectorVariation
   (blob 61e6ac98), abs_sin_sub_le_cube, under Apache-2.0. -/
namespace ConcLower
private lemma sin_sub_self_nonpos {s : ℝ} (hs : 0 ≤ s) : Real.sin s ≤ s := by
  have h : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hs] at h
  exact (abs_le.mp h).2

private lemma one_sub_cos_le_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    1 - Real.cos s ≤ s ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.cos t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t).deriv]
      linarith [sin_sub_self_nonpos ht0.le]
  have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
  dsimp [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma abs_sin_sub_le_cube {x : ℝ} : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → |Real.sin s - s| ≤ s ^ 3 / 6 by
    by_cases hx : 0 ≤ x
    · simpa [abs_of_nonneg hx] using hnonneg x hx
    · have hnx : 0 ≤ -x := by linarith
      have hh := hnonneg (-x) hnx
      rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at hh
      simpa [abs_of_neg (lt_of_not_ge hx)] using hh
  intro s hs
  have hge : 0 ≤ s - Real.sin s := by linarith [sin_sub_self_nonpos hs]
  rw [abs_sub_comm, abs_of_nonneg hge]
  let g : ℝ → ℝ := fun t => t ^ 3 / 6 - (t - Real.sin t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 2 / 2 - (1 - Real.cos t)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => y - Real.sin y) (1 - Real.cos t) t :=
      (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t).deriv]
      linarith [one_sub_cos_le_sq_div_two ht0.le]
  have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
  dsimp [g] at h0
  rw [Real.sin_zero] at h0
  linarith

lemma lower_sinc (t : ℝ) : 1-t^2/3 ≤ (Real.sinc t)^2 := by
  by_cases ht : t=0
  · simp [ht]
  have h : |Real.sinc t - 1| ≤ t^2/6 := by
    rw [Real.sinc_of_ne_zero ht,show Real.sin t/t-1=(Real.sin t-t)/t by field_simp,abs_div,
      div_le_iff₀ (abs_pos.mpr ht)]
    exact abs_sin_sub_le_cube.trans_eq (by rw [← sq_abs t];ring)
  have := (abs_le.mp h).1
  nlinarith only [this,sq_nonneg (Real.sinc t-1)]
end ConcLower
