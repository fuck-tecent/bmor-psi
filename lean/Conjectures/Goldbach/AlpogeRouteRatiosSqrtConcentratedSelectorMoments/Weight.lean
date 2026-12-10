import Mathlib

/- 复用 243e13e4 版 AlpogeRoutePrincipalSelectorVariation 的 sinc 导数与 Gamma 积分。 -/
namespace ConcentratedMoments
open MeasureTheory Set
noncomputable section
def sincFn (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

theorem sincFn_eq (u : ℝ) : sincFn u = Real.sinc (Real.pi * (u - 1)) := by
  unfold sincFn
  by_cases hu : u = 1
  · simp [hu, Real.sinc_zero]
  · have h0 : Real.pi * (u - 1) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)
    simp [hu, Real.sinc_of_ne_zero h0]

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

private lemma abs_x_cos_sub_sin_le (x : ℝ) : |x * Real.cos x - Real.sin x| ≤ x ^ 2 / 2 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → |s * Real.cos s - Real.sin s| ≤ s ^ 2 / 2 by
    by_cases hx : 0 ≤ x
    · exact hnonneg x hx
    · have hnx : 0 ≤ -x := by linarith
      have hh := hnonneg (-x) hnx
      rw [Real.cos_neg, Real.sin_neg,
        show -x * Real.cos x - -Real.sin x = -(x * Real.cos x - Real.sin x) by ring,
        abs_neg] at hh
      simpa using hh
  intro s hs
  rw [abs_le]
  constructor
  · let g : ℝ → ℝ := fun t => t ^ 2 / 2 + (t * Real.cos t - Real.sin t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.sin t)) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y) (-t * Real.sin t) t :=
        (((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
      · intro t _
        exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        rw [(hderiv t).deriv]
        have hsin : Real.sin t ≤ 1 := Real.sin_le_one t
        nlinarith
    have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
    dsimp [g] at h0
    rw [Real.cos_zero, Real.sin_zero] at h0
    linarith
  · let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (t * Real.cos t - Real.sin t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (1 + Real.sin t)) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y) (-t * Real.sin t) t :=
        (((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
      · intro t _
        exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        rw [(hderiv t).deriv]
        have hsin : -1 ≤ Real.sin t := Real.neg_one_le_sin t
        nlinarith
    have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
    dsimp [g] at h0
    rw [Real.cos_zero, Real.sin_zero] at h0
    linarith

private def sincDeriv (x : ℝ) : ℝ :=
  if x = 0 then 0 else (x * Real.cos x - Real.sin x) / x ^ 2

private lemma hasDerivAt_real_sinc (x : ℝ) : HasDerivAt Real.sinc (sincDeriv x) x := by
  by_cases hx : x = 0
  · subst hx
    unfold sincDeriv
    simp only [ite_true]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ‖t⁻¹ • (Real.sinc (0 + t) - Real.sinc 0)‖ ≤ |t| / 6 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [zero_add, Real.sinc_of_ne_zero ht0, Real.sinc_zero, smul_eq_mul, Real.norm_eq_abs]
      have heq : t⁻¹ * (Real.sin t / t - 1) = (Real.sin t - t) / t ^ 2 := by
        field_simp [ht0]
      rw [heq, abs_div, abs_of_pos (sq_pos_of_ne_zero ht0), ← sq_abs]
      have ht2 : 0 < |t| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr ht0)
      rw [div_le_iff₀ ht2]
      have hcube : |Real.sin t - t| ≤ |t| ^ 3 / 6 := abs_sin_sub_le_cube
      nlinarith
    have htend : Filter.Tendsto (fun t : ℝ => |t| / 6) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => |t| / 6) := continuous_abs.div_const 6
      have hc0 : Filter.Tendsto (fun t : ℝ => |t| / 6) (nhds 0) (nhds (|(0 : ℝ)| / 6)) :=
        (hc.continuousAt (x := 0)).tendsto
      have h00 : |(0 : ℝ)| / 6 = 0 := by norm_num
      rw [h00] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound htend
  · unfold sincDeriv
    simp only [hx, ite_false]
    have hquot : HasDerivAt (fun y : ℝ => Real.sin y / y)
        ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
      ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx).congr_deriv (by ring)
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero hy

private lemma abs_sincDeriv_le_half (x : ℝ) : |sincDeriv x| ≤ 1 / 2 := by
  unfold sincDeriv
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ite_false, abs_div, abs_of_pos (sq_pos_of_ne_zero hx)]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    rw [div_le_div_iff₀ hx2 (by norm_num)]
    linarith [abs_x_cos_sub_sin_le x]

def base (u : ℝ) := Real.exp (84*(1-u))*(sincFn u)^2
def weight (u : ℝ) := u^64*base u
private lemma hasDerivAt_base (u : ℝ) :
    HasDerivAt base
      (Real.exp (84 * (1 - u)) *
        (-84 * (sincFn u) ^ 2 + 2 * sincFn u * (Real.pi * sincDeriv (Real.pi * (u - 1))))) u := by
  unfold base
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (84 * (1 - x)))
      (-84 * Real.exp (84 * (1 - u))) u := by
    have hlin : HasDerivAt (fun x : ℝ => 84 * (1 - x)) (-84) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul 84).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hsinc : HasDerivAt sincFn (Real.pi * sincDeriv (Real.pi * (u - 1))) u := by
    have hfun : sincFn = fun x => Real.sinc (Real.pi * (x - 1)) := funext sincFn_eq
    rw [hfun]
    have hlin : HasDerivAt (fun x : ℝ => Real.pi * (x - 1)) Real.pi u :=
      (((hasDerivAt_id' u).sub (hasDerivAt_const u (1 : ℝ))).const_mul Real.pi).congr_deriv (by ring)
    have hcomp : HasDerivAt (Real.sinc ∘ fun x : ℝ => Real.pi * (x - 1))
        (sincDeriv (Real.pi * (u - 1)) * Real.pi) u :=
      HasDerivAt.comp u (hasDerivAt_real_sinc (Real.pi * (u - 1))) hlin
    exact hcomp.congr_deriv (by ring)
  have hsq : HasDerivAt (fun x : ℝ => (sincFn x) ^ 2)
      (2 * sincFn u * (Real.pi * sincDeriv (Real.pi * (u - 1)))) u :=
    (hsinc.pow 2).congr_deriv (by ring)
  exact (hexp.mul hsq).congr_deriv (by ring)


theorem abs_sinc (u : ℝ) : |sincFn u| ≤ 1 := by rw [sincFn_eq];exact Real.abs_sinc_le_one _
set_option maxRecDepth 4000 in
theorem weight_diff (u : ℝ) : DifferentiableAt ℝ weight u :=
  (((hasDerivAt_id' u).pow 64).mul (hasDerivAt_base u)).differentiableAt

theorem weight_bound (u : ℝ) (hu : 0 < u) :
    |deriv weight u| ≤ Real.exp (84*(1-u))*(64*u^63+88*u^64) := by
  let E := Real.exp (84*(1-u))
  let v := sincFn u
  let t := sincDeriv (Real.pi*(u-1))
  have he := Real.exp_pos (84*(1-u))
  have hv : |v| ≤ 1 := abs_sinc u
  have ht : |t| ≤ 1/2 := abs_sincDeriv_le_half _
  have hv2 : |v^2| ≤ 1 := by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hh := ((hasDerivAt_id' u).pow 64).mul (hasDerivAt_base u)
  have hd : deriv weight u = E*(64*u^63*v^2 + u^64*(-84*v^2+2*v*(Real.pi*t))) := by
    rw [show deriv weight u = _ from hh.deriv]
    dsimp only [base,E,v,t]; norm_num; ring
  rw [hd,abs_mul,abs_of_pos he]
  apply mul_le_mul_of_nonneg_left _ he.le
  have h1 : |64*u^63*v^2| ≤ 64*u^63 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 64*u^63)]
    exact mul_le_of_le_one_right (by positivity) hv2
  have h2 : |-84*v^2+2*v*(Real.pi*t)| ≤ 88 := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    norm_num
    have hh₁ := mul_le_mul_of_nonneg_left hv2 (by norm_num : (0:ℝ) ≤ 84)
    rw [abs_of_nonneg (sq_nonneg v)] at hh₁
    have hh₂ : |v| * |t| ≤ 1 * (1/2:ℝ) := mul_le_mul hv ht (abs_nonneg _) zero_le_one
    nlinarith only [hh₁,hh₂, mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (mul_nonneg (abs_nonneg v) (abs_nonneg t))]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u^64 by positivity)
  rw [← abs_of_nonneg (by positivity : 0 ≤ u^64), ← abs_mul] at h3
  rw [abs_of_nonneg (by positivity : 0 ≤ u^64)] at h3
  exact (abs_add_le _ _).trans (by linarith only [h1,h3])

end
end ConcentratedMoments
