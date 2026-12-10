import Mathlib
/- hasDerivAt_log_norm from GmDirichletZeroCount.lean, blob e8e5b889 at e0987a60, BacklundGammaModulus.hasDerivAt_log_norm. -/
open Complex Set
open scoped RealInnerProductSpace
namespace AnchoredInverse
theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun u => Real.log ‖f u‖) (f' / f x).re x := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have h := (hf.norm_sq.log (pow_ne_zero 2 hn)).div_const 2
  convert h using 1
  · funext u
    rw [Real.log_pow]
    ring
  · rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.div_re,
      Complex.sq_norm]
    change f'.re * (f x).re / Complex.normSq (f x) +
      f'.im * (f x).im / Complex.normSq (f x) =
      2 * (f' * (starRingEnd ℂ) (f x)).re / Complex.normSq (f x) / 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

private theorem increasing_on {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hp : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).deriv ▸ hp x (interior_subset hx))

theorem variation {η r k : ℝ} (hη : 0 < η) (hηr : η ≤ r) {F v : ℝ → ℝ}
    (hd : ∀ x ∈ Icc η r, HasDerivAt F (v x) x)
    (hb : ∀ x ∈ Icc η r, |v x| ≤ 2+5*(3/2-x)+(3/(2*x)-1)*k) :
    |F η-F r| ≤ 2*(r-η)+5*((3/2)*(r-η)-(r^2-η^2)/2) +
      ((3/2)*Real.log (r/η)-(r-η))*k := by
  let A : ℝ → ℝ := fun x => 2*x+5*((3/2)*x-x^2/2)+((3/2)*Real.log x-x)*k
  let D : ℝ → ℝ := fun x => 2+5*(3/2-x)+(3/(2*x)-1)*k
  have hA (x : ℝ) (hx : x ∈ Icc η r) : HasDerivAt A (D x) x := by
    have hx0 := (hη.trans_le hx.1).ne'
    have hh := (((hasDerivAt_id x).const_mul 2).add
      ((((hasDerivAt_id x).const_mul (3/2)).sub (((hasDerivAt_id x).pow 2).div_const 2)).const_mul 5)).add
        ((((Real.hasDerivAt_log hx0).const_mul (3/2)).sub (hasDerivAt_id x)).mul_const k)
    change HasDerivAt A _ x at hh
    exact hh.congr_deriv (by dsimp [D]; ring)
  have mplus : MonotoneOn (fun x => A x+F x) (Icc η r) :=
    increasing_on (fun x hx => (hA x hx).add (hd x hx)) (fun x hx => by
      have := (abs_le.mp (hb x hx)).1
      dsimp [D]; linarith)
  have mminus : MonotoneOn (fun x => A x-F x) (Icc η r) :=
    increasing_on (fun x hx => (hA x hx).sub (hd x hx)) (fun x hx => by
      exact sub_nonneg.mpr (abs_le.mp (hb x hx)).2)
  have hp := mplus (left_mem_Icc.mpr hηr) (right_mem_Icc.mpr hηr) hηr
  have hm := mminus (left_mem_Icc.mpr hηr) (right_mem_Icc.mpr hηr) hηr
  dsimp only [A] at hp hm
  rw [Real.log_div (hη.trans_le hηr).ne' hη.ne']
  exact abs_le.mpr ⟨by linarith only [hm], by linarith only [hp]⟩

theorem exponent_nonneg {η r : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hr : r ≤ 3/2) :
    0 ≤ (3/2)*Real.log (r/η)-(r-η) := by
  have hr0 := hη.trans_le hηr
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hr0 hη)
  rw [inv_div] at hl
  have hmul := mul_le_mul_of_nonneg_left hl hr0.le
  have he : r*(1-η/r)=r-η := by field_simp
  rw [he] at hmul
  have hlog := Real.log_nonneg ((one_le_div hη).2 hηr)
  linarith only [hmul,mul_le_mul_of_nonneg_right hr hlog]

theorem extend_anchor {a b c E : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : max b b⁻¹ ≤ c)
    (hd : |Real.log a-Real.log b| ≤ E) : max a a⁻¹ ≤ c*Real.exp E := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hd
  apply max_le
  · have h := Real.exp_le_exp.mpr (show Real.log a ≤ Real.log b+E by linarith)
    rw [Real.exp_log ha,Real.exp_add,Real.exp_log hb] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _ |>.trans hc) (Real.exp_nonneg _))
  · have h := Real.exp_le_exp.mpr (show -Real.log a ≤ -Real.log b+E by linarith)
    rw [Real.exp_neg,Real.exp_log ha,Real.exp_add,Real.exp_neg,Real.exp_log hb] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _ |>.trans hc) (Real.exp_nonneg _))
end AnchoredInverse
