import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Complex Set Metric
open scoped ComplexOrder

private theorem rectangleBound {h T : ℝ} (hh : 0 < h) (hT : 0 < T)
    {g : ℂ → ℂ}
    (hc : ContinuousOn g {z | 0 ≤ z.re ∧ z.re ≤ h ∧ |z.im| ≤ T})
    (hd : DifferentiableOn ℂ g {z | 0 < z.re ∧ z.re < h ∧ |z.im| < T})
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ h → |z.im| ≤ T →
      (z.re = 0 ∨ z.re = h ∨ |z.im| = T) → ‖g z‖ ≤ 1)
    (z : ℂ) (hl : 0 ≤ z.re) (hr : z.re ≤ h) (hy : |z.im| ≤ T) : ‖g z‖ ≤ 1 := by
  let S := Complex.reProdIm (Ioo (0:ℝ) h) (Ioo (-T) T)
  have hcl : closure S = Complex.reProdIm (Icc (0:ℝ) h) (Icc (-T) T) := by
    dsimp only [S]
    rw [closure_reProdIm, closure_Ioo hh.ne, closure_Ioo (neg_lt_self hT).ne]
  have hdc : DiffContOnCl ℂ g S := by
    refine ⟨hd.mono (fun w hw => ⟨hw.1.1, hw.1.2, abs_lt.mpr hw.2⟩), ?_⟩
    rw [hcl]
    exact hc.mono (fun w hw => ⟨hw.1.1, hw.1.2, abs_le.mpr hw.2⟩)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hdc _ ((hcl ▸ ⟨⟨hl,hr⟩,abs_le.mp hy⟩) : z ∈ closure S)
  intro w hw
  have hwc := frontier_subset_closure hw
  rw [hcl] at hwc
  have hyw := abs_le.mpr hwc.2
  apply hb w hwc.1.1 hwc.1.2 hyw
  by_contra! ha
  have hi : w ∈ S := ⟨⟨lt_of_le_of_ne hwc.1.1 (Ne.symm ha.1),
    lt_of_le_of_ne hwc.1.2 ha.2.1⟩, abs_lt.mp (lt_of_le_of_ne hyw ha.2.2)⟩
  exact hw.2 ((isOpen_Ioo.reProdIm isOpen_Ioo).interior_eq.symm ▸ hi)

private theorem cosLower {h x : ℝ} (hh : 0 < h) (h0 : 0 ≤ x) (hx : x ≤ h) :
    1 ≤ Real.sqrt 2 * Real.cos (Real.pi/(2*h)*(x-h/2)) := by
  let k := Real.pi/(2*h)
  have hk : 0 < k := by dsimp [k]; positivity
  have he : k*(h/2) = Real.pi/4 := by dsimp [k]; field_simp; ring
  have hb : |k*(x-h/2)| ≤ Real.pi/4 := by
    rw [← he, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith)) hk.le
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
  rw [Real.cos_abs, Real.cos_pi_div_four] at hcos
  have hs := mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg 2)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem Conjectures.Goldbach.AlpogeRouteRatiosRectangularBoundaryLeakage : (∀ (f : ℂ → ℂ) (h T A R U : ℝ),
  0 < h → 0 < T → 0 < A → 0 < R → 0 < U →
  ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ h ∧ |z.im| ≤ T} →
  DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < h ∧ |z.im| < T} →
  (∀ y : ℝ, |y| ≤ T → ‖f ((y : ℂ)*Complex.I)‖ ≤ A) →
  (∀ y : ℝ, |y| ≤ T → ‖f ((h : ℂ)+(y : ℂ)*Complex.I)‖ ≤ R) →
  (∀ z : ℂ, 0 ≤ z.re → z.re ≤ h → |z.im| = T → ‖f z‖ ≤ U) →
  ∀ x y : ℝ, 0 ≤ x → x ≤ h → |y| ≤ T →
    let k := Real.pi/(2*h)
    let b := Real.sqrt 2 * Real.cos (k*(x-h/2)) * Real.cosh (k*y) / Real.cosh (k*T)
    ‖f ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      A^(1-x/h) * R^(x/h) * (max 1 (U/min A R))^b) := by
  intro f h T A R U hh hT hA hR hU hc hd hleft hright htop
  let k := Real.pi/(2*h)
  let Q := max 1 (U/min A R)
  let b := fun x y : ℝ => Real.sqrt 2 * Real.cos (k*(x-h/2)) * Real.cosh (k*y) / Real.cosh (k*T)
  let base := fun x : ℝ => (1-x/h)*Real.log A + (x/h)*Real.log R
  let P := fun z : ℂ => (1-z*(h⁻¹:ℝ))*(Real.log A:ℝ) + z*(h⁻¹:ℝ)*(Real.log R:ℝ) +
    ((Real.sqrt 2 / Real.cosh (k*T) * Real.log Q : ℝ) : ℂ) *
      Complex.cos ((k:ℂ)*(z - ((h/2 : ℝ) : ℂ)))
  let g := fun z : ℂ => f z * Complex.exp (-P z)
  have hp : Differentiable ℂ P := by dsimp [P]; fun_prop
  have pre (z : ℂ) : (P z).re = base z.re + b z.re z.im * Real.log Q := by
    dsimp only [P, base, b]
    have hhcos (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
      rw [Complex.cos_eq]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh, ← Complex.ofReal_mul, Complex.sub_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, sub_zero, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.sub_im, zero_mul, mul_zero,
      sub_zero, hhcos, div_eq_mul_inv]
    ring
  have hiff (z : ℂ) : ‖g z‖ ≤ 1 ↔ ‖f z‖ ≤ Real.exp (base z.re + b z.re z.im * Real.log Q) := by
    simp only [g, norm_mul, Complex.norm_exp, Complex.neg_re, pre, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_one (Real.exp_pos _)]
  have hq : 1 ≤ Q := le_max_left _ _
  have hq0 : 0 < Q := lt_of_lt_of_le zero_lt_one hq
  have hlog := Real.log_nonneg hq
  have hpos (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ h) : 0 ≤ b x y := by
    have hl := cosLower hh hx hx'
    exact div_nonneg (mul_nonneg (zero_le_one.trans hl) (Real.cosh_pos _).le) (Real.cosh_pos _).le
  have hhor (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ h) (hy : |y| = T) : 1 ≤ b x y := by
    have he : Real.cosh (k*y) = Real.cosh (k*T) := by
      rcases (abs_eq hT.le).mp hy with h₁ | h₂
      · rw [h₁]
      · rw [h₂, mul_neg, Real.cosh_neg]
    simpa [b, he, (Real.cosh_pos (k*T)).ne'] using cosLower hh hx hx'
  have boundary (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ h) (hy : |z.im| ≤ T)
      (hs : z.re = 0 ∨ z.re = h ∨ |z.im| = T) : ‖g z‖ ≤ 1 := by
    rw [hiff]
    have hbpos := mul_nonneg (hpos z.re z.im hx hx') hlog
    rcases hs with hl | hr | ht
    · have hz : z = (z.im : ℂ)*I := by rw [← Complex.re_add_im z, hl]; simp
      calc
        ‖f z‖ ≤ A := by nth_rw 1 [hz]; exact hleft _ hy
        _ = Real.exp (Real.log A) := (Real.exp_log hA).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by simpa [base,hl] using hbpos)
    · have hz : z = (h : ℂ)+(z.im : ℂ)*I := by simpa only [hr] using (Complex.re_add_im z).symm
      calc
        ‖f z‖ ≤ R := by nth_rw 1 [hz]; exact hright _ hy
        _ = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by simpa [base,hr,hh.ne'] using hbpos)
    · have hmin := lt_min hA hR
      have hml := Real.log_le_log hmin (min_le_left A R)
      have hmr := Real.log_le_log hmin (min_le_right A R)
      have hx1 : z.re/h ≤ 1 := (div_le_one hh).mpr hx'
      have hbase : Real.log (min A R) ≤ base z.re := by
        dsimp [base]
        nlinarith [mul_le_mul_of_nonneg_left hml (sub_nonneg.mpr hx1),
          mul_le_mul_of_nonneg_left hmr (div_nonneg hx hh.le)]
      have hq' : Real.log U - Real.log (min A R) ≤ Real.log Q := by
        rw [← Real.log_div hU.ne' hmin.ne']
        exact Real.log_le_log (div_pos hU hmin) (le_max_right _ _)
      apply (htop z hx hx' ht).trans
      rw [← Real.exp_log hU]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right (hhor z.re z.im hx hx' ht) hlog]
  intro x y hx hx' hy
  let z : ℂ := (x : ℂ)+(y : ℂ)*I
  have hzre : z.re = x := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hgd : Differentiable ℂ (fun z => Complex.exp (-P z)) := hp.neg.cexp
  have h := (hiff z).mp (rectangleBound hh hT (hc.mul hgd.continuous.continuousOn)
    (hd.mul hgd.differentiableOn) boundary z (hzre ▸ hx) (hzre ▸ hx') (hzim ▸ hy))
  rw [hzre,hzim] at h
  refine h.trans_eq ?_
  dsimp only [base]
  rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hR,
    Real.rpow_def_of_pos hq0]
  simp only [mul_comm (Real.log A), mul_comm (Real.log R), mul_comm (Real.log Q)]
  rfl
