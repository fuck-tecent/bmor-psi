import Conjectures.TriangleLogSaving.SF9.Dirichlet
import Conjectures.EmberEdisonNumberTheory.OeisLindelofFromRh

/- On the critical line use the Lindelof bound from the verified
   EmberEdisonNumberTheory module OeisLindelofFromRh. -/
noncomputable section
open MeasureTheory Set
namespace SquareWindow

def kernel (v t : ℝ) := (((1+v:ℝ):ℂ) ^ line t - 1) / line t

lemma kernel_small {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : ‖kernel v t‖ ≤ v := by
  let s := line t
  have hd (x : ℝ) (hx : x ∈ Icc (1:ℝ) (1+v)) :
      HasDerivWithinAt (fun y : ℝ => (y:ℂ)^s) (s * (x:ℂ)^(s-1)) (Icc 1 (1+v)) x :=
    (hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le hx.1).ne' (line_ne t)).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Ico (1:ℝ) (1+v)) : ‖s * (x:ℂ)^(s-1)‖ ≤ ‖s‖ := by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx.1)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact Real.rpow_le_one_of_one_le_of_nonpos hx.1 (by
      rw [Complex.sub_re, Complex.one_re, line_re]; norm_num)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (1+v) (by
    exact ⟨by linarith,le_rfl⟩)
  rw [Complex.ofReal_one,Complex.one_cpow,add_sub_cancel_left] at he
  rw [kernel,norm_div,div_le_iff₀ (norm_pos_iff.mpr (line_ne t)),mul_comm v]
  exact he

lemma kernel_large {v R t : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2)
    (hr : 0 < R) (ht : R ≤ |t|) : ‖kernel v t‖ ≤ 3/R := by
  have ht' : R ≤ ‖line t‖ := ht.trans (by simpa only [line_im] using Complex.abs_im_le_norm (line t))
  rw [kernel,norm_div]
  refine div_le_div₀ (by norm_num) ?_ hr ht'
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),line_re,norm_one,← Real.sqrt_eq_rpow]
  have ht'' : Real.sqrt (1+v) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith

def growth (R : ℝ) := R^(2/100:ℝ)

def ZetaBound (C : ℝ) := ∀ t : ℝ, ‖riemannZeta (line t)‖ ≤ C * (1+|t|)^(1/100:ℝ)

lemma zeta_input (rh : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ZetaBound C := by
  obtain ⟨C,hc⟩ := Conjectures.EmberEdisonNumberTheory.OeisLindelofFromRh rh
    (1/100:ℝ) (by norm_num)
  refine ⟨|C|+1,by positivity,?_⟩
  intro t
  exact (hc t).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))

lemma growth_pos {R : ℝ} (hr : 0 < R) : 0 < growth R := by
  unfold growth
  positivity

lemma growth_mul {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    growth (X*Y) = growth X * growth Y := Real.mul_rpow hx hy

lemma zeta_local {C R : ℝ} (_hc : 0 < C) (hz : ZetaBound C)
    (hr : 1 ≤ R) {t : ℝ} (ht : |t| ≤ 2*R) :
    ‖riemannZeta (line t)‖^2 ≤ C^2 * (3 * growth R) := by
  have hr' : 0 < R := by linarith
  apply (pow_le_pow_left₀ (norm_nonneg _) (hz t) 2).trans
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+|t|),
    show (1/100:ℝ)*(2:ℕ) = 2/100 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  calc
    _ ≤ growth (3*R) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = growth 3 * growth R := growth_mul (by norm_num) hr'.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (by norm_num) (by norm_num)) (growth_pos hr').le

lemma spec_pointwise {v R C : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) (hr : 1 ≤ R)
    (hc : 0 < C) (hz : ZetaBound C) (D N : ℕ) {t : ℝ} (ht : |t| ≤ 2*R)
    (h : v ≤ 2/R ∨ R ≤ |t|) :
    ‖spec (stretch D N v) t‖^2 ≤
      (27*C^2 * (growth R/R^2)) * ‖poly D N (2*t)‖^2 := by
  have hr₀ : 0 < R := by linarith
  have hk : ‖kernel v t‖ ≤ 3/R := by
    rcases h with hl | hl
    · exact (kernel_small hv t).trans (hl.trans
        (div_le_div_of_nonneg_right (by norm_num) hr₀.le))
    exact kernel_large hv hv' hr₀ hl
  rw [spec_stretch hv,norm_mul,mul_pow,norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hl := growth_pos hr₀
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hk 2) (zeta_local hc hz hr ht)
    (sq_nonneg _) (sq_nonneg _)).trans_eq
  ring

end SquareWindow
end
