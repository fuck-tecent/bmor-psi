import Mathlib
noncomputable section
namespace DeltaRankin
open Complex MeasureTheory
open scoped UpperHalfPlane Real

def Q (z : ℍ) (w : ℤ × ℤ) := ‖(w.1:ℂ)*z+w.2‖^2 / z.im
def theta (z : ℂ) (u : ℝ) := ∑' w : ℤ × ℤ,
      if w = (0,0) then (0 : ℝ) else
        Real.exp (-(Real.pi * u * ‖(w.1 : ℂ) * z + (w.2 : ℂ)‖^2 / z.im))

lemma qpos (z : ℍ) {w : ℤ × ℤ} (hw : w ≠ 0) : 0 < Q z w := by
  have hn : (w.1:ℂ)*z+w.2 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    have h1 : w.1 = 0 := hi.resolve_right z.im_pos.ne'
    simp [h1] at h
    exact hw (Prod.ext h1 h)
  unfold Q
  positivity

lemma qsum (z : ℍ) {t : ℝ} (ht : 1 < t) :
    Summable fun w => 1 / Q z w ^ t := by
  have h := (EisensteinSeries.summable_one_div_norm_rpow (k := 2*t) (by linarith)).mul_left
    (EisensteinSeries.r z ^ (-(2*t)))
  have h' := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  refine Summable.of_nonneg_of_le (fun w => by unfold Q; positivity) (fun w => ?_)
    (h'.mul_left (z.im ^ t))
  have hw := EisensteinSeries.summand_bound z (k := 2*t) (by linarith) ((finTwoArrowEquiv ℤ).symm w)
  simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hw ⊢
  rw [Q,Real.div_rpow (sq_nonneg _) z.im_pos.le,one_div, inv_div,div_eq_mul_inv,
    ← Real.rpow_natCast_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  norm_num
  exact mul_le_mul_of_nonneg_left hw (by positivity)

def gauss (z : ℍ) (u : ℝ) (w : ℤ × ℤ) := Real.exp (-π * Q z w * u)
lemma gsum (z : ℍ) {u : ℝ} (hu : 0 < u) : Summable (gauss z u) := by
  have h : Summable (fun w => if w = (0:ℤ × ℤ) then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  refine Summable.of_nonneg_of_le (fun w => (Real.exp_pos _).le) (fun w => ?_)
    (h.add ((qsum z (t := 2) (by norm_num)).mul_left (2 / (π*u)^2)))
  by_cases hw : w = 0
  · simp [hw, gauss, Q]
  have hp := qpos z hw
  simp only [if_neg hw, zero_add, gauss, Real.rpow_two]
  rw [show -π * Q z w * u = -(π*u*Q z w) by ring, Real.exp_neg]
  have he := Real.pow_div_factorial_le_exp (π*u*Q z w) (by positivity) 2
  norm_num [Nat.factorial] at he
  refine (inv_anti₀ (by positivity) he).trans_eq ?_
  field_simp

lemma full (z : ℍ) {u : ℝ} (hu : 0 < u) :
    (∑' w, (gauss z u w : ℂ)) = 1 + (theta z u : ℂ) := by
  rw [← ofReal_tsum, (gsum z hu).tsum_eq_add_tsum_ite 0, ofReal_add]
  rw [show gauss z u 0 = 1 by simp [gauss,Q], ofReal_one]
  apply congrArg (fun r : ℝ => (1:ℂ) + r)
  unfold theta
  apply tsum_congr
  intro w
  change (if w = (0,0) then 0 else gauss z u w) = _
  split_ifs
  · rfl
  unfold gauss Q
  rw [UpperHalfPlane.coe_im]
  congr 1
  ring

def phase (x y u : ℝ) (m n : ℤ) :=
  Complex.exp ((↑(-π * (u*y*(m:ℝ)^2 + y/u*(n:ℝ)^2)) : ℂ) + ↑(2*π*x*m*n)*I)

lemma intgauss {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a*(m:ℝ)^2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-a*(n:ℝ)^2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ha))
    apply Real.exp_le_exp.mpr
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
      (by linarith)
  simpa [summable_int_iff_summable_nat_and_neg] using And.intro h h

lemma phsum (z : ℍ) {u : ℝ} (hu : 0 < u) :
    Summable (Function.uncurry (phase z.re z.im u)) := by
  apply Summable.of_norm
  refine ((intgauss (a := π*(u*z.im)) (by positivity)).mul_of_nonneg
    (intgauss (a := π*(z.im/u)) (by positivity)) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)).congr fun w => ?_
  simp only [Function.uncurry, phase, norm_exp, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, ← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 1500000 in
lemma phrow (z : ℍ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    ∑' n, (gauss z u (m,n) : ℂ) =
      (1 / (Real.sqrt (u/z.im) : ℂ)) * ∑' n, phase z.re z.im u m n := by
  let a := u/z.im
  have ha : 0 < a := by unfold a; positivity
  let c := Complex.exp ((-π : ℂ) * a * (m:ℂ)^2 * ((z.re:ℂ)^2+(z.im:ℂ)^2))
  have h := Complex.tsum_exp_neg_quadratic (a := ↑a) (by simpa using ha)
    (-(a:ℂ)*m*z.re)
  rw [Real.sqrt_eq_rpow,ofReal_cpow ha.le]
  push_cast
  calc
    _ = c * ∑' n : ℤ, Complex.exp (-↑π * (a:ℂ) * n^2 + 2*π*(-(a:ℂ)*m*z.re)*n) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      unfold c gauss Q a
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, mul_re, intCast_re, intCast_im, add_im, mul_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im]
      push_cast
      congr 1
      ring
    _ = _ := by
      rw [h, mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n => ?_
      unfold c phase a
      rw [← Complex.exp_add]
      push_cast
      congr 1
      have h0 : (z.im:ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
      have h1 : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
      field_simp
      ring_nf
      simp [Complex.I_sq]
      <;> ring

lemma double (z : ℍ) (v : ℝ) (hv : 0 < v) :
      1 + (theta z v : ℂ) = (1 / (Real.sqrt (v/z.im) : ℂ)) *
        ∑' m, ∑' n, phase z.re z.im v m n := by
  refine (full z hv).symm.trans ?_
  have h : Summable (fun w => (gauss z v w : ℂ)) := Complex.summable_ofReal.mpr (gsum z hv)
  refine h.tsum_prod.trans ?_
  rw [← tsum_mul_left]
  exact tsum_congr (phrow z hv)

lemma phaseswap (z : ℍ) {u : ℝ} (hu : 0 < u) :
    (∑' m, ∑' n, phase z.re z.im u⁻¹ m n) = ∑' m, ∑' n, phase z.re z.im u m n := by
  refine Eq.trans ?_ (phsum z hu).tsum_comm
  refine tsum_congr fun m => tsum_congr fun n => ?_
  unfold phase
  rw [div_inv_eq_mul, inv_mul_eq_div]
  ring_nf

lemma rootinv (y u : ℝ) (hu : 0 < u) :
    1 / (Real.sqrt (u⁻¹/y):ℂ) = (u:ℂ)*(1 / ↑(Real.sqrt (u/y))) := by
  have hs : Real.sqrt (u/y) = u * Real.sqrt (u⁻¹/y) := by
    rw [show u/y = u^2*(u⁻¹/y) by field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le]
  have h : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [hs,ofReal_mul,one_div, one_div, mul_inv, ← mul_assoc,mul_inv_cancel₀ h,one_mul]

lemma inversion (z : ℍ) {u : ℝ} (hu : 0 < u) :
    1 + (theta z u⁻¹ : ℂ) = (u:ℂ) * (1 + (theta z u : ℂ)) := by
  exact (double z _ (inv_pos.mpr hu)).trans
    ((congrArg₂ (· * ·) (rootinv z.im u hu) (phaseswap z hu)).trans
      ((mul_assoc _ _ _).trans (congrArg ((u:ℂ) * ·) (double z u hu).symm)))
