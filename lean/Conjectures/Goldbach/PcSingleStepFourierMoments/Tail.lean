import Conjectures.Goldbach.PcSingleStepFourierMoments.Direct
import Conjectures.Goldbach.PcSingleStepFourierMoments.NearCalc

open Finset Real
noncomputable section
namespace PCMom

def C (q : ℝ) := 7/(8*q)
def cap (q : ℝ) := q^7/8
def loss (q x : ℝ) := P x - C q*x^2
theorem capNN {q : ℝ} (hq : 0 ≤ q) : 0 ≤ cap q := by unfold cap; positivity
theorem Cpos {q : ℝ} (hq : 0 < q) : 0 < C q := by unfold C; positivity
theorem loss_cap {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) : loss q x ≤ cap q :=
  sub_le_iff_le_add.mpr (young hx hq)

theorem loss_sqrt {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    loss q x ≤ 2*q/7*(x*√x) := by
  let z := x ^ (1/4:ℝ)
  have he : z^4 = x := by
    unfold z
    rw [← rpow_mul_natCast hx]
    norm_num
  have he' : z^7 = P x := by
    unfold z P
    rw [← rpow_mul_natCast hx]
    norm_num
  have hs : √x = z^2 := by
    rw [sqrt_eq_rpow]
    unfold z
    rw [← rpow_mul_natCast hx]
    norm_num
  rw [loss,← he',hs,← he,C]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (z^3)) (sq_nonneg (7*z-4*q))]

def fade (d : ℕ) (q x : ℝ) := (d:ℝ)*q/4000 / (x*√x)

theorem loss_fade {q x z L : ℝ} {d : ℕ} (hq : 0 < q) (hx : 0 ≤ x)
    (hz : 0 < z) (h : x*z ≤ L) (hd : L^3 ≤ (7*(d:ℝ)/8000)^2) :
    loss q x ≤ fade d q z := by
  have ht : (x*z)*√(x*z) ≤ 7*(d:ℝ)/8000 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine le_trans ?_ hd
    rw [← pow_succ]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [sqrt_mul hx] at ht
  refine (loss_sqrt hq hx).trans ?_
  rw [fade,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht hq.le]

theorem step_sqrt {x : ℝ} (hx : 1 < x) :
    1/(x*√x) ≤ 2*(1/√(x-1)-1/√x) := by
  have h0 : 0 < x-1 := by linarith
  have hp : 0 < x := by linarith
  have ha : 0 < √(x-1) := by positivity
  have hb : 0 < √x := by positivity
  have h : (√x-√(x-1))*(√x+√(x-1)) = 1 := by
    nlinarith only [sq_sqrt hp.le,sq_sqrt h0.le]
  have hu : √(x-1) ≤ √x := sqrt_le_sqrt (by linarith)
  have h1 : √(x-1)*(√x+√(x-1)) ≤ 2*x := by
    nlinarith only [sq_sqrt hp.le,mul_le_mul_of_nonneg_right hu hb.le,
      mul_le_mul_of_nonneg_left hu ha.le]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < √x+√(x-1) by positivity)
  linarith only [h1,congrArg (fun y => 2*x*y) h]


theorem fade_step {q x y : ℝ} (d : ℕ) (hq : 0 < q) (hx : 1 < x) (hy : x ≤ y) :
    fade d q y ≤ (d:ℝ)*q/2000*(1/√(x-1)-1/√x) := by
  have h0 : 0 < x := by linarith
  have hm : 1/(y*√y) ≤ 1/(x*√x) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul hy (sqrt_le_sqrt hy) (by positivity)
      (h0.le.trans hy))
  have ht := mul_le_mul_of_nonneg_left (hm.trans (step_sqrt hx))
    (show 0 ≤ (d:ℝ)*q/4000 by positivity)
  rw [fade]
  convert! ht using 1 <;> ring

end PCMom
