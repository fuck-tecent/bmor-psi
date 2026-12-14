import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceStep
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Fourier

/-! Control of the Fourier coefficients of the weighted midpoint count. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q] {w : ZMod q → ℝ} {σ : ℝ}

namespace Walk

private theorem real_test (hw : ∀ x, 0 ≤ w x) (hσ : 0 ≤ σ) (ht : traceSix w ≤ σ^6)
    (u : ZMod q → ℝ) (hu : ∀ x, |u x| ≤ w x) :
    (𝔼 x, w x * |𝔼 y, edge w x y * u y|) ≤ density w * σ := by
  let v := fun x => u x / w x
  have hv (x : ZMod q) : |v x| ≤ 1 := by
    by_cases hx : w x = 0
    · simp [v, hx]
    rw [show v x = u x / w x from rfl, abs_div, abs_of_nonneg (hw x)]
    exact (div_le_one (lt_of_le_of_ne (hw x) (Ne.symm hx))).mpr (hu x)
  have he (x y : ZMod q) : w y * edge w x y * v y = edge w x y * u y := by
    by_cases hy : w y = 0
    · have hz := abs_nonpos_iff.mp ((hu y).trans_eq hy)
      rw [hy, hz, zero_mul, zero_mul, mul_zero]
    rw [mul_comm (w y), mul_assoc]
    unfold v
    rw [mul_div_cancel₀ _ hy]
  simpa only [step, he] using abs_step_bound hw hσ ht v hv

theorem complex_test (hw : ∀ x, 0 ≤ w x) (hσ : 0 ≤ σ) (ht : traceSix w ≤ σ^6)
    (f : ZMod q → ℂ) (hf : ∀ x, ‖f x‖ ≤ w x) :
    ‖𝔼 x, 𝔼 y, f x * ((edge w x y : ℂ) * f y)‖ ≤ density w * σ + density w * σ := by
  have hr := real_test hw hσ ht (fun x => (f x).re) fun x =>
    (Complex.abs_re_le_norm _).trans (hf x)
  have hi := real_test hw hσ ht (fun x => (f x).im) fun x =>
    (Complex.abs_im_le_norm _).trans (hf x)
  refine le_trans (RCLike.norm_expect_le (K := ℂ)) (le_trans ?_ (add_le_add hr hi))
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [← mul_expect, norm_mul, ← mul_add]
  refine mul_le_mul (hf x) ?_ (norm_nonneg _) (hw x)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.re_expect, Complex.im_expect, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact le_rfl

private theorem phase_mid (hp : q.Prime) (hq : 2 < q) (α x y : ZMod q) :
    phase (2*α) (mid x y) = phase α x * phase α y := by
  rw [← phase_add, phase, phase, mul_comm (2 : ZMod q), mul_assoc, two_mul_mid hp hq]

theorem hat_eq (hp : q.Prime) (hq : 2 < q) (w F : ZMod q → ℝ) (α : ZMod q) :
    hat (fun z => Δ w z * P F z) (2*α) =
      𝔼 x, 𝔼 y, ((F x : ℂ) * phase α x) * ((edge w x y : ℂ) * ((F y : ℂ) * phase α y)) := by
  rw [← expect_pair_add_sub hp hq]
  simp only [hat, P, Complex.ofReal_mul, Complex.ofReal_expect, mul_expect, expect_mul]
  refine expect_congr rfl fun z _ => expect_congr rfl fun d _ => ?_
  have h := phase_mid hp hq α (z+d) (z-d)
  rw [mid_add_sub hp hq] at h
  rw [edge, mid_add_sub hp hq, h]
  ac_rfl

end Walk

theorem norm_hat_Δ_P_le (hp : q.Prime) (hq : 2 < q) {w F : ZMod q → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hF : ∀ x, 0 ≤ F x) (hFw : ∀ x, F x ≤ w x)
    (hw : density w ≤ 2) (ht : traceSix w ≤ σ^6) (ξ : ZMod q) :
    ‖hat (fun z => Δ w z * P F z) ξ‖ ≤ 4*σ := by
  obtain ⟨α, hα⟩ := (double_bijective hp hq).surjective ξ
  rw [← hα, Walk.hat_eq hp hq]
  have hk (x : ZMod q) : ‖(F x : ℂ) * phase α x‖ ≤ w x := by
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hF x)]
    exact hFw x
  refine (Walk.complex_test (fun x => (hF x).trans (hFw x)) hσ ht _ hk).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hw hσ]

end ShortAP
