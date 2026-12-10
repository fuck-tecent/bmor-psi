import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.WindowFourier

open KcWPM Finset MeasureTheory
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase arithmetic_floor coefficient)

namespace KcSqrtLogWindow

theorem truncated_floor (Q n : ℕ) (hQ : 1 ≤ Q) (he : Even n) :
    1/3 ≤ (KcNPS.Tr Q n).re := by
  classical
  let w := fun i : ℕ => if i ≤ Q then (1:ℝ) else 0
  have hf := arithmetic_floor (Q := Q) he w (by intro k; dsimp [w]; split_ifs <;> norm_num)
    (by intro i j _ hij; dsimp [w]; split_ifs <;> first | omega | norm_num)
    (by intro q hq; exact if_neg (by omega))
  rw [show w 1 = 1 from if_pos hQ] at hf
  unfold KcNPS.Tr
  rw [Complex.re_sum]
  refine hf.trans (le_of_eq (sum_congr rfl fun q hq => ?_))
  rw [show w q = 1 from if_pos (mem_Icc.mp hq).2, mul_one]

theorem model_floor (M n Q : ℕ) (W τ : ℝ)
    (hM : Even M) (hn : Even n) (hW : 16 ≤ W) (hWM : W+2 ≤ (M:ℝ)/2)
    (hsmall : |(n:ℝ)-M| ≤ W/16) (hQ : 1 ≤ Q) (hτ : 0 < τ) (hτ2 : τ ≤ 1/2)
    (htail : 128/τ ≤ W/8) (hsep : 2*τ*(Q:ℝ)^2 < 1) :
    11*W/32 ≤ (∫ x in (0:ℝ)..1, QmodΦ M W Q τ x ^ 2 * phase (-((n:ℝ)*x))).re := by
  have hf := truncated_floor Q n hQ hn
  have hv := convΦ_ge hM hW hWM hsmall
  have hi := int_VΦ_sq_close (n:=n) hM (by linarith : 1 ≤ W) hWM hτ hτ2
  let I := ∫ x in (-τ)..τ, VΦ M W x ^ 2 * phase (-((n:ℝ)*x))
  change ‖I - (convΦ M W n : ℂ)‖ ≤ _ at hi
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hi)).1
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have hmain : 33*W/32 ≤ I.re := by linarith
  rw [coef_QmodΦ_sq M Q n W τ hQ hτ hsep, KcNPS.singtrunc_Tr_eq, Complex.re_ofReal_mul]
  rw [KcNPS.singtrunc_Tr_eq, Complex.ofReal_re] at hf
  exact (show 11*W/32 = (1/3)*(33*W/32) by ring).le.trans
    (mul_le_mul hf hmain (by linarith) (by linarith))

end KcSqrtLogWindow
