import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs

/-! Energy on one residue class. A quadratic majorant absorbs the variance of the
comparison weight before applying the cyclic Parseval identity. -/

noncomputable section
open Finset GBLin.Fiber
open scoped BigOperators
namespace Five.Line

private theorem comparison {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ 3.501 * y) :
    0.9999 * x^2 ≤ 3.501 * x + 40000 * (y^2 - 2*y + 1) := by
  linarith only [mul_le_mul_of_nonneg_right hy hx,
    sq_nonneg (x - 17505 * (y-1)), sq_nonneg (y-1)]

theorem energy {T : ℕ} [NeZero T] (f F : ZMod T → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hff : ∀ t, f t ≤ 3.501 * F t)
    (hm : |(𝔼 t, f t)-1| ≤ 0.000001)
    (hF : 1 - 10^(-12:ℤ) ≤ 𝔼 t, F t)
    (hF2 : (𝔼 t, F t ^ 2) ≤ 1 + 10^(-12:ℤ)) :
    (∑ j ∈ univ.erase (0:ZMod T), amp f j ^ 2) ≤ 2.502 := by
  have hmajor : (𝔼 t, 0.9999 * (f t)^2) ≤
      𝔼 t, (3.501 * f t + 40000 * ((F t)^2 - 2*F t + 1)) :=
    expect_le_expect fun t _ => comparison (hf t) (hff t)
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const] at hmajor
  have hE : (𝔼 t, (f t)^2) = ∑ j, amp f j ^ 2 := by
    simpa only [amp, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      parseval (fun t => (f t:ℂ))
  have h0 : amp f 0 ^ 2 = (𝔼 t, f t)^2 := by
    simp [amp, coef, phase_char, ← Complex.ofReal_expect, Real.norm_eq_abs]
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod T)), h0] at hE
  norm_num at hF hF2
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  linarith only [hl,hu,hF,hF2,hE,hmajor,sq_nonneg ((𝔼 t, f t) - 1)]

theorem line_diagonal (M T s : ℕ) [NeZero T] (h : 0 < s) (hl : s < M)
    (F : ℤ → ℝ) (v : ZMod T) :
    (∑ t : ZMod T, (F ((s:ℤ)+M*(t+v).val))^2) ≤
      ∑ n ∈ Icc 1 (M*T), if (n:ZMod M)=s then F n ^2 else 0 := by
  let j (t : ZMod T) := s + M * (t+v).val
  let W (n : ℕ) := if (n:ZMod M)=s then F n ^2 else 0
  have hi : Function.Injective j := by
    intro t u htu
    apply add_right_cancel (b := v)
    exact ZMod.val_injective T (Nat.eq_of_mul_eq_mul_left (h.trans hl) (Nat.add_left_cancel htu))
  have hs : univ.image j ⊆ Icc 1 (M*T) := by
    intro n hn
    obtain ⟨t,_,rfl⟩ := mem_image.mp hn
    have htv := Nat.mul_le_mul_left M (show (t+v).val+1 ≤ T from ZMod.val_lt _)
    rw [Nat.mul_add, mul_one] at htv
    exact mem_Icc.mpr (by unfold j; omega)
  calc
    _ = ∑ n ∈ univ.image j, W n := by
      rw [sum_image hi.injOn]
      refine sum_congr rfl fun t _ => ?_
      have he : (j t : ZMod M) = s := by
        unfold j
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      rw [show W (j t) = F (j t) ^ 2 from ite_eq_left he]
      unfold j
      push_cast
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun n _ _ => by
      unfold W
      split <;> positivity

end Five.Line
