import Mathlib

open Complex

namespace TruncatedExterior

theorem anchored_kernel_bound (a b t : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ‖(((a : ℂ) + (t : ℂ) * I)⁻¹ - ((b : ℂ) + (t : ℂ) * I)⁻¹)‖ ≤
      (b / a - 1) * b / (b ^ 2 + t ^ 2) := by
  let A : ℂ := (a : ℂ) + (t : ℂ) * I
  let B : ℂ := (b : ℂ) + (t : ℂ) * I
  have hb : 0 < b := ha.trans_le hab
  have hA : A ≠ 0 := by intro h; have := congrArg Complex.re h; simp [A] at this; linarith
  have hB : B ≠ 0 := by intro h; have := congrArg Complex.re h; simp [B] at this; linarith
  have eA : ‖A‖ ^ 2 = a ^ 2 + t ^ 2 := by rw [Complex.sq_norm,Complex.normSq_apply]; simp [A,pow_two]
  have eB : ‖B‖ ^ 2 = b ^ 2 + t ^ 2 := by rw [Complex.sq_norm,Complex.normSq_apply]; simp [B,pow_two]
  have e : A⁻¹ - B⁻¹ = ((b-a : ℝ) : ℂ) / (A * B) := by
    field_simp [hA,hB]; push_cast; dsimp [A,B]; ring
  have h : a * ‖B‖ ≤ b * ‖A‖ := by
    have e' : (a * ‖B‖)^2 ≤ (b * ‖A‖)^2 := by
      rw [mul_pow,mul_pow,eA,eB]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ (b-a)*(b+a) by positivity)]
    nlinarith [sq_nonneg (a*‖B‖-b*‖A‖),mul_nonneg hb.le (norm_nonneg A),
      sq_le_sq₀ (show 0 ≤ a*‖B‖ by positivity) (show 0 ≤ b*‖A‖ by positivity) |>.mp e']
  change ‖A⁻¹ - B⁻¹‖ ≤ _
  rw [e,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),← eB]
  have nA := norm_pos_iff.mpr hA
  have nB := norm_pos_iff.mpr hB
  field_simp [ha.ne',nA.ne',nB.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h)]
end TruncatedExterior

namespace TruncatedExterior

theorem restricted_kernel_sum (m : ℝ → ℕ) (keep : Set ℝ) [DecidablePred (· ∈ keep)]
    (a b y : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hs : Summable (fun t => (m t : ℝ) * b / (b^2 + (y-t)^2))) :
    ‖∑' t, if t ∈ keep then (m t : ℂ) *
      ((((a : ℂ) + ((y-t : ℝ) : ℂ) * I)⁻¹) -
       (((b : ℂ) + ((y-t : ℝ) : ℂ) * I)⁻¹)) else 0‖ ≤
      (b/a-1) * ∑' t, (m t : ℝ) * b / (b^2+(y-t)^2) := by
  let f (t : ℝ) := if t ∈ keep then (m t : ℂ) *
      ((((a : ℂ) + ((y-t : ℝ) : ℂ) * I)⁻¹) -
       (((b : ℂ) + ((y-t : ℝ) : ℂ) * I)⁻¹)) else 0
  let g (t : ℝ) := (m t : ℝ) * b / (b^2+(y-t)^2)
  have hc : 0 ≤ b/a-1 := by rw [le_sub_iff_add_le, zero_add, le_div_iff₀ ha, one_mul]; exact hab
  have hb := ha.trans_le hab
  have h (t : ℝ) : ‖f t‖ ≤ (b/a-1)*g t := by
    by_cases ht : t ∈ keep
    · simp only [f,if_pos ht,norm_mul,Complex.norm_natCast]
      convert mul_le_mul_of_nonneg_left (anchored_kernel_bound a b (y-t) ha hab)
        (Nat.cast_nonneg (m t) : (0:ℝ) ≤ m t) using 1 <;> dsimp [g] <;> ring
    · simp only [f,if_neg ht,norm_zero]
      dsimp [g]; positivity
  have hdom := hs.mul_left (b/a-1)
  have hn : Summable (fun t => ‖f t‖) :=
    Summable.of_nonneg_of_le (fun t => norm_nonneg (f t)) h hdom
  change ‖∑' t, f t‖ ≤ _
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum h hdom).trans_eq (tsum_mul_left))
end TruncatedExterior
