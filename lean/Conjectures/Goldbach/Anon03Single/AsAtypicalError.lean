import Conjectures.Goldbach.Anon03Single.AsDefs

namespace ASingle.Atypical
open Finset Filter

private lemma error_sum_exp {r M : ℕ} {x : ℝ} (hx : 0 ≤ x) (hM : (M:ℝ) ≤ Real.exp x) :
    (∑ m ∈ range (2*r+1), (M:ℝ)^m) ≤ Real.exp (((2*r:ℕ):ℝ) * (1+x)) := by
  calc
    _ ≤ ∑ _m ∈ range (2*r+1), Real.exp x ^ (2*r) := by
      refine sum_le_sum fun m hm => ?_
      exact (pow_le_pow_left₀ (by positivity) hM m).trans
        (pow_le_pow_right₀ (Real.one_le_exp hx) (Nat.lt_succ_iff.mp (mem_range.mp hm)))
    _ = (((2*r:ℕ):ℝ)+1) * Real.exp x ^ (2*r) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ Real.exp ((2*r:ℕ):ℝ) * Real.exp x ^ (2*r) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, mul_add, mul_one]

/- The logarithm of the error with the extra factor L^C is at most
   (44+C) * log L * L^α. Since α < 1, this is eventually at most L. -/
private lemma error_growth {α C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ, (r:ℝ) ≤ 10*Real.log L + 1 →
      Real.exp (((2*r:ℕ):ℝ)*(1+L^α)) * L^C ≤ Real.exp L := by
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hα1)).bound
    (show (0:ℝ) < 1/(44+C) by positivity)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with L hl hlog hL
  intro r hr
  have hpos := zero_lt_one.trans_le hL
  have hx := Real.one_le_rpow hL hα.le
  have hlog0 := zero_le_one.trans hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (Real.rpow_nonneg hpos.le (1-α))] at hl
  have hl' : (44+C)*Real.log L ≤ L^(1-α) := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < 44+C)]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hl
  have hr' : ((2*r:ℕ):ℝ) ≤ 22*Real.log L := by
    push_cast
    linarith only [hr,hlog]
  have h1 : ((2*r:ℕ):ℝ)*(1+L^α) ≤ 22*Real.log L * (2*L^α) :=
    mul_le_mul hr' (by linarith only [hx]) (by positivity) (by positivity)
  have h2 : Real.log L * C ≤ Real.log L * C * L^α :=
    le_mul_of_one_le_right (by positivity) hx
  rw [Real.rpow_def_of_pos hpos C, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ (44+C)*Real.log L * L^α := by linarith only [h1,h2]
    _ ≤ L^(1-α) * L^α := mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = L := by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]

theorem ap_error {ε B D : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hD : 0 < D) :
    ∀ᶠ H : ℕ in atTop, ∀ q T r M : ℕ, 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B →
      (H:ℝ)/(Real.log H)^D ≤ T → (r:ℝ) ≤ 10*Real.log (Real.log H)+1 →
      (M:ℝ) ≤ Real.exp ((Real.log H)^((1:ℝ)/2-ε/8)) →
      (∑ m ∈ range (2*r+1), (M:ℝ)^m) ≤ (T:ℝ)/q/(Real.log H) := by
  let α : ℝ := 1/2 - ε/8
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := error_growth (show 0 < α by unfold α; linarith only [he1])
    (show α < 1 by unfold α; linarith only [he]) (show 0 < D+B+1 by positivity)
  filter_upwards [hlim.eventually hg, eventually_gt_atTop 1] with H hH h1
  intro q T r M hq hq' hT hr hM
  have hpos : 1 < (H:ℝ) := by exact_mod_cast h1
  have hL := Real.log_pos hpos
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs := (mul_le_mul_of_nonneg_right
    (error_sum_exp (Real.rpow_nonneg hL.le α) hM)
    (Real.rpow_nonneg hL.le (D+B+1))).trans (hH r hr)
  dsimp only [Function.comp_apply] at hs
  rw [Real.exp_log (by linarith only [hpos]), Real.rpow_add hL,
    Real.rpow_add hL, Real.rpow_one] at hs
  rw [le_div_iff₀ hL, le_div_iff₀ hq0]
  refine le_trans ?_ hT
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  calc
    _ ≤ (∑ m ∈ range (2*r+1), (M:ℝ)^m) * Real.log H * (Real.log H)^B * (Real.log H)^D := by
      gcongr
    _ ≤ _ := by linarith only [hs]

end ASingle.Atypical
