import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Bridge
noncomputable section
namespace KcShift95.Major
set_option maxHeartbeats 1000000 in
lemma perron_factor (x : ℝ) (hx : 2 ≤ x) (hL : 1 ≤ Real.log x) :
    1+Real.log (max 1 (x^((5:ℝ)/2)*Real.log (2*x+1))) ≤ 6*Real.log x := by
  have hl : Real.log (2*x+1) ≤ 2*x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2*x+1)
    linarith
  have hH : x^((5:ℝ)/2) ≤ x^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hm : max 1 (x^((5:ℝ)/2)*Real.log (2*x+1)) ≤ x^5 := by
    apply max_le (one_le_pow₀ (by linarith))
    calc _ ≤ x^3*(2*x) := mul_le_mul hH hl (Real.log_nonneg (by linarith)) (by positivity)
      _ ≤ x^3*(x*x) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = x^5 := by ring
  have he := Real.log_le_log (by positivity) hm
  rw [Real.log_pow] at he
  norm_num at he
  linarith
set_option maxHeartbeats 1000000 in
lemma perron_arith {x L H P M C₀ Ca D E E₀ : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ L) (hH : x^2 ≤ H) (hP0 : 1 ≤ P) (hP : P ≤ 6*L)
    (hM : 0 ≤ M) (hC : 0 ≤ C₀) (hCa : 0 ≤ Ca)
    (hE : E+2 ≤ E₀) (hsmall : 56*Ca*L^(D+E+1) ≤ x) :
    P*(P*(64*(C₀*M*L^(-E₀)))+(Ca*M*L^D)*(8*x/H))+(Ca*M*L^D)*(8*x/H) ≤
      (2304*C₀+1)*M*L^(-E) := by
  have hLp : 0 < L := by linarith
  have hxp : 0 < x := by linarith
  have hHp : 0 < H := lt_of_lt_of_le (sq_pos_of_pos hxp) hH
  have hp2 : P*P ≤ 36*L^2 := by nlinarith
  have hmain : P*P*(64*(C₀*M*L^(-E₀))) ≤ 2304*C₀*M*L^(-E) := by
    have hr : L^2*L^(-E₀) ≤ L^(-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
    calc _ ≤ 36*L^2*(64*(C₀*M*L^(-E₀))) := mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = 2304*C₀*M*(L^2*L^(-E₀)) := by ring
      _ ≤ 2304*C₀*M*L^(-E) := mul_le_mul_of_nonneg_left hr (by positivity)
  have hxH : x/H ≤ 1/x := by
    rw [div_le_div_iff₀ hHp hxp]
    nlinarith
  have hsm : 56*Ca*L^(D+1)/x ≤ L^(-E) := by
    have hmul := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hLp.le (-E))
    have he : L^(D+E+1)*L^(-E) = L^(D+1) := by
      rw [← Real.rpow_add hLp]; congr 1; ring
    have hmul' : 56*Ca*L^(D+1) ≤ x*L^(-E) := by
      calc _ = (56*Ca*L^(D+E+1))*L^(-E) := by rw [show (56*Ca*L^(D+E+1))*L^(-E) = 56*Ca*(L^(D+E+1)*L^(-E)) by ring, he]
        _ ≤ _ := hmul
    exact (div_le_iff₀ hxp).mpr (by nlinarith [hmul'])
  have herr : (P+1)*((Ca*M*L^D)*(8*x/H)) ≤ M*L^(-E) := by
    calc _ ≤ (7*L)*((Ca*M*L^D)*(8*(1/x))) := by
          apply mul_le_mul (by linarith)
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            convert mul_le_mul_of_nonneg_left hxH (show (0:ℝ)≤8 by norm_num) using 1 <;> ring
          · positivity
          · positivity
      _ = M*(56*Ca*L^(D+1)/x) := by
          rw [Real.rpow_add hLp,Real.rpow_one]
          ring
      _ ≤ M*L^(-E) := mul_le_mul_of_nonneg_left hsm hM
  calc _ = P*P*(64*(C₀*M*L^(-E₀)))+(P+1)*((Ca*M*L^D)*(8*x/H)) := by ring
    _ ≤ 2304*C₀*M*L^(-E)+M*L^(-E) := add_le_add hmain herr
    _ = _ := by ring
end KcShift95.Major
