import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyDefs

/-! Cost of the quadratic mean in the central range. We estimate the
squared discrepancy directly so the product of the lengths need only
be bounded above by X. All logarithms below have positive arguments. -/

noncomputable section
open Real
namespace Dwork.Tau.Mean.Packet

variable {X Q U V W H e : ℝ}

private lemma pay (hx : 0 < X) (hq : 0 < Q) (hv : 0 < V) (hw : 0 < W)
    {t : ℝ} (ht : 0 < t)
    (h : 2 * log W - log Q + log V + e * log X + log t ≤ (2 - 20 * e) * log X) :
    (W / Q) ^ 2 * (Q * V) * X ^ e * t ≤ (X ^ (1 - 10 * e)) ^ 2 := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul, log_pow, log_div, log_rpow]
  push_cast
  linarith only [h]

lemma budget (hx : 1 ≤ X) (hq : 0 < Q) (hu : 0 < U) (hv : 0 < V)
    (hw : 0 < W) (hh : 0 < H) (he : 0 < e) (he' : e ≤ 1 / 1000000)
    (hQ : Q ≤ X ^ (9 / 17 - 1000 * e)) (huv : U ≤ V) (hp : U * V * W ≤ X)
    (hU : X ^ (7 / 34 : ℝ) ≤ U) (hW : X ^ (7 / 17 : ℝ) ≤ W)
    (hH : H ≤ Q / W * X ^ (5 * e)) :
    Q ≤ X ∧ H ≤ U ∧ Q ≤ U ^ 2 * V ∧
    (Q ≤ 256 * V → W / Q * (Q * (H * (V * U))) ≤ 256 * X ^ (1 - 10 * e)) ∧
    (W / Q) ^ 2 * (Q * V) * X ^ e * price Q V H U ≤ 5 * (X ^ (1 - 10 * e)) ^ 2 := by
  have hx0 : 0 < X := by positivity
  have lx := Real.log_nonneg hx
  have le₀ := mul_nonneg he.le lx
  have le₁ := mul_le_mul_of_nonneg_right he' lx
  have lq := Real.log_le_log hq hQ
  have lu := Real.log_le_log (by positivity) hU
  have lw := Real.log_le_log (by positivity) hW
  have lH := Real.log_le_log hh hH
  have lp := Real.log_le_log (by positivity) hp
  have luv := Real.log_le_log hu huv
  rw [log_rpow hx0] at lq lu lw
  rw [log_mul (by positivity) (by positivity), log_div hq.ne' hw.ne', log_rpow hx0] at lH
  rw [log_mul (by positivity) hw.ne', log_mul hu.ne' hv.ne'] at lp
  have lv : log V ≤ 13 / 34 * log X := by linarith only [lp, lu, lw]
  have lud : log U + log V ≤ 10 / 17 * log X := by linarith only [lp, lw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx
      (by linarith only [he] : 9 / 17 - 1000 * e ≤ 1)).trans_eq (Real.rpow_one X))
  · apply (Real.log_le_log_iff hh hu).mp
    linarith only [lH, lq, lw, lu, le₀, lx]
  · apply (Real.log_le_log_iff hq (by positivity)).mp
    rw [log_mul (by positivity) hv.ne', log_pow]
    push_cast
    linarith only [lq, lu, luv, le₀, lx]
  · intro hsmall
    have ls := Real.log_le_log hq hsmall
    rw [log_mul (by norm_num) hv.ne'] at ls
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [log_div, log_mul, log_rpow]
    linarith only [lp, ls, lv, lw, lH, le₁, lx]
  · have hB : 2 * log W - log Q + log V + e * log X +
        log (Real.sqrt (Q * V) * max (U ^ 2) Q * H * U) ≤ (2 - 20 * e) * log X := by
      rcases le_total Q (U ^ 2) with h | h
      · rw [max_eq_left h]
        simp (disch := positivity) only [log_mul, log_sqrt, log_pow]
        push_cast
        linarith only [lH, lq, lp, luv, lud, le₀]
      · rw [max_eq_right h]
        simp (disch := positivity) only [log_mul, log_sqrt]
        linarith only [lH, lq, lp, lv, le₀, lx]
    have hc (t : ℝ) : 5 * t = t + t + t + t + t := by ring
    rw [hc]
    unfold price
    rw [mul_add, mul_add, mul_add, mul_add]
    refine add_le_add (add_le_add (add_le_add (add_le_add
      (pay hx0 hq hv hw (by positivity) ?_)
      (pay hx0 hq hv hw (by positivity) hB))
      (pay hx0 hq hv hw (by positivity) ?_))
      (pay hx0 hq hv hw (by positivity) ?_))
      (pay hx0 hq hv hw (by positivity) ?_)
    · simp (disch := positivity) only [log_mul]
      linarith only [lH, lq, lp, lv, le₀, lx]
    · simp (disch := positivity) only [log_mul, log_pow]
      push_cast
      linarith only [lH, lq, lud, luv, le₀, lx]
    · simp (disch := positivity) only [log_mul, log_pow]
      push_cast
      linarith only [lH, lq, lud, luv, le₀, lx]
    · simp (disch := positivity) only [log_mul, log_pow, log_div]
      push_cast
      linarith only [lH, lq, lv, lw, lu, le₀, lx]

end Dwork.Tau.Mean.Packet
