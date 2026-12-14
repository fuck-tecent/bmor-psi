import Mathlib

/-! Real inequalities for the approximation on a rational arc. -/
namespace HLi

theorem arc_conditions {t q b : ℝ} (ht : 10000 ≤ t) (hq : 1 ≤ q)
    (hb : b ≤ 1 / ((t^512+1)*q)) : b ≤ 1/2 ∧ b ≤ 1/(2*q*t^16) := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have h2 : 2 * t ^ 16 ≤ t ^ 512 + 1 := by
    calc
      _ ≤ t * t ^ 16 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t ^ 17 := by ring
      _ ≤ t ^ 512 := pow_le_pow_right₀ ht1 (by decide)
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  have h : 2 * q * t ^ 16 ≤ (t ^ 512 + 1) * q := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 hq0.le
  have h' : 2 ≤ 2 * q * t ^ 16 := by
    calc
      _ = 2 * 1 * (1 : ℝ) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (one_le_pow₀ ht1) zero_le_one (by positivity)
  exact ⟨hb.trans (one_div_le_one_div_of_le (by norm_num) (h'.trans h)),
    hb.trans (one_div_le_one_div_of_le (by positivity) h)⟩

private lemma arc_log {t u : ℝ} (ht : 10000 ≤ t) (hu : 1 ≤ u) (h : u ≤ t ^ 2048) :
    0 ≤ Real.log u ∧ Real.log u ≤ t ^ 2 ∧ 1 + Real.log u ≤ t ^ 2 := by
  have ht0 : 0 ≤ t := by linarith
  have hlu := Real.log_le_log (zero_lt_one.trans_le hu) h
  rw [Real.log_pow] at hlu
  norm_num at hlu
  have h' : 1 + Real.log u ≤ t ^ 2 := by
    linarith only [hlu, Real.log_le_self ht0, ht,
      mul_nonneg ht0 (show 0 ≤ t - 2049 by linarith)]
  exact ⟨Real.log_nonneg hu, by linarith only [h'], h'⟩

private lemma arc_roots {t q b : ℝ} (ht : 10000 ≤ t) (hq : 1 ≤ q) (hq' : q ≤ t^512)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / ((t^512+1)*q)) :
    Real.sqrt (1 + t^1024*b) * Real.sqrt (q*t^1024) ≤ t^769 := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have h2 : 2 ≤ t ^ 2 := by nlinarith only [ht]
  have hsmall : b * q * t^512 ≤ 1 := by
    calc
      _ = b * (t^512 * q) := by ring
      _ ≤ b * ((t^512 + 1) * q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hq0.le) hb0
      _ ≤ 1 := (le_div_iff₀ (by positivity)).mp hb
  have hsum : (1 + t^1024*b) * q ≤ 2 * t^512 := by
    calc
      _ = q + b * q * t^512 * t^512 := by ring
      _ ≤ t^512 + 1 * t^512 :=
        (add_le_add hq' (mul_le_mul_of_nonneg_right hsmall (by positivity)))
      _ = _ := by ring
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity), ← mul_assoc]
  calc
    _ ≤ (2 * t^512) * t^1024 := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ (t^2 * t^512) * t^1024 := by gcongr
    _ = _ := by ring

private lemma arc_remainder {t q C : ℝ} (ht : 10000 ≤ t) (hq : 1 ≤ q)
    (hq' : q ≤ t^512) (hC : 0 < C) (hCt : C ≤ t) :
    C * (3*(1+Real.log (t^16))^2) * (t^16 / q + (t^16+q)*(1+Real.log q)) ≤ t^1012 := by
  have ht0 : 0 < t := hC.trans_le hCt
  have ht1 : 1 ≤ t := by linarith
  have h3 : 3 ≤ t := by linarith
  have h16 : t ^ 16 ≤ t ^ 512 := pow_le_pow_right₀ ht1 (by decide)
  have hq0 : 0 < q := by linarith
  obtain ⟨hl0, _, hl⟩ := arc_log ht (one_le_pow₀ ht1 : 1 ≤ t ^ 16)
    (pow_le_pow_right₀ ht1 (by decide))
  obtain ⟨hqlog0, _, hqlog⟩ := arc_log ht hq (hq'.trans (pow_le_pow_right₀ ht1 (by decide)))
  have hplain : t ^ 16 / q ≤ t ^ 512 := (div_le_self (by positivity) hq).trans h16
  have hsum : t^16 / q + (t^16+q)*(1+Real.log q) ≤ t^515 := by
    calc
      _ ≤ t^512 + (t^512 + t^512) * t^2 := by gcongr
      _ ≤ 3 * t^512 * t^2 := by
        linarith only [mul_le_mul_of_nonneg_left
          (one_le_pow₀ ht1 : 1 ≤ t^2) (show 0 ≤ t^512 by positivity)]
      _ ≤ t * t^512 * t^2 := by gcongr
      _ = t^515 := by ring
  calc
    _ ≤ t * (t * (t^2)^2) * t^515 := by gcongr
    _ = t^521 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)

theorem arc_budget {t q b K C : ℝ} (ht : 10000 ≤ t) (hq : 1 ≤ q) (hq' : q ≤ t^512)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / ((t^512+1)*q)) (hK : 0 < K) (hKt : K ≤ t)
    (hC : 0 < C) (hCt : C ≤ t) :
    2*Real.sqrt (t^1024)*Real.log (t^1024) +
    K * Real.sqrt (1 + t^1024*b) * Real.sqrt (q*t^1024) * Real.log (2*q*t^1024)^2 +
    2*t^1012 + C * (3*(1+Real.log (t^16))^2) * (t^16 / q + (t^16+q)*(1+Real.log q)) ≤
      t^1018 := by
  have ht0 : 0 < t := hK.trans_le hKt
  have ht1 : 1 ≤ t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hq0 : 0 < q := by linarith
  have hA : 2 * Real.sqrt (t^1024) * Real.log (t^1024) ≤ t^1012 := by
    obtain ⟨hl0, hl, _⟩ := arc_log ht (one_le_pow₀ ht1 : 1 ≤ t ^ 1024)
      (pow_le_pow_right₀ ht1 (by decide))
    have hs : Real.sqrt (t^1024) ≤ t^512 :=
      (Real.sqrt_le_left (by positivity)).mpr (by ring_nf; exact le_rfl)
    calc
      _ ≤ t * t^512 * t^2 := by gcongr
      _ = t^515 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)
  have hB : K * Real.sqrt (1 + t^1024*b) * Real.sqrt (q*t^1024) *
      Real.log (2*q*t^1024)^2 ≤ t^1012 := by
    have hu : 1 ≤ 2 * q * t^1024 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hq) (one_le_pow₀ ht1)
    have hu' : 2 * q * t^1024 ≤ t^2048 := by
      calc
        _ ≤ t * t^512 * t^1024 := by gcongr
        _ = t^1537 := by ring
        _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)
    obtain ⟨hl0, hl, _⟩ := arc_log ht hu hu'
    have hs := arc_roots ht hq hq' hb0 hb
    rw [mul_assoc K]
    calc
      _ ≤ t * t^769 * (t^2)^2 := by gcongr
      _ = t^774 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)
  have hD := arc_remainder ht hq hq' hC hCt
  calc
    _ ≤ t^1012 + t^1012 + 2 * t^1012 + t^1012 := by gcongr
    _ = 5 * t^1012 := by ring
    _ ≤ t * t^1012 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t^1013 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht1 (by decide)

end HLi
