import Mathlib

theorem Conjectures.Goldbach.SynthB48SiegelRepulsionGoldbachMainTermSurvival : (letI := Classical.propDecidable;
∀ (p1 q2 Q : ℕ) (beta1 beta2 c0 c_L X E_siegel : ℝ),
  Nat.Prime p1 → 3 ≤ p1 → 3 ≤ q2 → p1 ≤ Q → q2 ≤ Q →
  (1 : ℝ) / 2 < beta1 → beta1 < 1 → (1 : ℝ) / 2 < beta2 → beta2 < 1 →
  0 < c0 → 0 < c_L → 1 ≤ X →
  (9 / (2 * c0) < (p1 : ℝ)) →
  (|E_siegel| ≤ ((p1 : ℝ) / ((Nat.totient p1 : ℝ) ^ 2)) * X ^ beta1) →
  (c_L / Real.log ((p1 : ℝ) * (q2 : ℝ)) ≤ max (1 - beta1) (1 - beta2)) →
  (1 - beta1 < c_L / (2 * Real.log ((p1 : ℝ) * (q2 : ℝ)))) →
  (|E_siegel| < (c0 / 2) * X) ∧
  ((c0 / 2) * X < c0 * X - |E_siegel|) ∧
  (c_L / (2 * Real.log (Q : ℝ)) ≤ 1 - beta2)) := by
  intro p q Q b d c k X E hprime hp hq hpQ hqQ hb hb' hd hd' hc hk hX hlarge hE hm hh
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hposp : 0 < (p:ℝ) := by linarith
  have hr : (p:ℝ) / ((p:ℝ)-1)^2 ≤ 9/(4*(p:ℝ)) := (div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 5*(p:ℝ)-3 by linarith)])
  have hh' := (div_lt_iff₀ (show 0 < 2*c by positivity)).1 hlarge
  have hsmall : 9/(4*(p:ℝ)) < c/2 := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hpow : X^b ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le hX hb'.le
  rw [Nat.totient_prime hprime, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hE
  have hmain : |E| < c/2*X := lt_of_le_of_lt (hE.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (mul_lt_mul_of_pos_right (hr.trans_lt hsmall) (by linarith))
  refine ⟨hmain, by linarith, ?_⟩
  have hlog : 0 < Real.log ((p:ℝ)*q) := Real.log_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')])
  have heq : k/(2*Real.log ((p:ℝ)*q)) = (k/Real.log ((p:ℝ)*q))/2 := by ring
  rw [heq] at hh
  have hk' := div_pos hk hlog
  have hlast := (le_max_iff.mp hm).resolve_left (by linarith)
  refine le_trans ?_ hlast
  apply div_le_div_of_nonneg_left hk.le hlog
  rw [Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_le_log hposp (show (p:ℝ) ≤ Q by exact_mod_cast hpQ)
  have h2 := Real.log_le_log (show 0 < (q:ℝ) by linarith) (show (q:ℝ) ≤ Q by exact_mod_cast hqQ)
  linarith
