import Mathlib

namespace ChenP3Mass

noncomputable section

theorem bin_cutoff {X q a T : ℝ} (hX : 0 < X) (hq : 0 < q) (ha : a < 1)
    (hp : X^a ≤ q) (hT : 0 ≤ T) (hTX : T ≤ X/q) :
    T ^ (1 / (3*(1-a))) ≤ X ^ (1/3 : ℝ) := by
  have hae : 0 < 1-a := sub_pos.mpr ha
  have hbound : X/q ≤ X^(1-a) := by
    rw [Real.rpow_sub hX, Real.rpow_one]
    exact div_le_div_of_nonneg_left hX.le (Real.rpow_pos_of_pos hX a) hp
  have h := Real.rpow_le_rpow hT (hTX.trans hbound)
    (by positivity : 0 ≤ (1/(3*(1-a)) : ℝ))
  rw [← Real.rpow_mul hX.le, show (1-a)*(1/(3*(1-a))) = 1/3 by
    field_simp [ne_of_gt hae] <;> ring] at h
  exact h

theorem bin_log_factor {a : ℝ} (ha : a < 1) :
    Real.log ((1 - 1/(3*(1-a)))/(1/(3*(1-a)))) = Real.log (2-3*a) := by
  congr 1
  field_simp [sub_ne_zero.mpr (ne_of_gt ha)]
  <;> ring

theorem quotient_log_upper {X q b : ℝ} (hX : 1 < X) (hq : 0 < q) (hb : b < 1)
    (hqb : q ≤ X^b) {T : ℝ} (hT : 3 ≤ T) (hTX : T ≤ X/q) :
    T/Real.log T ≤ ((X/Real.log X)/q)/(1-b) := by
  have hTpos : 0 < T := by linarith
  have hTp : 0 < Real.log T := Real.log_pos (by linarith)
  have hYp : 0 < Real.log (X/q) := Real.log_pos (by linarith)
  have hE : Real.exp 1 ≤ T := Real.exp_one_lt_three.le.trans hT
  have hanti := Real.log_div_self_antitoneOn hE (hE.trans hTX) hTX
  have hmono : T/Real.log T ≤ (X/q)/Real.log (X/q) := by
    have ht := (one_div_le_one_div_of_le (div_pos hYp (div_pos (by linarith) hq)) hanti)
    simpa only [one_div, inv_div] using ht
  have hXL : 0 < Real.log X := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have hqb' := Real.log_le_log hq hqb
  rw [Real.log_rpow hX0] at hqb'
  have hYlo : (1-b)*Real.log X ≤ Real.log (X/q) := by
    rw [Real.log_div hX0.ne' hq.ne']
    linarith
  calc T / Real.log T ≤ (X/q)/Real.log (X/q) := hmono
       _ ≤ (X/q)/((1-b)*Real.log X) := div_le_div_of_nonneg_left
              (div_nonneg hX0.le hq.le) (mul_pos (sub_pos.mpr hb) hXL) hYlo
       _ = _ := by field_simp

open Filter in
theorem quotient_large_on_bin {b : ℝ} (hb : b < 1) (T₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (X : ℝ)^b → T₀ ≤ X/q := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (T₀ : ℝ), eventually_ge_atTop (1 : ℕ)] with X hlarge hX q hq hqb
  apply (Nat.le_div_iff_mul_le hq).mpr
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast hX
  have h := mul_le_mul hlarge hqb (Nat.cast_nonneg q) (Real.rpow_nonneg hX0.le _)
  change (T₀ : ℝ) * q ≤ (X : ℝ)^(1-b) * (X : ℝ)^b at h
  rw [← Real.rpow_add hX0, sub_add_cancel, Real.rpow_one] at h
  exact_mod_cast h

end

end ChenP3Mass
