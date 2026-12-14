import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

open Filter

namespace TwinSwitch.Disp

theorem eventually_cutoff_rough (C : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ ⌊(Real.log x)^C⌋₊ ∧ ⌊(Real.log x)^C⌋₊ < dispW x u ∧
      (⌊(Real.log x)^C⌋₊:ℝ) ≤ (Real.log x)^C := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le 2 C 0 hu] with x hx hl h
  have hx0 := zero_lt_one.trans hx
  have hc : 1 ≤ (Real.log x)^C := one_le_pow₀ hl
  have hf := Nat.floor_le (show 0 ≤ (Real.log x)^C by positivity)
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hc),?_,hf⟩
  rw [Real.rpow_natCast, neg_zero, Real.rpow_zero, Real.rpow_neg hx0.le,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at h
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith only [hc,hf,h]

/-- Absorb logarithmic and low-conductor factors into an arbitrary
logarithmic saving while retaining a fixed power of x as input. -/
theorem eventually_normalize_block_error (C J A : ℕ) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      K*(1+Real.log x)^J*(⌊(Real.log x)^C⌋₊:ℝ)^J*x^(-δ) ≤ 1/(Real.log x)^A := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_power_log_le (|K| *2^J) (↑(J+C*J:ℕ)) A hδ] with x hx hl h
  have h₁ : 1 + Real.log x ≤ 2*Real.log x := by linarith only [hl]
  have h₂ := Nat.floor_le (show 0 ≤ (Real.log x)^C by positivity)
  have h₃ := le_abs_self K
  rw [Real.rpow_natCast, Real.rpow_neg (by positivity : 0 ≤ Real.log x), Real.rpow_natCast] at h
  calc
    _ ≤ |K| *(2*Real.log x)^J*((Real.log x)^C)^J*x^(-δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h₂ J) (by positivity) (by positivity)
      exact mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) h₁ J) (by positivity) (by positivity)
    _ = |K| *2^J*(Real.log x)^(J+C*J)*x^(-δ) := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by simpa only [one_div] using h

lemma ScaleBounds.q_log {x margin Y : ℝ} {M N Q R S : ℕ}
    (sc : ScaleBounds x margin Y M N Q R S) (hl : 1 ≤ Real.log x) :
    1 + Real.log (2*(Q:ℝ)) ≤ 3*Real.log x := by
  have hQ := sc.eTwo.hq
  have hq : 2*(Q:ℝ) ≤ x :=
    (show 2*(Q:ℝ) ≤ N by exact_mod_cast (show 2*Q ≤ N by have := sc.q_lt; omega)).trans
      sc.eTwo.hnhi
  linarith only [hl,Real.log_le_log (by positivity) hq]

end TwinSwitch.Disp
