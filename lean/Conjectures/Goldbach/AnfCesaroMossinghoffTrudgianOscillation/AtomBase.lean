import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedSqrt
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxPowers

/-!
# Input estimates for a single critical-line power

The scaled angle is computed with one natural-number multiply and shift.
The ordinate itself is exact at the chosen precision. The only two errors
are the error of the logarithm and the last truncation.
-/

namespace CesOsc.Fixed.Atom

theorem cpow_eq {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    (n : ℂ) ^ (-rho u) =
      ((1 / Real.sqrt n : ℝ) : ℂ) * ph (-u) (Real.log n) := by
  cases n with
  | zero => omega
  | succ n => simpa [one_div] using ZetaApprox.cpow_rho n u

theorem norm_phase (u y : ℝ) : ‖ph (-u) y‖ ≤ 1 := by
  simp only [ph, Complex.norm_exp_ofReal_mul_I, le_refl]

theorem norm_cpow {n : ℕ} (hn : 1 ≤ n) (u : ℝ) : ‖(n : ℂ) ^ (-rho u)‖ ≤ 1 := by
  rw [cpow_eq hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (sqrt_recip_le_one hn) (norm_phase _ _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

theorem log_le {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4096) :
    Real.log n ≤ 12 := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    Real.log n ≤ Real.log ((2 : ℝ)^12) :=
      Real.log_le_log hn0 (by norm_num; exact_mod_cast hn')
    _ = 12 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 12 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem shifted_mul {k u l : ℕ} :
    |(Nat.shiftRight (Nat.mul u l) k : ℝ) / S k - (u : ℝ) / S k * v k 0 l| ≤
      1 / (S k : ℝ) := by
  have hs := cast_S_pos k
  rw [v, Nat.cast_zero, sub_zero, abs_sub_comm]
  have h := (div_le_div_of_nonneg_right (floor_bound k (u * l)).le hs.le)
  rw [← abs_of_pos hs, ← abs_div] at h
  rw [abs_of_pos hs, Nat.cast_mul, sub_div] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  ring

theorem angle_bound {k u l n : ℕ} (hu : (u : ℝ) / S k ≤ 1601)
    (hl : |v k 0 l - Real.log (n : ℝ)| ≤ 10000 / S k) :
    |(Nat.shiftRight (Nat.mul u l) k : ℝ) / S k - (u : ℝ) / S k * Real.log n| ≤
      16010001 / (S k : ℝ) := by
  have hs := cast_S_pos k
  have h0 : 0 ≤ (u : ℝ) / S k := by positivity
  refine (abs_sub_le _ ((u : ℝ) / S k * v k 0 l) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg h0]
  have h := mul_le_mul hu hl (abs_nonneg _) (by norm_num)
  refine (add_le_add shifted_mul h).trans_eq ?_
  ring

theorem angle_le {k u l n : ℕ} (hk : 24 ≤ k) (hn : 1 ≤ n) (hn' : n ≤ 4096)
    (hu : (u : ℝ) / S k ≤ 1601)
    (hl : |v k 0 l - Real.log (n : ℝ)| ≤ 10000 / S k) :
    (Nat.shiftRight (Nat.mul u l) k : ℝ) / S k ≤ 30000 := by
  have hs := cast_S_pos k
  have hs' : (16010001 : ℝ) ≤ S k := by
    have he : S 24 ≤ S k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact_mod_cast (show 16010001 ≤ S 24 by decide).trans he
  have h := (abs_le.mp (angle_bound hu hl)).2.trans ((div_le_one hs).mpr hs')
  have h' := mul_le_mul_of_nonneg_left (log_le hn hn') (show 0 ≤ (u : ℝ) / S k by positivity)
  linarith

/-- Budget for one phase error, one reciprocal square root and the final scalar multiply. -/
theorem error_budget (k : ℕ) :
    let e := 2 * (16010001 / (S k : ℝ)) + (2 : ℝ)^134 / S k
    let f := 1 / (S k : ℝ)
    2 * (e + f + e * f + 1 / S k) ≤ (2 : ℝ)^137 / S k := by
  have hs := cast_S_pos k
  have hs' : (1 : ℝ) ≤ S k := by exact_mod_cast S_pos k
  have hf : 1 / (S k : ℝ) ≤ 1 := (div_le_one hs).mpr hs'
  intro e f
  have he : 0 ≤ e := by unfold e; positivity
  have hef : e * f ≤ e := mul_le_of_le_one_right he hf
  refine le_trans (show 2 * (e + f + e * f + 1 / S k) ≤
    2 * (e + f + e + 1 / S k) by linarith only [hef]) ?_
  unfold e f
  field_simp
  norm_num

end CesOsc.Fixed.Atom
