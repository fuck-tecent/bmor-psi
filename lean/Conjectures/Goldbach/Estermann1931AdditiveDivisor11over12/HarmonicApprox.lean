import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Real
namespace Estermann

theorem harmonic_square_uniform {z : ℝ} (hz : 0 < z) :
    |(harmonic ⌊z⌋₊ : ℝ)^2 - (log z + eulerMascheroniConstant)^2| ≤
      25 * z^(-(1/2):ℝ) := by
  have hγ := one_half_lt_eulerMascheroniConstant
  have hγ' := eulerMascheroniConstant_lt_two_thirds
  by_cases hz1 : 1 ≤ z
  · let N := ⌊z⌋₊
    have hn : 0 < N := Nat.floor_pos.mpr hz1
    have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    have hnp : 0 < (N:ℝ) := by positivity
    have hNle : (N:ℝ) ≤ z := Nat.floor_le hz.le
    have hzN : z < (N:ℝ)+1 := Nat.lt_floor_add_one _
    have hlo := eulerMascheroniConstant_lt_eulerMascheroniSeq' N
    have hhi := eulerMascheroniSeq_lt_eulerMascheroniConstant N
    simp only [eulerMascheroniSeq',hn.ne',ite_false] at hlo
    simp only [eulerMascheroniSeq] at hhi
    have hlog1 := log_le_log hnp hNle
    have hlog2 := log_le_log hz hzN.le
    have hd : log ((N:ℝ)+1) - log N ≤ 1/(N:ℝ) := by
      rw [← log_div (by positivity) hnp.ne']
      have h := log_le_sub_one_of_pos (show 0 < ((N:ℝ)+1)/(N:ℝ) by positivity)
      exact h.trans_eq (by field_simp; ring)
    have hdiff : |(harmonic N:ℝ) - (log z+eulerMascheroniConstant)| ≤ 1/(N:ℝ) :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    have hdiff' : |(harmonic N:ℝ) - (log z+eulerMascheroniConstant)| ≤ 2/z :=
      hdiff.trans ((div_le_div_iff₀ hnp hz).2 (by linarith))
    have hS : 1 ≤ z^(1/2:ℝ) := one_le_rpow hz1 (by norm_num)
    have hlog := log_le_rpow_div hz.le (by norm_num : (0:ℝ) < 1/2)
    have hHle := harmonic_le_one_add_log N
    have hHpos : 0 ≤ (harmonic N:ℝ) := by
      linarith [log_nonneg hn']
    have hsum : |(harmonic N:ℝ) + (log z+eulerMascheroniConstant)| ≤ 6*z^(1/2:ℝ) := by
      rw [abs_of_nonneg (by linarith [log_nonneg hz1])]
      linarith
    change |(harmonic N:ℝ)^2 - _| ≤ _
    rw [sq_sub_sq,abs_mul]
    calc
      _ ≤ (6*z^(1/2:ℝ))*(2/z) :=
        mul_le_mul hsum hdiff' (abs_nonneg _) (by positivity)
      _ = 12*z^(-(1/2):ℝ) := by
        apply (mul_right_cancel₀ hz.ne')
        have hpow : z^(-(1/2):ℝ)*z = z^(1/2:ℝ) := by
          nth_rw 2 [← rpow_one z]
          rw [← rpow_add hz]; norm_num
        rw [mul_assoc (12:ℝ),hpow]
        field_simp
        ring
      _ ≤ _ := by have := rpow_pos_of_pos hz (-(1/2):ℝ); linarith
  · have hfloor : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hz1)
    simp only [hfloor,harmonic_zero,Rat.cast_zero,zero_pow (by decide : 2 ≠ 0),
      zero_sub,abs_neg,abs_of_nonneg (sq_nonneg (log z+eulerMascheroniConstant))]
    have hi : 1 ≤ z⁻¹ := (one_le_inv₀ hz).mpr (le_of_not_ge hz1)
    let u := z⁻¹^(1/4:ℝ)
    have hu : 1 ≤ u := one_le_rpow hi (by norm_num)
    have hl := log_le_rpow_div (inv_pos.mpr hz).le (by norm_num : (0:ℝ) < 1/4)
    rw [log_inv] at hl
    have hlog0 : log z ≤ 0 := log_nonpos hz.le (le_of_not_ge hz1)
    have h : |log z+eulerMascheroniConstant| ≤ 5*u := abs_le.mpr ⟨by
      dsimp [u] at *; linarith,by linarith⟩
    calc
      _ = |log z+eulerMascheroniConstant|^2 := (sq_abs _).symm
      _ ≤ (5*u)^2 := by gcongr
      _ = 25*z^(-(1/2):ℝ) := by
        dsimp only [u]
        rw [mul_pow,← rpow_mul_natCast (inv_pos.mpr hz).le, inv_rpow hz.le,
          ← rpow_neg hz.le]
        norm_num

end Estermann
