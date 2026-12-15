import Mathlib

namespace WuHf4Actual

theorem div_le_div_of_crossProd {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast h

theorem div_le_div_mul_of_crossProd {a b c d e f : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hf : 0 < f) (h : a * (d * f) ≤ (c * e) * b) :
    (a : ℝ) / (b : ℝ) ≤ ((c : ℝ) / (d : ℝ)) * ((e : ℝ) / (f : ℝ)) := by
  have hden : 0 < d * f := Nat.mul_pos hd hf
  have hmain := div_le_div_of_crossProd hb hden h
  rw [Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm] at hmain
  exact hmain

theorem div_le_div_sub_of_crossProd {a b c d e f : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hef : e < f) (h : a * (d * (f - e)) ≤ (c * f) * b) :
    (a : ℝ) / (b : ℝ) ≤ ((c : ℝ) / (d : ℝ)) / (1 - (e : ℝ) / (f : ℝ)) := by
  have hf : 0 < f := (Nat.zero_le e).trans_lt hef
  have hdif : 0 < f - e := Nat.sub_pos_of_lt hef
  have hmain := div_le_div_of_crossProd hb (Nat.mul_pos hd hdif) h
  have hden : (1 : ℝ) - (e : ℝ) / (f : ℝ) = ((f - e : ℕ) : ℝ) / (f : ℝ) := by
    rw [Nat.cast_sub hef.le, sub_div, div_self (Nat.cast_ne_zero.mpr hf.ne')]
  rw [hden, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  simpa only [Nat.cast_mul] using hmain

end WuHf4Actual
