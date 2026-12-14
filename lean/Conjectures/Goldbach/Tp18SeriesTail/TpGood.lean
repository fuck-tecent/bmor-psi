import Mathlib

namespace TpT

theorem good (p : ℕ) (hp : p.Prime) (N : ℕ) (G : ℚ)
    (h : |G-1-(if (p:ℤ) ∣ (N:ℤ) then 1/(p:ℚ) else 0)| ≤ 12/(p:ℚ)^2) :
    ‖(G:ℂ)-1‖*(p:ℝ)^2 ≤ 13*(p.gcd N:ℝ) := by
  have hp0 : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have hb : |G - 1| * (p:ℚ)^2 ≤ 13 * (p.gcd N : ℚ) := by
    by_cases hd : (p:ℤ) ∣ (N:ℤ)
    · rw [ite_eq_left hd] at h
      rw [Nat.gcd_eq_left (Int.natCast_dvd_natCast.mp hd)]
      have ht := abs_sub_le (G-1) (1/(p:ℚ)) 0
      rw [sub_zero, sub_zero, abs_of_pos (one_div_pos.mpr hp0)] at ht
      calc
        _ ≤ (12/(p:ℚ)^2 + 1/(p:ℚ)) * (p:ℚ)^2 :=
          mul_le_mul_of_nonneg_right (ht.trans (add_le_add_left h _)) (sq_nonneg _)
        _ = 12 + (p:ℚ) := by field_simp
        _ ≤ _ := by linarith only [hp1]
    · rw [ite_eq_right hd, sub_zero] at h
      have hn : ¬p ∣ N := fun hn => hd (Int.natCast_dvd_natCast.mpr hn)
      rw [(hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one, Nat.cast_one]
      exact ((le_div_iff₀ (sq_pos_of_pos hp0)).mp h).trans (by norm_num)
  rw [show (G:ℂ) - 1 = ((G-1:ℚ):ℂ) by push_cast; rfl, Complex.norm_ratCast]
  exact_mod_cast hb

end TpT
