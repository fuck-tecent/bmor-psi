import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.QGold5Spacing

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical
open Real
open QGold5Mitsui (distToInt distToInt_nonneg distToInt_le_abs_sub_int majorUnion
  mem_majorUnion_of_approx)

lemma small_modulus_freq_lower_bound {t1 t2 : ℝ} (ht10 : 0 ≤ t1) (ht11 : t1 ≤ 1)
    (ht20 : 0 ≤ t2) (ht21 : t2 ≤ 1) {Q : ℕ} {δ : ℝ}
    (hminor : (t1, t2) ∉ majorUnion Q δ)
    {k : Q21} (hk : k ∈ qRepBall Q) :
    Real.sqrt (qnorm k : ℝ) * δ / 12 <
      max (distToInt (t1 * (k.re : ℝ) + t2 * (k.im : ℝ)))
          (distToInt (5 * t1 * (k.im : ℝ) + t2 * ((k.re : ℝ) + (k.im : ℝ)))) := by
  rcases mem_qRepBall.mp hk with ⟨hk_rep, hkQ⟩
  set θ1 : ℝ := t1 * (k.re : ℝ) + t2 * (k.im : ℝ) with hθ1
  set θ2 : ℝ := 5 * t1 * (k.im : ℝ) + t2 * ((k.re : ℝ) + (k.im : ℝ)) with hθ2
  set η : ℝ := max (distToInt θ1) (distToInt θ2)
  set d : ℕ := qnorm k with hd_def
  have hd_pos : 1 ≤ d := (qnorm_pos_iff k).mpr hk_rep.ne_zero
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hsr_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
  by_contra hle
  push Not at hle

  have hdef : (k.norm : ℝ) = (k.re : ℝ) ^ 2 + (k.re : ℝ) * (k.im : ℝ) - 5 * (k.im : ℝ) ^ 2 := by
    rw [q21_norm_def]; push_cast; ring
  have hsign : (k.norm : ℝ) = (d : ℝ) ∨ (k.norm : ℝ) = -(d : ℝ) := by
    rcases Int.natAbs_eq k.norm with h | h
    · left
      have h' : k.norm = ((d : ℕ) : ℤ) := h
      rw [h']; push_cast; rfl
    · right
      have h' : k.norm = -((d : ℕ) : ℤ) := h
      rw [h']; push_cast; rfl
  set n1 : ℤ := round θ1
  set n2 : ℤ := round θ2
  have hε1 : |θ1 - (n1 : ℝ)| ≤ η := le_max_left (distToInt θ1) (distToInt θ2)
  have hε2 : |θ2 - (n2 : ℝ)| ≤ η := le_max_right (distToInt θ1) (distToInt θ2)
  obtain ⟨hre_bd, him_bd⟩ := hk_rep.coord_bounds
  rw [← hd_def] at hre_bd him_bd
  have hη_nn : 0 ≤ η := (distToInt_nonneg θ1).trans (le_max_left _ _)
  have hsη : 0 ≤ Real.sqrt (d : ℝ) * η := mul_nonneg hsr_pos.le hη_nn
  have hreη : |(k.re : ℝ)| * η ≤ 2 * Real.sqrt (d : ℝ) * η :=
    mul_le_mul_of_nonneg_right hre_bd hη_nn
  have himη : |(k.im : ℝ)| * η ≤ 2 * Real.sqrt (d : ℝ) * η :=
    mul_le_mul_of_nonneg_right him_bd hη_nn
  have hB1 : |((k.re : ℝ) + (k.im : ℝ)) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ))| ≤
      12 * Real.sqrt (d : ℝ) * η := by
    have hk := abs_add_le (k.re : ℝ) (k.im : ℝ)
    have hp := mul_le_mul_of_nonneg_right hk hη_nn
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg ((k.re : ℝ) + (k.im : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hε2 (abs_nonneg (k.im : ℝ))
    linarith only [h1, h2, hp, hreη, himη, hsη]
  have hB2 : |-(5 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))| ≤
      12 * Real.sqrt (d : ℝ) * η := by
    calc |-(5 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))|
        ≤ |-(5 * (k.im : ℝ)) * (θ1 - (n1 : ℝ))| + |(k.re : ℝ) * (θ2 - (n2 : ℝ))| :=
          abs_add_le _ _
      _ = 5 * |(k.im : ℝ)| * |θ1 - (n1 : ℝ)| + |(k.re : ℝ)| * |θ2 - (n2 : ℝ)| := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      _ ≤ 5 * |(k.im : ℝ)| * η + |(k.re : ℝ)| * η := by
          have h1 := mul_le_mul_of_nonneg_left hε1
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (abs_nonneg (k.im : ℝ)))
          have h2 := mul_le_mul_of_nonneg_left hε2 (abs_nonneg (k.re : ℝ))
          linarith
      _ ≤ 12 * Real.sqrt (d : ℝ) * η := by linarith

  have hex : ∃ a1 a2 : ℤ,
      |(d : ℝ) * t1 - (a1 : ℝ)| ≤ 12 * Real.sqrt (d : ℝ) * η ∧
      |(d : ℝ) * t2 - (a2 : ℝ)| ≤ 12 * Real.sqrt (d : ℝ) * η := by
    rcases hsign with hs | hs
    · have hdet : (k.re : ℝ) ^ 2 + (k.re : ℝ) * (k.im : ℝ) - 5 * (k.im : ℝ) ^ 2 = (d : ℝ) := by rw [← hdef, hs]
      refine ⟨(k.re + k.im) * n1 - k.im * n2, -(5 * k.im) * n1 + k.re * n2, ?_, ?_⟩
      · have hid : (d : ℝ) * t1 - (((k.re + k.im) * n1 - k.im * n2 : ℤ) : ℝ) =
            ((k.re : ℝ) + (k.im : ℝ)) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ)) := by
          push_cast
          linear_combination -((k.re : ℝ) + (k.im : ℝ)) * hθ1 + (k.im : ℝ) * hθ2 - t1 * hdet
        rw [hid]; exact hB1
      · have hid : (d : ℝ) * t2 - ((-(5 * k.im) * n1 + k.re * n2 : ℤ) : ℝ) =
            -(5 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ)) := by
          push_cast
          linear_combination 5 * (k.im : ℝ) * hθ1 - (k.re : ℝ) * hθ2 - t2 * hdet
        rw [hid]; exact hB2
    · have hdet : (k.re : ℝ) ^ 2 + (k.re : ℝ) * (k.im : ℝ) - 5 * (k.im : ℝ) ^ 2 = -(d : ℝ) := by rw [← hdef, hs]
      refine ⟨-((k.re + k.im) * n1 - k.im * n2), -(-(5 * k.im) * n1 + k.re * n2), ?_, ?_⟩
      · have hid : (d : ℝ) * t1 - ((-((k.re + k.im) * n1 - k.im * n2) : ℤ) : ℝ) =
            -(((k.re : ℝ) + (k.im : ℝ)) * (θ1 - (n1 : ℝ)) - (k.im : ℝ) * (θ2 - (n2 : ℝ))) := by
          push_cast
          linear_combination ((k.re : ℝ) + (k.im : ℝ)) * hθ1 - (k.im : ℝ) * hθ2 + t1 * hdet
        rw [hid, abs_neg]; exact hB1
      · have hid : (d : ℝ) * t2 - ((-(-(5 * k.im) * n1 + k.re * n2) : ℤ) : ℝ) =
            -(-(5 * (k.im : ℝ)) * (θ1 - (n1 : ℝ)) + (k.re : ℝ) * (θ2 - (n2 : ℝ))) := by
          push_cast
          linear_combination -(5 * (k.im : ℝ)) * hθ1 + (k.re : ℝ) * hθ2 + t2 * hdet
        rw [hid, abs_neg]; exact hB2
  obtain ⟨a1, a2, habs1, habs2⟩ := hex
  have h12η : 12 * Real.sqrt (d : ℝ) * η / (d : ℝ) ≤ δ := by
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_posR.le
    rw [div_le_iff₀ hd_posR]
    nlinarith
  have hd1 : distToInt (t1 - (a1 : ℝ) / (d : ℝ)) ≤ δ := by
    calc distToInt (t1 - (a1 : ℝ) / (d : ℝ))
        ≤ |(t1 - (a1 : ℝ) / (d : ℝ)) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |((d : ℝ) * t1 - (a1 : ℝ)) / (d : ℝ)| := by
          simp only [Int.cast_zero, sub_zero]; congr 1; field_simp [hd_posR.ne']
      _ = |(d : ℝ) * t1 - (a1 : ℝ)| / (d : ℝ) := by rw [abs_div, abs_of_pos hd_posR]
      _ ≤ 12 * Real.sqrt (d : ℝ) * η / (d : ℝ) := div_le_div_of_nonneg_right habs1 hd_posR.le
      _ ≤ δ := h12η
  have hd2 : distToInt (t2 - (a2 : ℝ) / (d : ℝ)) ≤ δ := by
    calc distToInt (t2 - (a2 : ℝ) / (d : ℝ))
        ≤ |(t2 - (a2 : ℝ) / (d : ℝ)) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |((d : ℝ) * t2 - (a2 : ℝ)) / (d : ℝ)| := by
          simp only [Int.cast_zero, sub_zero]; congr 1; field_simp [hd_posR.ne']
      _ = |(d : ℝ) * t2 - (a2 : ℝ)| / (d : ℝ) := by rw [abs_div, abs_of_pos hd_posR]
      _ ≤ 12 * Real.sqrt (d : ℝ) * η / (d : ℝ) := div_le_div_of_nonneg_right habs2 hd_posR.le
      _ ≤ δ := h12η
  exact hminor (mem_majorUnion_of_approx ht10 ht11 ht20 ht21 hd_pos hkQ hd1 hd2)

end Q21Mitsui
