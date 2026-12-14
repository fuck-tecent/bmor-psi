import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PhaseCheckDef

/-!
# Precision and error bounds for the phase check

The error from the zero ordinate contributes at most 2⁻⁵⁰, the rounding
of π/2 at most 2⁻³², and the verified integer comparison at most 2⁻³¹.
The ordinate used in the gain bound needs only 40 fractional bits.
-/

namespace CesOsc
open Fixed

namespace PhaseCheckCore

theorem scale_split {j k : ℕ} (hj : j ≤ k) :
    (S k : ℝ) = (S (k - j) : ℝ) * 2 ^ j := by
  unfold S
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hj]

theorem coarse {k m : ℕ} {v : ℝ} (hk : 512 ≤ k)
    (hm : 11 * S k ≤ m) (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    10 ≤ v ∧ 10 ≤ (Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40 ∧
    |(Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40 - v| ≤ 1 / 2 ^ 38 := by
  have h1 : |v - (m : ℝ) / S k| ≤ 1 / 2 ^ 40 := by
    refine hv.trans ?_
    rw [div_le_div_iff₀ (cast_S_pos k) (by positivity), one_mul, ← pow_add, S,
      Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2 : |(m : ℝ) / S k - (Nat.shiftRight m (k - 40) : ℝ) / 2 ^ 40| ≤
      1 / 2 ^ 40 := by
    rw [scale_split (by omega : 40 ≤ k), div_mul_eq_div_div, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    exact div_le_div_of_nonneg_right (floor_bound (k - 40) m).le (by positivity)
  have h3 : 11 ≤ (m : ℝ) / S k := (le_div_iff₀ (cast_S_pos k)).mpr (by exact_mod_cast hm)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h3, (abs_le.mp h1).1]
  · linarith only [h3, (abs_le.mp h2).2]
  · rw [abs_sub_comm]
    exact (abs_sub_le _ ((m : ℝ) / S k) _).trans
      ((add_le_add h1 h2).trans (by norm_num))

theorem ordinate_error {k m T : ℕ} {v : ℝ} (hk : 512 ≤ k)
    (ht : T ≤ S (k - 330)) (hv : |v - (m : ℝ) / S k| ≤ 2 ^ 344 / (S k : ℝ)) :
    |(v - (m : ℝ) / S k) * ((T : ℝ) / 2 ^ 64)| ≤ 1 / 2 ^ 50 := by
  have ht' : (T : ℝ) ≤ S (k - 330) := by exact_mod_cast ht
  have hs := cast_S_pos (k - 330)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) / 2 ^ 64)]
  calc
    _ ≤ (2 : ℝ) ^ 344 / S k * ((S (k - 330) : ℝ) / 2 ^ 64) :=
      mul_le_mul hv (div_le_div_of_nonneg_right ht' (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [scale_split (by omega : 330 ≤ k)]
      field_simp

theorem circle_error {k H l : ℕ} (hl : (4 * l + 2) * 2 ^ 32 ≤ S k)
    (hpi : |Real.pi / 2 - (H : ℝ) / S k| ≤ 1 / (S k : ℝ)) :
    |(4 * (l : ℝ) + 2) * (Real.pi / 2 - (H : ℝ) / S k)| ≤ 1 / 2 ^ 32 := by
  have hl' : (4 * (l : ℝ) + 2) * 2 ^ 32 ≤ S k := by exact_mod_cast hl
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * l + 2)]
  refine (mul_le_mul_of_nonneg_left hpi (by positivity : (0 : ℝ) ≤ 4 * l + 2)).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (cast_S_pos k) (by positivity), one_mul]
  exact hl'

set_option maxRecDepth 4000 in
theorem checked_error {k T H m l R : ℕ}
    (ha : m * T + 4 * S k * 2 ^ 64 ≤
        (4 * l + 2) * H * 2 ^ 64 + R * S k * 2 ^ 24 + S k * 2 ^ 33)
    (hb : (4 * l + 2) * H * 2 ^ 64 + R * S k * 2 ^ 24 ≤
        m * T + 4 * S k * 2 ^ 64 + S k * 2 ^ 33) :
    |(m : ℝ) / S k * ((T : ℝ) / 2 ^ 64) - (4 * (l : ℝ) + 2) * ((H : ℝ) / S k) -
      ((R : ℝ) / 2 ^ 40 - 4)| ≤ 1 / 2 ^ 31 := by
  have ha' : (m : ℝ) * T + 4 * (S k : ℝ) * 2 ^ 64 ≤
      (4 * (l : ℝ) + 2) * H * 2 ^ 64 + (R : ℝ) * S k * 2 ^ 24 + (S k : ℝ) * 2 ^ 33 := by
    exact_mod_cast ha
  have hb' : (4 * (l : ℝ) + 2) * H * 2 ^ 64 + (R : ℝ) * S k * 2 ^ 24 ≤
      (m : ℝ) * T + 4 * (S k : ℝ) * 2 ^ 64 + (S k : ℝ) * 2 ^ 33 := by
    exact_mod_cast hb
  have hs := cast_S_pos k
  have hd : 0 < (S k : ℝ) * 2 ^ 64 := by positivity
  have he : (m : ℝ) / S k * ((T : ℝ) / 2 ^ 64) - (4 * (l : ℝ) + 2) * ((H : ℝ) / S k) -
      ((R : ℝ) / 2 ^ 40 - 4) =
      ((m : ℝ) * T + 4 * (S k : ℝ) * 2 ^ 64 -
        ((4 * (l : ℝ) + 2) * H * 2 ^ 64 + (R : ℝ) * S k * 2 ^ 24)) /
      ((S k : ℝ) * 2 ^ 64) := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  apply abs_le.mpr
  constructor
  · linarith only [hb']
  · linarith only [ha']

end PhaseCheckCore
end CesOsc
