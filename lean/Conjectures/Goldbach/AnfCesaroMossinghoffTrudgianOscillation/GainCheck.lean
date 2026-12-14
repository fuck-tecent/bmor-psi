import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GainCheckCore

/-!
## Correctness of integer gain checks

After clearing denominators, the correction `1 / 10^10` is an integer
surcharge of 100 in units of `1 / 10^12`. No rounding enters the check.
-/

namespace CesOsc
namespace GainNat

private lemma scaled_parts (p m : ℕ) (h : p = 0 ∨ m = 0) :
    (cosPos (p + m) : ℝ) - cosNeg (p + m) =
      (H : ℝ) * cosLower (((p : ℝ) - m) / D) ∧
    ((sinPart p m + (p + m) ^ 15 : ℕ) : ℝ) - sinPart m p =
      (H : ℝ) * sinUpper (((p : ℝ) - m) / D) := by
  rcases h with rfl | rfl
  · have hneg : ((0 : ℕ) - (m : ℝ)) / (D : ℝ) ≤ 0 := by
      rw [Nat.cast_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    rw [sinUpper, abs_of_nonpos hneg]
    constructor <;> norm_num [cosLower, cosPos, cosNeg, sinPart, H, D] <;> ring
  · have hpos : ((p : ℝ) - (0 : ℕ)) / (D : ℝ) ≥ 0 := by
      rw [Nat.cast_zero, sub_zero]
      positivity
    rw [sinUpper, abs_of_nonneg hpos]
    constructor <;> norm_num [cosLower, cosPos, cosNeg, sinPart, H, D] <;> ring

private lemma gain_scaled (x r d : ℝ) (hd : 0 < d) :
    gainPoly (x / d) r (1 / 2 ^ 30) =
      4 * d ^ 2 * ((4 * x ^ 2 + 9 * d ^ 2) +
        (4 * x ^ 2 - 3 * d ^ 2) * (cosLower r - 1 / 2 ^ 30) -
        8 * x * d * (sinUpper r + 1 / 2 ^ 30)) /
      ((4 * x ^ 2 + d ^ 2) * (4 * x ^ 2 + 9 * d ^ 2)) := by
  unfold gainPoly
  field_simp
  ring

private lemma bound_scaled {x r d h e l cp cm sp sm : ℝ}
    (hd : 0 < d) (hh : 0 < h) (he : e = h * (1 / 2 ^ 30))
    (hc : cp - cm = h * cosLower r) (hs : sp - sm = h * sinUpper r)
    (hcheck :
      (l + 100) * h * (4 * x ^ 2 + d ^ 2) * (4 * x ^ 2 + 9 * d ^ 2) +
        4 * d ^ 2 * 10 ^ 12 * (3 * d ^ 2 * cp + 4 * x ^ 2 * (cm + e) + 8 * x * d * (sp + e)) ≤
      4 * d ^ 2 * 10 ^ 12 * (h * (4 * x ^ 2 + 9 * d ^ 2) + 4 * x ^ 2 * cp +
        3 * d ^ 2 * (cm + e) + 8 * x * d * sm)) :
    l / 10 ^ 12 ≤ gainPoly (x / d) r (1 / 2 ^ 30) - 1 / 10 ^ 10 := by
  rw [gain_scaled x r d hd, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  rw [← le_sub_iff_add_le, sub_eq_iff_eq_add.mp hc, sub_eq_iff_eq_add.mp hs, he] at hcheck
  apply (mul_le_mul_iff_right₀ (show 0 < h * 10 ^ 12 by positivity)).mp
  convert hcheck using 1 <;> ring

private lemma bound_test {X L cp cm sp sm : ℕ} {r : ℝ}
    (hc : (cp : ℝ) - cm = (H : ℝ) * cosLower r)
    (hs : (sp : ℝ) - sm = (H : ℝ) * sinUpper r)
    (ht : test X L cp cm sp sm = true) :
    (L : ℝ) / 10 ^ 12 ≤ gainPoly ((X : ℝ) / D) r (1 / 2 ^ 30) - 1 / 10 ^ 10 := by
  apply bound_scaled (e := (E : ℝ)) (by norm_num [D]) (by norm_num [H, D])
    (by norm_num [H, D, E]) hc hs
  unfold test at ht
  exact_mod_cast of_decide_eq_true ht

end GainNat

theorem gainCheck_le {X R L : ℕ} (h : gainCheck X R L = true) :
    (L : ℝ) / 10 ^ 12 ≤ gainPoly ((X : ℝ) / 2 ^ 40) ((R : ℝ) / 2 ^ 40 - 4) (1 / 2 ^ 30) -
      1 / 10 ^ 10 := by
  let p := R - 4 * GainNat.D
  let m := 4 * GainNat.D - R
  have hparts : p = 0 ∨ m = 0 := by
    rcases le_total R (4 * GainNat.D) with hp | hm
    · exact Or.inl (Nat.sub_eq_zero_of_le hp)
    · exact Or.inr (Nat.sub_eq_zero_of_le hm)
  have hp : (p : ℝ) - m = (R : ℝ) - 4 * (GainNat.D : ℝ) := by
    rcases le_total R (4 * GainNat.D) with hp | hm
    · rw [show p = 0 from Nat.sub_eq_zero_of_le hp, show m = 4 * GainNat.D - R from rfl,
        Nat.cast_sub hp]
      push_cast
      ring
    · rw [show m = 0 from Nat.sub_eq_zero_of_le hm, show p = R - 4 * GainNat.D from rfl,
        Nat.cast_sub hm]
      push_cast
      ring
  obtain ⟨hc, hs⟩ := GainNat.scaled_parts p m hparts
  have ht := GainNat.bound_test (X := X) (L := L) hc hs h
  rw [hp, sub_div, mul_div_cancel_right₀ _ (by norm_num [GainNat.D] : (GainNat.D : ℝ) ≠ 0)] at ht
  simpa only [GainNat.D, Nat.cast_pow, Nat.cast_ofNat] using ht

end CesOsc
