import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.ExploreBezoutReciprocityAdditivePhaseIdentity : (letI := Classical.propDecidable;
∀ (r s r_inv s_inv : ℕ) (h : ℤ),
  2 ≤ r → 2 ≤ s → Nat.Coprime r s →
  (r * r_inv) % s = 1 → (s * s_inv) % r = 1 →
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (r_inv : ℂ) / (s : ℂ)) *
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (s_inv : ℂ) / (r : ℂ)) =
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (((r * s : ℕ) : ℝ) : ℂ))) := by
  intro r s r_inv s_inv h hr hs hcop hri hsi
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hamod : (r * r_inv + s * s_inv) % r = 1 := by
    simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, hsi, Nat.mod_eq_of_lt (by omega : 1 < r)]
  have hbmod : (r * r_inv + s * s_inv) % s = 1 := by
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, hri, Nat.mod_eq_of_lt (by omega : 1 < s)]
  have hlow : 1 ≤ r * r_inv + s * s_inv := by
    have := Nat.mod_le (r * r_inv + s * s_inv) r
    omega
  have hrd : r ∣ r * r_inv + s * s_inv - 1 := by
    refine ⟨(r * r_inv + s * s_inv) / r, ?_⟩
    have hh := Nat.mod_add_div (r * r_inv + s * s_inv) r
    rw [hamod] at hh
    omega
  have hsd : s ∣ r * r_inv + s * s_inv - 1 := by
    refine ⟨(r * r_inv + s * s_inv) / s, ?_⟩
    have hh := Nat.mod_add_div (r * r_inv + s * s_inv) s
    rw [hbmod] at hh
    omega
  have hprod : r * s ∣ r * r_inv + s * s_inv - 1 := hcop.mul_dvd_of_dvd_of_dvd hrd hsd
  obtain ⟨k, hk⟩ := hprod
  have hnat : r * r_inv + s * s_inv = 1 + r * s * k := by omega
  have hc : (r : ℂ) * (r_inv : ℂ) + (s : ℂ) * (s_inv : ℂ) = 1 + (r : ℂ) * (s : ℂ) * (k : ℂ) := by exact_mod_cast hnat
  rw [← Complex.exp_add]
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (r_inv : ℂ) / (s : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (s_inv : ℂ) / (r : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (((r * s : ℕ) : ℝ) : ℂ) +
      ((h * (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    linear_combination (h : ℂ) * hc
  rw [heq, Complex.exp_add]
  have hp : Complex.exp (((h * (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    exact Complex.exp_int_mul_two_pi_mul_I (h * (k : ℤ))
  rw [hp, mul_one]
