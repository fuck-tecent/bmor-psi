import Mathlib

namespace TrSix

open Finset

theorem holder_real (f g h : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    {δ : ℝ} (hd : 0 ≤ δ) (hs : f ≤ δ^8) :
    f*g*h ≤ δ*(f^((9:ℝ)/4) + g^((9:ℝ)/4) + h^6) := by
  let m := f^((9:ℝ)/4) + g^((9:ℝ)/4) + h^6
  have hf' : 0 ≤ f^((9:ℝ)/4) := Real.rpow_nonneg hf _
  have hg' : 0 ≤ g^((9:ℝ)/4) := Real.rpow_nonneg hg _
  have hh' : 0 ≤ h^6 := pow_nonneg hh _
  have hm : 0 ≤ m := add_nonneg (add_nonneg hf' hg') hh'
  have mf : f^((9:ℝ)/4) ≤ m := by unfold m; linarith
  have mg : g^((9:ℝ)/4) ≤ m := by unfold m; linarith
  have mh : h^6 ≤ m := by unfold m; linarith
  have ef : (f^((9:ℝ)/4))^28 = f^63 := by
    rw [← Real.rpow_mul_natCast hf,show (9:ℝ)/4*(28:ℕ) = (63:ℕ) by norm_num,Real.rpow_natCast]
  have eg : (g^((9:ℝ)/4))^32 = g^72 := by
    rw [← Real.rpow_mul_natCast hg,show (9:ℝ)/4*(32:ℕ) = (72:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (by decide : (72:ℕ) ≠ 0) (mul_nonneg hd hm)
  calc
    (f*g*h)^72 = f^9 * (f^((9:ℝ)/4))^28 * (g^((9:ℝ)/4))^32 * (h^6)^12 := by
      rw [ef,eg]
      ring
    _ ≤ (δ^8)^9 * m^28 * m^32 * m^12 := by
      gcongr
    _ = (δ*m)^72 := by
      rw [mul_pow,← pow_mul,mul_assoc,mul_assoc,← pow_add,← pow_add]

theorem holder_point (f g h : ℂ) {δ : ℝ} (hd : 0 ≤ δ) (hf : ‖f‖ ≤ δ^8) :
    ‖f*g*h‖ ≤ δ*(‖f‖^((9:ℝ)/4) + ‖g‖^((9:ℝ)/4) + ‖h‖^6) := by
  rw [norm_mul,norm_mul]
  exact holder_real _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hd hf

theorem holder {ι : Type*} (s : Finset ι) (f g h : ι → ℂ)
    {δ : ℝ} (hd : 0 ≤ δ) (hf : ∀ i ∈ s, ‖f i‖ ≤ δ^8) :
    ‖∑ i ∈ s, f i*g i*h i‖ ≤ δ*((∑ i ∈ s, ‖f i‖^((9:ℝ)/4)) +
      (∑ i ∈ s, ‖g i‖^((9:ℝ)/4)) + ∑ i ∈ s, ‖h i‖^6) := by
  refine (norm_sum_le s _).trans ?_
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i hi => holder_point _ _ _ hd (hf i hi)

end TrSix
