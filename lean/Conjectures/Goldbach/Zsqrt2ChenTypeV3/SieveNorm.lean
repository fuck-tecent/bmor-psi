import Conjectures.Goldbach.Zsqrt2ChenTypeV3.RamifiedNorm

namespace RootTwoDot
open HinzVaughan

/-- Norm used in the local sieve weights. The actual norm still determines
the size of each ideal and all congruence counts. -/
noncomputable def sieveNorm (p : Ideal GI) : ℝ := max 3 (normI p)

theorem three_le_sieveNorm (p : Ideal GI) : 3 ≤ sieveNorm p :=
  le_max_left _ _

theorem normI_le_sieveNorm (p : Ideal GI) : normI p ≤ sieveNorm p :=
  le_max_right _ _

theorem sieveNorm_eq_of_three_le {p : Ideal GI} (h : 3 ≤ normI p) :
    sieveNorm p = normI p := max_eq_right h

theorem sieveNorm_eq_of_ne_P₂ {p : Ideal GI} (hp : Prime p) (hne : p ≠ P₂) :
    sieveNorm p = normI p :=
  sieveNorm_eq_of_three_le (three_le_norm_of_ne_P₂ hp hne)

theorem sieveNorm_P₂ : sieveNorm P₂ = 3 := by
  rw [sieveNorm, normI_P₂]
  exact max_eq_left (by norm_num)

end RootTwoDot
