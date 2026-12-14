import Conjectures.Goldbach.KcOmegaNestedSieveBound.SieveScale
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingTuples
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Mertens

namespace KcNestedSieve

open Finset CaiChenMertens
open scoped Classical

noncomputable section

def lowPower : ℝ := theta * (4 / 13)
def highPower : ℝ := theta * (4 / 11)

lemma lowPower_pos : 0 < lowPower := by norm_num [lowPower, theta]

lemma band_eq_primeBin (X : ℕ) :
    band (X : ℝ) = primeBin X lowPower highPower := by
  ext p
  rw [mem_primeBin_iff]
  constructor
  · intro hp
    simpa only [zLower_eq (Nat.cast_nonneg X), zUpper_eq (Nat.cast_nonneg X), lowPower, highPower]
      using mem_band_prime hp
  · rintro ⟨hp, hl, hu⟩
    change (X : ℝ) ^ (theta * (4 / 13)) ≤ p at hl
    change (p : ℝ) < (X : ℝ) ^ (theta * (4 / 11)) at hu
    rw [← zLower_eq (Nat.cast_nonneg X)] at hl
    rw [← zUpper_eq (Nat.cast_nonneg X)] at hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu.le)), hp, hl, hu⟩

end
end KcNestedSieve
