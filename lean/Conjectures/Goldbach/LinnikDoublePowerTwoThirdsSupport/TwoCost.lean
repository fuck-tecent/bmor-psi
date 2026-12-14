import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostProof
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostLowerBound
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostGain

/- TwoCost -/
section

/-! One periodic weight for all the required squarefree enlargements. -/
namespace Lin2.Wheel
open Finset Filter

theorem exists_weight :
    ∃ W : ℕ → ℝ, ∀ Y : ℕ, ∃ H : ℕ, ∃ _ : NeZero H, full H Y ∧ Fits H W := by
  apply exists_of_rebate
  intro Y ε hε
  have hE : ∀ p ∈ farther Y, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨hpr, hgt⟩ := (farther_extras Y).primes p hp
    exact ⟨hpr, lt_trans (by decide : 2 < 7) hgt⟩
  have hS : creditSet ⊆ farther Y := by
    intro p hp
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hp)
      ((le_max_right Y 360).trans (Nat.le_succ _))), ht⟩
  have hbig : ∀ p ∈ farther Y, p ∉ creditSet → 360 ≤ p :=
    fun p hp h => le_of_not_gt fun hlt => h
      (mem_filter.mpr ⟨mem_range.mpr hlt, (mem_filter.mp hp).2⟩)
  have hη : (0:ℝ) ≤ 0.99127 := by norm_num
  filter_upwards [lower hE hS hbig lag lag_nonneg certPer certPer_spec hη eta_le ε hε]
    with L hl
  exact (sub_le_sub (mul_le_mul_of_nonneg_left credit_le hη) (le_refl ε)).trans hl

end Lin2.Wheel

end
