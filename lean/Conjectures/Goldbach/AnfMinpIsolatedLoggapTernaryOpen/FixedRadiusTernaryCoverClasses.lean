import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.FixedRadiusPuncture
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryCoverClasses

namespace Goldbach.IsolatedLoggap

open Filter
open scoped Topology




theorem eventually_ternary_cover_classes_of_fixed_radius {K κ : ℝ}
    (hK : 0 < K) (hκ : 0 < κ)
    (hbase : ∀ A : ℝ, 0 < A → ∀ᶠ x : ℝ in atTop, ∀ N : ℤ, ∃ (P : Finset ℕ) (b : ℤ),
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) ∧
        ∀ v : ℤ, -(⌊A * x⌋₊ : ℤ) ≤ v → v ≤ ⌊A * x⌋₊ →
          (∃ p ∈ P, (p : ℤ) ∣ b + v) ∧ (∃ p ∈ P, (p : ℤ) ∣ N - b + v)) :
    HasTernaryCoverClasses K κ := by
  apply eventually_ternary_cover_classes_of_puncture hK hκ
  intro L hL
  have hL₀ := zero_lt_one.trans_le hL
  let A := 8 * (K * L + 1)
  have hA : 0 < A := by dsimp only [A]; positivity
  let radius (x : ℝ) := ⌊A * x⌋₊ / 2
  refine ⟨radius, ?_, ?_⟩
  · filter_upwards [eventually_fixed_radius_punctured_double_cover hA hL₀ (hbase A hA)]
      with x hcover
    intro N hN hlo hhi
    obtain ⟨U, a, hU, hW, _, _, hlogW, hcover⟩ := hcover N hN hlo hhi
    refine ⟨U, (a : ℤ), hU, hW, hlogW, ?_⟩
    simpa only [zero_mul, add_zero] using hcover 0
  · filter_upwards [eventually_ge_atTop (max 2 A)] with x hx
    have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
    have hx₀ : 0 ≤ x := by linarith
    have hxA : A ≤ x := (le_max_right _ _).trans hx
    have hfloorlo := Nat.lt_floor_add_one (A * x)
    have hfloorhi := Nat.floor_le (mul_nonneg hA.le hx₀)
    have hdivlo : (⌊A * x⌋₊ : ℝ) ≤ 2 * (radius x : ℝ) + 1 := by
      exact_mod_cast (show ⌊A * x⌋₊ ≤ 2 * radius x + 1 by dsimp only [radius]; omega)
    have hdivhi : (radius x : ℝ) ≤ (⌊A * x⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.div_le_self _ _)
    constructor
    · have hscale : A * x = 8 * (K * L * x) + 8 * x := by dsimp only [A]; ring
      linarith only [hscale, hfloorlo, hdivlo, hx₂]
    · exact (hdivhi.trans hfloorhi).trans (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hxA hx₀)

end Goldbach.IsolatedLoggap
