import Mathlib

/- Uniform elementary shift bounds for the Prop71 extension. -/
namespace KcCor82Uniform

lemma tau_cube_le_log_power {X H : ℝ} {N : ℤ} (hX : 1 ≤ X)
    (hN : (N.natAbs : ℝ) ≤ Real.log X ^ H) :
    (N.natAbs.divisors.card : ℝ) ^ 3 ≤ Real.log X ^ (3 * H) := by
  have hτ : (N.natAbs.divisors.card : ℝ) ≤ Real.log X ^ H :=
    (Nat.cast_le.mpr (Nat.card_divisors_le_self N.natAbs)).trans hN
  calc
    (N.natAbs.divisors.card : ℝ) ^ 3 ≤ (Real.log X ^ H) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 3
    _ = Real.log X ^ (3 * H) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_nonneg hX)]
      congr 1
      ring

lemma uniform_log_cube_decay (H δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      Real.log X ^ (3 * H) ≤ X ^ (δ / 128) := by
  have hδ' : 0 < δ / 128 := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3 * H) hδ').bound
    (by norm_num : (0 : ℝ) < 1)
  have hev : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X ^ (3 * H) ≤ X ^ (δ / 128) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hsmall] with X hX h
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _), one_mul] using h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max M 1, le_max_right _ _, fun X hX => hM X ((le_max_left _ _).trans hX)⟩

lemma uniform_tau_cube_decay (H δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : ℤ,
      (N.natAbs : ℝ) ≤ Real.log X ^ H →
      (N.natAbs.divisors.card : ℝ) ^ 3 ≤ X ^ (δ / 128) := by
  obtain ⟨X₀, hX₀, hdecay⟩ := uniform_log_cube_decay H δ hδ
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX N hN
  exact (tau_cube_le_log_power (hX₀.trans hX) hN).trans (hdecay X hX)

end KcCor82Uniform
