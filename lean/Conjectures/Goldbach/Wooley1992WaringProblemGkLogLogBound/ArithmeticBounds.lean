import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers

/-!
# Elementary Divisor-Power Epsilon-Bound for Wooley (1992)

Provides `divisors_card_pow_le_rpow` from `SmoothNumbers.card_divisors_le_rpow`:
for every `ε > 0`, `d(n) ^ k ≤ C * n ^ ε` for all `n ≥ 1`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

open Real

/-- Power of divisor bound: `d(n) ^ k ≤ C * n ^ ε` for all `n ≥ 1`. -/
theorem divisors_card_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((n.divisors.card ^ k : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun n hn => ?_⟩
    simp only [pow_zero, Nat.cast_one, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨C0, hC0, hbd⟩ := card_divisors_le_rpow (div_pos hε hk_pos)
    refine ⟨C0 ^ k, pow_pos hC0 k, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ((n.divisors.card ^ k : ℕ) : ℝ)
        = (n.divisors.card : ℝ) ^ k := by push_cast; rfl
      _ ≤ (C0 * (n : ℝ) ^ (ε / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hbd n hn) k
      _ = C0 ^ k * ((n : ℝ) ^ (ε / (k : ℝ))) ^ k := mul_pow _ _ _
      _ = C0 ^ k * (n : ℝ) ^ ε := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos, div_mul_cancel₀ ε hk_pos.ne']

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
