import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part030
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part031
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part034
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part036
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part042

/- Dec12FinalEntry.  -/
section
theorem Conjectures.Goldbach.PrimeHalfGapShortWindowU3 : (by
  classical
  exact
    let H : ℕ → ℕ := fun X => ⌊Real.rpow (X : ℝ) (11 / 20 : ℝ)⌋₊
    let w : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
    let R : ℕ → ℕ → ℝ := fun X m =>
      ∑ d ∈ Finset.Ioc (H X) (2 * H X), w d * w (m - d) * w (m + d)
    let S : ℕ → ℕ → ℝ := fun X m =>
      9 * ∏ q ∈ (Finset.Icc 5 X).filter Nat.Prime,
        (1 - (if q ∣ m then 1 else 3 : ℝ) / (q : ℝ)) /
          (1 - 1 / (q : ℝ)) ^ 3
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ M : ℕ, X ≤ M → M ≤ 2 * X →
        (∑ m ∈ (Finset.Ioc M (M + H X)).filter (fun m => 6 ∣ m),
          (R X m - (H X : ℝ) * S X m) ^ 2) ≤ ε * (H X : ℝ) ^ 3) := by
  exact PrimeHalfGap.frozen_of_prime_cut MrtTt2018.cutSmall3_prime_dyadic
end
