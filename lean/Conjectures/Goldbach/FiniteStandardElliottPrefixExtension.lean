import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Certified
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover28

-- Reuses the published Cover28 certificate and its Certified soundness layer.
theorem Conjectures.Goldbach.FiniteStandardElliottPrefixExtension : (∀ n : ℕ, 564386325506 ≤ n → n ≤ 565515400988 → Even n →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := by
  intro n hlo hhi he
  exact ExactBinary.scan_sound ExactBinary.Data.range28 n he (by omega) (by omega)
