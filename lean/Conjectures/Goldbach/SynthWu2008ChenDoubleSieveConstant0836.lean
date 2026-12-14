import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuRawCertified

theorem Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε → ε < (418 : ℝ) / 1000 →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (((418 : ℝ) / 1000) - ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        (((Finset.Ico 2 N).filter (fun p : ℕ =>
            Nat.Prime p ∧ (N - p).primeFactorsList.length ≤ 2)).card : ℝ)) := by
  exact WuRawCertified.frozen
