import Mathlib
import Main
import Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach.Assembly

theorem Conjectures.Goldbach.ExploreCentralWindowType2ParityBreakingGoldbach : (letI := Classical.propDecidable;
∀ (N₁ : ℕ), 16 ≤ N₁ →
  (∀ (N : ℕ), N₁ ≤ N →
    let B : ℝ := (N : ℝ) ^ ((17 : ℝ) / 100);
    let A : ℝ := (N : ℝ) ^ ((9 : ℝ) / 50);
    let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
    let sing : ℝ :=
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)));
    let T_II : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter (fun n : ℕ =>
      (∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)) ∧
      ¬ Nat.Prime n ∧
      (∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A) ∧
      Nat.Prime (2 * N - n));
    (T_II.card : ℝ) ≤ ((23 : ℝ) / 10) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N →
      let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      ((1 : ℝ) / 100) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        (((Finset.Icc N (2 * N - 2)).filter
          (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (2 * N - p))).card : ℝ)) :=
  Conjectures.Goldbach.ExploreCentralWindowType2.main_of_grh LFunction_eq_zero_re
