import Mathlib

theorem Conjectures.Goldbach.ExploreMertensTotientDensityToAverageCoprimePairs : (letI := Classical.propDecidable;
((1 : ℝ) / 2 < 6 / Real.pi ^ 2 ∧ 6 / Real.pi ^ 2 < 2 / 3) ∧ (∀ (N : ℕ) (E : ℝ), 1 ≤ N → E ≤ (1 / 10) * (N : ℝ) ^ 2 → (3 / Real.pi ^ 2) * (N : ℝ) ^ 2 - E ≤ Finset.sum (Finset.Icc 1 N) (fun n => (Nat.totient n : ℝ)) → (1 : ℝ) / 5 < 3 / Real.pi ^ 2 - 1 / 10 ∧ 3 / Real.pi ^ 2 - 1 / 10 ≤ (Finset.sum (Finset.Icc 1 N) (fun n => (Nat.totient n : ℝ))) / (N : ℝ) ^ 2)) := by
  have h3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have h315 : Real.pi < 3.15 := Real.pi_lt_d2
  have hπ2pos : (0:ℝ) < Real.pi^2 := by positivity
  have hπ2_gt9 : (9:ℝ) < Real.pi^2 := by nlinarith
  have hπ2_lt10 : Real.pi^2 < 10 := by nlinarith
  have hπ2_lt12 : Real.pi^2 < 12 := by nlinarith
  constructor
  · constructor
    · rw [lt_div_iff₀ hπ2pos]
      nlinarith
    · rw [div_lt_iff₀ hπ2pos]
      nlinarith
  · intro N E hN hE hsum
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN2 : (0:ℝ) < (N:ℝ)^2 := by positivity
    constructor
    · have hlt : (3:ℝ)/10 < 3/Real.pi^2 := by
        rw [lt_div_iff₀ hπ2pos]
        nlinarith
      linarith
    · rw [le_div_iff₀ hN2]
      have heq : (3/Real.pi^2 - 1/10) * (N:ℝ)^2 = (3/Real.pi^2)*(N:ℝ)^2 - (1/10)*(N:ℝ)^2 := by ring
      rw [heq]
      linarith
