import Mathlib

theorem Conjectures.Goldbach.ExploreDyadic2kSingularSeriesConstancy : (letI := Classical.propDecidable;
∀ (k₁ k₂ P : ℕ), 1 ≤ k₁ → 1 ≤ k₂ → 3 ≤ P →
  let sing : ℕ → ℝ := fun N =>
    2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)));
  sing (2 ^ k₁) = sing (2 ^ k₂) ∧
  sing (2 ^ k₁) = 2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
    (1 - 1 / (((p : ℝ) - 1) ^ 2)))) := by
  classical
  intro k₁ k₂ P _ _ _
  have empty (k : ℕ) [DecidablePred (fun p : ℕ => Nat.Prime p ∧ p ∣ 2^k)] :
      (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ 2^k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hI, hPrime, hPow⟩ := Finset.mem_filter.mp hp
    have h2 := Nat.le_of_dvd (by decide : 0 < 2) (hPrime.dvd_of_dvd_pow hPow)
    have h3 := (Finset.mem_Icc.mp hI).1
    omega
  dsimp only
  simp only [empty, Finset.prod_empty, mul_one, and_self]
