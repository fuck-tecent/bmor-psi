import Mathlib

theorem Conjectures.Cuts.Refuteef5b4ba6e1c671c2441212b5 : ¬ (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∃ (r p q p' q' : ℕ), Nat.Prime r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime p' ∧ Nat.Prime q' ∧ (r : ℝ) ^ d ≤ (M : ℝ) ^ (4 / 7) ∧ p + q + 2 * r ^ d = M ∧ |(p : ℝ) - q| ≤ (M : ℝ) ^ (4 / 7) ∧ p' + q' = M + 2 * r ^ d ∧ |(p' : ℝ) - q'| ≤ (M : ℝ) ^ (4 / 7)) := by
  intro h
  dsimp only at h
  obtain ⟨C, hC, hM⟩ := h 2 le_rfl
  let M : ℕ := 2 * Nat.ceil C
  have hMeven : Even M := ⟨Nat.ceil C, by dsimp [M]; ring⟩
  have hMge : C ≤ (M : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (Nat.ceil C : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
    linarith
  obtain ⟨r, _, _, _, _, hr_pr, _, _, _, _, hr_le, _⟩ := hM M hMeven hMge
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.two_le
  have h47 : (4 / 7 : ℕ) = 0 := by norm_num
  rw [h47, pow_zero] at hr_le
  nlinarith
