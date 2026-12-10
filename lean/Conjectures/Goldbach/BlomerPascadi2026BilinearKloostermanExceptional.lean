import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FrozenAllModuli

theorem Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional : (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (c M N : ℕ) (α β : ℕ → ℂ), 1 ≤ c → 1 ≤ M → M ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → 1 ≤ N → N ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → (∀ m : ℕ, ‖α m‖ ≤ 1) → (∀ n : ℕ, ‖β n‖ ≤ 1) → let S_kl : ℕ → ℕ → ℂ := fun m n => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℂ) * (x : ℂ) + (n : ℂ) * ((ZMod.val ((x : ZMod c)⁻¹) : ℕ) : ℂ)) / (c : ℂ))); ‖∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m c), ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n c), α m * β n * S_kl m n‖ ≤ C * (c : ℝ) ^ ((47 : ℝ) / 32 + ε)) := by
  apply BlomerPascadiResearch.frozen_of_critical_square
  intro ε hε _
  obtain ⟨C,hC,h⟩ := BlomerPascadiResearch.all_moduli_square_box hε
  refine ⟨C,hC,?_⟩
  intro c a b hc ha hb
  simpa using h c a b hc ha hb
