import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Exceptional

theorem Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow : (by
  classical
  exact (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (k : ℕ) (δ ε : ℝ), 2 ≤ k → 0 < δ → δ ≤ 1 / (k : ℝ) → 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H : ℕ, H₀ ≤ H → Even H →
          ∀ (M : Fin k → ℝ) (Δ : ℝ), 2 ≤ Δ → (∀ i, (H : ℝ) ^ δ ≤ M i) →
            let prod := fun m : Fin k → Fin H => ∏ i, (m i : ℕ)
            let tuples := (Finset.univ : Finset (Fin k → Fin H)).filter (fun m =>
              (∀ i, 0 < (m i : ℕ) ∧ M i ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ M i * Δ) ∧
                prod m < H ∧ (H - prod m).Prime)
            |∑ m ∈ tuples, ∏ i, (ArithmeticFunction.moebius (m i) : ℝ)| ≤
              C * ((H : ℝ) * (max 1 (Real.log Δ)) ^ (k - 1) /
                (Real.log (H : ℝ)) ^ (1 + (k : ℝ) / 2 - ε))) := by
  intro hGRH k δ ε hk hδ _ hε hε1
  have hq : GoldbachQuasiRh.q7f (1 / 2) := by
    intro q inst χ s _ _ hs hz
    refine le_of_not_gt fun h => hGRH q χ s h (Or.inr ?_) hz
    intro he
    subst s
    norm_num at hs
  obtain ⟨C,hC,H₀,h₀,hbound⟩ :=
    ShiftedPrimeWindow.finish hq k (by omega) δ ε hδ hε hε1
  refine ⟨C,hC,H₀,h₀,?_⟩
  intro H hH heven M Δ hΔ hM
  dsimp only
  rw [ShiftedPrimeWindow.sum_windows_eq H M Δ]
  exact hbound H hH heven M Δ hΔ hM
