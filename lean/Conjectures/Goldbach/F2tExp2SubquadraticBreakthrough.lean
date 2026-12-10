import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.ThreeDirCollapse

theorem Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough :
    ∀ (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∀ (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (let muK : Polynomial (ZMod 2) → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0; let monicPoly : (d : ℕ) → (Fin d → ZMod 2) → Polynomial (ZMod 2) := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); |(1 / (2 : ℝ) ^ n) * ((∑ c : Fin n → ZMod 2, ∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ)|) ≤ ε / (n : ℝ) ^ 2 := by
  intro L hL h hinj ε hε
  obtain ⟨N0, hN0⟩ := F2tQ4b1.full_space_corr_subquadratic L hL h hinj ε hε
  refine ⟨N0, fun n hn => ?_⟩
  have hmain := hN0 n hn
  have hmu_eq : ∀ F : Polynomial (ZMod 2),
      (@ite ℤ (Squarefree F) (Classical.propDecidable _)
        ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial (ZMod 2)) _ _ _ F).card) 0) =
      Char2Chowla.Part27a1.muK F := by
    intro F
    unfold Char2Chowla.Part27a1.muK
    by_cases hsf : Squarefree F
    · rw [ite_eq_left hsf, ite_eq_left hsf]
      congr 1
      exact F2tQ4b1.normalizedFactors_card_eq_of_inst _ _ F
    · rw [ite_eq_right hsf, ite_eq_right hsf]
  simpa only [hmu_eq, F2tQ4b1.monicPolyF2] using hmain
