import Conjectures.Goldbach.Zaharescu1995HeilbronnAlphaNSquared4over7.GrhBurgessLemma

theorem Conjectures.Goldbach.Zaharescu1995HeilbronnAlphaNSquared4over7 : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧
    ∀ α : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        ∃ m : ℤ, |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤ C * (N : ℝ) ^ (-((4 : ℝ) / 7) + ε)) := by
  apply ZaharescuReduction.from_coset_estimates
  · intro δ hδ
    exact ZaharescuGrhBurgess.squareCosetBound (by positivity)
  · intro δ hδ
    have hη : 0 < δ / 4 := by positivity
    obtain ⟨R, hR⟩ := ZaharescuAppendix.shifted_square_cosets_eventually hη
    apply ZaharescuLattice.shiftedSquareCosetBound_of_eventual hη.le (R := R) (C := 1) one_pos
    simpa only [one_mul] using hR
