import Conjectures.Goldbach.AcantCriticalS01

theorem Conjectures.Goldbach.AcantCriticalS11 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p], p.Prime → ∀ a d : ZMod p, d ≠ 0 → (Finset.range p).image (fun i => a+(i:ZMod p)*d) = Finset.univ) := by
  intro p _ hp a d hd
  have hcard := Conjectures.Goldbach.AcantCriticalS01 p p hp
    (Nat.le_of_lt (Nat.Prime.one_lt hp)) le_rfl a d hd
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [hcard, Finset.card_univ, ZMod.card p]
