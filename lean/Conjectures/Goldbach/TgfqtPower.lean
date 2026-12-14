import Mathlib

theorem Conjectures.Goldbach.TgfqtPower : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    ∀ (P : Polynomial K) (a : ℕ), P.Monic → Irreducible P → 0 < a → L (P^a) = P.natDegree) := by
  classical
  intro K _ _ q L P a hP iP ha
  unfold L
  rw [finsum_eq_single _ P]
  · exact if_pos ⟨hP, iP, a, ha, rfl⟩
  · intro Q hne
    apply if_neg
    rintro ⟨hQ, iQ, b, hb, he⟩
    have hd : Q ∣ P ^ a := he.symm ▸ dvd_pow_self Q hb.ne'
    exact hne (Polynomial.eq_of_monic_of_associated hQ hP
      (iQ.associated_of_dvd iP (iQ.prime.dvd_of_dvd_pow hd)))
