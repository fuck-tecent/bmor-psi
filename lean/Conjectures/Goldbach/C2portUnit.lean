import Mathlib

theorem Conjectures.Goldbach.C2portUnit : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.degree < n → ∀ P, M n P → Irreducible P → IsCoprime h P) := by
  intro K _ _ _ q M n h h0 hd P hM hI
  obtain ⟨hmonic, hdeg⟩ := hM
  apply IsCoprime.symm
  apply (Irreducible.coprime_iff_not_dvd hI).mpr
  intro hdiv
  have hle := Polynomial.degree_le_of_dvd hdiv h0
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg] at hle
  exact hd.not_ge hle
