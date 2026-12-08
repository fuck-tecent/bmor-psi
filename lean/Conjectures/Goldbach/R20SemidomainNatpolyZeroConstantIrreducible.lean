import Mathlib

theorem Conjectures.Goldbach.R20SemidomainNatpolyZeroConstantIrreducible : (by
    classical
    exact ∀ (f : Polynomial ℕ), f.coeff 0 = 0 → Irreducible f → f = Polynomial.X) := by
  intro f h0 hf
  -- A zero constant term means X divides f.
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
  rcases hf.isUnit_or_isUnit rfl with hX | hg
  · exact absurd hX Polynomial.not_isUnit_X
  · -- The only unit of ℕ[X] is 1.
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hg
    rw [Nat.isUnit_iff] at hr
    subst hr
    simp
