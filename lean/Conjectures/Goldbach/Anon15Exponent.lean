import Mathlib

theorem Conjectures.Goldbach.Anon15Exponent : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Finite G] (M : ℕ), (∀ x : G, addOrderOf x ≤ M) → ∀ x : G, (Finset.Icc 1 M).lcm id • x = 0) := by
  classical
  intro G _ _ M hM x
  have hpos : 0 < addOrderOf x := addOrderOf_pos x
  have h1 : 1 ≤ addOrderOf x := by omega
  have hmem : addOrderOf x ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨h1, hM x⟩
  have hdvd : addOrderOf x ∣ (Finset.Icc 1 M).lcm id := Finset.dvd_lcm hmem
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
