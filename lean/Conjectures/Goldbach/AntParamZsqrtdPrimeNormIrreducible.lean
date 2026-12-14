import Mathlib

theorem Conjectures.Goldbach.AntParamZsqrtdPrimeNormIrreducible : (by
  classical
  exact ∀ (d : ℤ) (z : Zsqrtd d),
    z.norm.natAbs.Prime → Irreducible z) := by
  intro d z hz
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at hz
    exact Nat.not_prime_one hz
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hz
    rcases hz with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
