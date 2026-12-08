import Mathlib

-- This verification attempt carries a kernel certificate.
private theorem gaussPrimeOfNatAbs (z : GaussianInt) (hz : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    exact hz.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu)
  · intro a b ha
    have hmul : a.norm.natAbs * b.norm.natAbs = z.norm.natAbs := by
      rw [ha, Zsqrtd.norm_mul, Int.natAbs_mul]
    by_cases h₁ : a.norm.natAbs = 1
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h₁)
    by_cases h₂ : b.norm.natAbs = 1
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h₂)
    exact (Nat.not_prime_of_mul_eq hmul h₁ h₂ hz).elim

theorem Conjectures.Cuts.Refute9e17cb660b5af46aa42b20b3 : ¬ (by
    classical
    exact ∀ (a b : ℤ) (z w : GaussianInt), 1 ≤ a → 1 ≤ b → Prime z → Prime w →
      0 < z.re → 0 < z.im → 0 < w.re → 0 < w.im → z + w = (⟨a, b⟩ : GaussianInt) →
      Even (a + b) ∧ 2 ≤ a ∧ 2 ≤ b) := by
  intro h
  let z : GaussianInt := ⟨1, 1⟩
  let w : GaussianInt := ⟨1, 2⟩
  have hz : Prime z := by
    apply gaussPrimeOfNatAbs
    change (2 : ℕ).Prime
    decide
  have hw : Prime w := by
    apply gaussPrimeOfNatAbs
    change (5 : ℕ).Prime
    decide
  have hsum : z + w = (⟨2, 3⟩ : GaussianInt) := rfl
  have he := (h 2 3 z w (by norm_num) (by norm_num) hz hw
    (by decide) (by decide) (by decide) (by decide) hsum).1
  exact (by decide : ¬ Even ((2 : ℤ) + 3)) he
