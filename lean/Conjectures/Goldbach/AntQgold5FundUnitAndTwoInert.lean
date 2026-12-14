import Mathlib

theorem Conjectures.Goldbach.AntQgold5FundUnitAndTwoInert : (by
  classical
  exact IsUnit (⟨0, 1⟩ : QuadraticAlgebra ℤ 1 1) ∧
    QuadraticAlgebra.norm (⟨0, 1⟩ : QuadraticAlgebra ℤ 1 1) = -1 ∧
    (∀ z : QuadraticAlgebra ℤ 1 1, (QuadraticAlgebra.norm z).natAbs ≠ 2) ∧
    Prime (⟨2, 0⟩ : QuadraticAlgebra ℤ 1 1)) := by
  have hz : ∀ x : ℤ, (2 : ℤ) ∣ x ↔ ((x : ZMod 2) = 0) := fun x => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  have hd : ∀ z : QuadraticAlgebra ℤ 1 1,
      (⟨2, 0⟩ : QuadraticAlgebra ℤ 1 1) ∣ z ↔ (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by
    intro z
    constructor
    · rintro ⟨c, rfl⟩
      simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
      exact ⟨⟨r, i⟩, by ext <;> simp [hr, hi, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]⟩
  have hab2 : ∀ n : ℤ, n.natAbs = 2 → n = 2 ∨ n = -2 := fun n hn => by omega
  refine ⟨⟨⟨⟨0, 1⟩, ⟨-1, 1⟩, ?_, ?_⟩, rfl⟩, ?_, ?_, ?_⟩
  · ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · rw [QuadraticAlgebra.norm_def]
    norm_num
  · intro z h
    rw [QuadraticAlgebra.norm_def] at h
    have key : ∀ p q : ZMod 4, p * p + 1 * p * q - 1 * q * q ≠ 2 ∧
        p * p + 1 * p * q - 1 * q * q ≠ -2 := by decide
    rcases hab2 _ h with h2 | h2
    · have h3 := congrArg (fun n : ℤ => (n : ZMod 4)) h2
      push_cast at h3
      exact (key _ _).1 (by simpa using h3)
    · have h3 := congrArg (fun n : ℤ => (n : ZMod 4)) h2
      push_cast at h3
      exact (key _ _).2 (by simpa using h3)
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg QuadraticAlgebra.re h
      simp at h1
    · intro hu
      have h1 := hu.map (QuadraticAlgebra.norm : QuadraticAlgebra ℤ 1 1 →* ℤ)
      rw [QuadraticAlgebra.norm_def, Int.isUnit_iff] at h1
      norm_num at h1
    · intro a b hab
      rw [hd] at hab
      rw [hd, hd]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hz] at hab ⊢
      push_cast at hab
      have key : ∀ p q r s : ZMod 2, p * r + 1 * q * s = 0 →
          p * s + q * r + 1 * q * s = 0 → (p = 0 ∧ q = 0) ∨ (r = 0 ∧ s = 0) := by decide
      exact key _ _ _ _ hab.1 hab.2
