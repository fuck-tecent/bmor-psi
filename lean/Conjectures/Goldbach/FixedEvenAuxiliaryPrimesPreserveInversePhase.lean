import Mathlib

open Finset

theorem Conjectures.Goldbach.FixedEvenAuxiliaryPrimesPreserveInversePhase : (by
  classical
  exact ∀ (a z b c w p₀ p₁ : ℕ),
    0 < a → 0 < z → 0 < b → 0 < c → 0 < w →
    p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
    (p₀*p₁*z).Coprime a → p₀.Coprime z →
    ((p₁*z*b).Coprime (p₀*c) ↔ p₀.Coprime b ∧ p₁.Coprime c ∧ (z*b).Coprime c) ∧
    ((p₁*z*b).Coprime (p₀*c) →
      (∃ u v : ℕ, Nat.ModEq (p₀*c) (u*(p₁*z*b)) 1 ∧ Nat.ModEq c (v*(z*b)) 1) ∧
      ∀ u v : ℕ, Nat.ModEq (p₀*c) (u*(p₁*z*b)) 1 → Nat.ModEq c (v*(z*b)) 1 →
        Nat.ModEq (p₀*c) (a*p₀*p₁*w*u) (p₀*a*w*v)) ∧
    (∀ d : ℕ, (∃ k : ℕ, d ∣ a^k) → (d ∣ p₀*p₁*w ↔ d ∣ w))) := by
  intro a z b c w p₀ p₁ _ _ _ _ _ hp₀ hp₁ hneq ha hz
  have hp := (Nat.coprime_primes hp₀ hp₁).mpr hneq
  have hiff : (p₁*z*b).Coprime (p₀*c) ↔ p₀.Coprime b ∧ p₁.Coprime c ∧ (z*b).Coprime c := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, mul_assoc p₁ z b, Nat.coprime_mul_iff_left]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨⟨hp,hz⟩,h.1⟩,h.2⟩
  refine ⟨hiff, ?_, ?_⟩
  · intro h
    have inv (m n : ℕ) (h : m.Coprime n) : ∃ u : ℕ, Nat.ModEq n (u*m) 1 := by
      refine ⟨((m:ZMod n)⁻¹).val, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
      exact ZMod.val_inv_mul h
    obtain ⟨u,hu⟩ := inv _ _ h
    obtain ⟨v,hv⟩ := inv _ _ (hiff.mp h).2.2
    refine ⟨⟨u,v,hu,hv⟩, ?_⟩
    intro i j hi hj
    have he : Nat.ModEq c (p₁*i) j := by
      have h₁ := (hi.of_mul_left p₀).mul_left j
      have h₂ := hj.mul_left (p₁*i)
      rw [mul_one] at h₁ h₂
      rw [show j * (i * (p₁*z*b)) = p₁*i*(j*(z*b)) by ring] at h₁
      exact h₂.symm.trans h₁
    have ht := (he.mul_left (a*w)).mul_left' p₀
    rw [show a*p₀*p₁*w*i = p₀*(a*w*(p₁*i)) by ring,
        show p₀*a*w*j = p₀*(a*w*j) by ring]
    exact ht
  · rintro d ⟨k,hk⟩
    have h := (Nat.coprime_mul_iff_left.mp ha).1
    have hd : d.Coprime (p₀*p₁) := (h.symm.pow_left k).of_dvd_left hk
    exact ⟨hd.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
