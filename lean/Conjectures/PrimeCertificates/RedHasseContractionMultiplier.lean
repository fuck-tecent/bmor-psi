import Mathlib

theorem Conjectures.PrimeCertificates.RedHasseContractionMultiplier : (by
  classical
  exact
    ∃ P : ℕ, ∀ p ≥ P, ∀ k q : ℕ, Nat.Prime p → Nat.Prime q →
      |((k:ℝ)*q) - (p+1:ℝ)| ≤ 2*Real.sqrt p →
        (k = 2 → p^4 < q^5) ∧
        (p^3 ≤ q^5 → q^5 ≤ p^4 → p ≤ (2*k)^5 ∧ k^5 ≤ 32*p^2)) := by
  refine ⟨1025, ?_⟩
  intro p hp k q hp' _ h
  have h0 := hp'.pos
  have hP : (1025 : ℝ) ≤ p := by exact_mod_cast hp
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hs : 4 * Real.sqrt p ≤ p := by nlinarith [sq_nonneg (Real.sqrt p - 4)]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hb : p ≤ 2*k*q := by
    exact_mod_cast (show (p:ℝ) ≤ 2*k*q by linarith)
  have hc : k*q ≤ 2*p := by
    exact_mod_cast (show (k:ℝ)*q ≤ 2*p by linarith)
  have hlow : p^5 ≤ (2*k)^5 * q^5 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hb 5
  have hhigh : k^5*q^5 ≤ 32*p^5 := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hc 5).trans (by rw [mul_pow]; norm_num)
  constructor
  · rintro rfl
    by_contra! ht
    have hz := Nat.mul_le_mul_left ((2*2)^5) ht
    have hw := Nat.mul_lt_mul_of_pos_right (show 1024 < p by omega) (pow_pos h0 4)
    linarith only [hlow, hz, hw]
  · intro h3 h4
    constructor
    · apply Nat.le_of_mul_le_mul_right _ (pow_pos h0 4)
      calc
        _ = p^5 := by ring
        _ ≤ _ := hlow.trans (Nat.mul_le_mul_left _ h4)
    · apply Nat.le_of_mul_le_mul_right _ (pow_pos h0 3)
      calc
        _ ≤ _ := (Nat.mul_le_mul_left (k^5) h3).trans hhigh
        _ = _ := by ring
