import Mathlib

theorem Conjectures.Goldbach.PortSwitchedTripleFactorization : (by
  classical
  exact
    ∀ (q r s q' r' s' : ℕ) (y : ℝ),
      q.Prime → r.Prime → q'.Prime → r'.Prime → s'.Prime →
      (q : ℝ) ≤ y → y < (r' : ℝ) → y < (s' : ℝ) →
      q * r * s = q' * r' * s' →
      q = q' ∧ ((r = r' ∧ s = s') ∨ (r = s' ∧ s = r'))) := by
  intro q r s q' r' s' y hq hr hq' hr' hs' hqy hyr hys h
  have hqr : q ≠ r' := by
    intro e
    have : (q : ℝ) = r' := by exact_mod_cast e
    linarith
  have hqs : q ≠ s' := by
    intro e
    have : (q : ℝ) = s' := by exact_mod_cast e
    linarith
  have hdq : q ∣ q' * r' * s' := by
    rw [← h, mul_assoc]
    exact dvd_mul_right _ _
  have hqq : q = q' := by
    rcases (Nat.Prime.dvd_mul hq).mp hdq with h1 | h1
    · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hq hq').mp h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hr').mp h2) hqr
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hs').mp h1) hqs
  refine ⟨hqq, ?_⟩
  subst hqq
  have h' : r * s = r' * s' := by
    have h2 : q * (r * s) = q * (r' * s') := by rw [← mul_assoc, ← mul_assoc]; exact h
    exact Nat.eq_of_mul_eq_mul_left hq.pos h2
  have hdr : r ∣ r' * s' := by
    rw [← h']
    exact dvd_mul_right _ _
  rcases (Nat.Prime.dvd_mul hr).mp hdr with h1 | h1
  · have e := (Nat.prime_dvd_prime_iff_eq hr hr').mp h1
    subst e
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos h'⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hr hs').mp h1
    subst e
    refine Or.inr ⟨rfl, ?_⟩
    rw [mul_comm r' r] at h'
    exact Nat.eq_of_mul_eq_mul_left hr.pos h'
