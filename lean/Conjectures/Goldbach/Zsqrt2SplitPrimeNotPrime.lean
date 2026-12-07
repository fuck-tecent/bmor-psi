import Mathlib

theorem Conjectures.Goldbach.Zsqrt2SplitPrimeNotPrime : (by
    classical
    exact ∀ p : ℕ, p.Prime →
      (∃ z : Zsqrtd 2, z.norm = (p : ℤ)) → ¬ Prime (p : Zsqrtd 2)) := by
  intro p hp ⟨z, hz⟩ hprime
  -- p factors as z times its conjugate.
  have hfac : (p : Zsqrtd 2) = z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz]
    simp
  -- No multiple of p has norm p.
  have key : ∀ w : Zsqrtd 2, (p : Zsqrtd 2) ∣ w → w.norm = (p : ℤ) → False := by
    intro w ⟨v, hv⟩ hw
    have h1 : w.norm = (p : ℤ) * (p : ℤ) * v.norm := by
      rw [hv, Zsqrtd.norm_mul, Zsqrtd.norm_natCast]
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h2 : (p : ℤ) * v.norm = 1 := by
      have h3 : (p : ℤ) * ((p : ℤ) * v.norm) = (p : ℤ) * 1 := by
        rw [mul_one, ← mul_assoc, ← h1, hw]
      exact mul_left_cancel₀ hp0 h3
    have h4 : (p : ℤ) ∣ 1 := ⟨v.norm, h2.symm⟩
    have h5 : p ∣ 1 := by exact_mod_cast h4
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
  have hdvd : (p : Zsqrtd 2) ∣ z * star z := by
    rw [← hfac]
  rcases hprime.dvd_or_dvd hdvd with h | h
  · exact key z h hz
  · exact key (star z) h (by rw [Zsqrtd.norm_conj, hz])
