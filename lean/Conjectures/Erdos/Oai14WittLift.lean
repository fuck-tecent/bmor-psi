import Mathlib

theorem Conjectures.Erdos.Oai14WittLift : (by
  classical
  exact
    ∀ (p s : ℕ) (u v : ℤ), p.Prime → 1 ≤ s → (↑p : ℤ)^s ∣ u-v → (↑p : ℤ)^(s+1) ∣ u^p-v^p) := by
  intro p s u v hp hs h
  have h₁ : (p : ℤ) ∣ u - v := by simpa only [pow_one] using (pow_dvd_pow (p : ℤ) hs).trans h
  have aux (n : ℕ) : (p : ℤ)^(s+1) ∣
      (u^(n+1) - v^(n+1)) - ((n : ℤ)+1) * (u-v) * v^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₂ : (p : ℤ)^(s+1) ∣ (u-v) * (u^(n+1) - v^(n+1)) := by
        rw [pow_succ]
        exact mul_dvd_mul h (h₁.trans (sub_dvd_pow_sub_pow u v (n+1)))
      convert dvd_add (dvd_mul_of_dvd_left ih v) h₂ using 1
      push_cast
      simp only [pow_succ]
      ring
  have h₃ := aux (p-1)
  rw [Nat.sub_add_cancel hp.pos, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos] at h₃
  have h₄ : (p : ℤ)^(s+1) ∣ (p : ℤ) * (u-v) * v^(p-1) := by
    rw [pow_succ', mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left h _)
  exact (dvd_sub_left h₄).mp h₃
