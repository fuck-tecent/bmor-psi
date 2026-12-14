import Mathlib

theorem Conjectures.Goldbach.FctBad : (by
  classical
  exact
    ∀ (u v w : ℤ) (k : ℕ), 7 ≤ k → w ≠ 0 → u^2 + v^3 = w^k →
    let E : WeierstrassCurve ℤ := ⟨0,0,0,3*v,2*u⟩
    ∀ p : ℕ, p.Prime → 3 < p → ((p : ℤ) ∣ E.Δ ↔ (p : ℤ) ∣ w)) := by
  intro u v w k hk hw h E p hp hp3
  have hΔ : E.Δ = -1728*w^k := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (-1728:ℤ) * h
  rw [hΔ]
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hd
    rcases hpz.dvd_or_dvd hd with h1 | h1
    · exfalso
      have h2 : (p:ℤ) ∣ 1728 := (dvd_neg).mp h1
      have h3 : p ∣ 1728 := by exact_mod_cast h2
      have h4 : p ∣ 12^3 := by norm_num; exact h3
      have h5 : p ∣ 2^2 * 3 := by norm_num; exact hp.dvd_of_dvd_pow h4
      rcases (Nat.Prime.dvd_mul hp).mp h5 with h6 | h6
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h6)
        omega
      · have := Nat.le_of_dvd (by norm_num) h6
        omega
    · exact hpz.dvd_of_dvd_pow h1
  · intro hd
    exact dvd_mul_of_dvd_right (dvd_pow hd (by omega)) _
