import Mathlib

theorem Conjectures.Goldbach.FctValuation : (by
  classical
  exact
    ∀ (u v w : ℤ) (k : ℕ), 7 ≤ k → w ≠ 0 → u^2 + v^3 = w^k →
    let E : WeierstrassCurve ℤ := ⟨0,0,0,3*v,2*u⟩
    IsCoprime u v → ∀ p : ℕ, p.Prime → 3 < p → (p : ℤ) ∣ w → ¬ (p : ℤ) ∣ E.c₄) := by
  intro u v w k hk _ he E hc p hp h3 hw hd
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := fun h => by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h
    omega
  have ht : ¬ (p : ℤ) ∣ 3 := fun h => by
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) h
    omega
  have eq : E.c₄ = -(2^4 * 3^2 * v) := by
    simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [eq, dvd_neg] at hd
  have hv := (hP.dvd_or_dvd hd).resolve_left (fun h =>
    (hP.dvd_or_dvd h).elim (fun hh => h2 (hP.dvd_of_dvd_pow hh))
      (fun hh => ht (hP.dvd_of_dvd_pow hh)))
  have hu : (p : ℤ) ∣ u^2 := by
    rw [show u^2 = w^k - v^3 by linear_combination he]
    exact dvd_sub (dvd_pow hw (by omega)) (dvd_pow hv (by decide))
  exact hP.not_unit (hc.isUnit_of_dvd' (hP.dvd_of_dvd_pow hu) hv)
