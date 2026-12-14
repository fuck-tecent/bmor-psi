import Mathlib

theorem Conjectures.Goldbach.PortLargePrimeDivisorCutoffCount : (by
  classical
  exact
    ∀ (N : ℕ) (t : ℝ) (S : Finset ℕ), 2 ≤ N → 0 < t →
      S ⊆ N.primeFactors →
      (∀ p ∈ S, (N : ℝ) ^ t ≤ p) →
      (S.card : ℝ) ≤ 1 / t) := by
  intro N t S hN ht hS hcut
  have hn : (1 : ℝ) < N := Nat.one_lt_cast.mpr hN
  have hd : (∏ p ∈ S, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd N)
  rw [le_div_iff₀ ht, mul_comm, ← Real.rpow_le_rpow_left_iff hn, Real.rpow_one,
    Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Finset.prod_const]
  refine (Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg N) t) hcut).trans ?_
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega : 0 < N) hd)
