import Mathlib

/-- 素数幂整除中消去与 p 互素的因子 d ^ m。 -/
theorem Conjectures.Goldbach.AlpiecePrimePowerCancellation : (by
  classical
  exact
    ∀ {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
        (X : ℤ), ((p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X)) := by
  intro p d hp hpd k m X
  have hc : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    apply IsCoprime.pow
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  constructor
  · intro h
    exact hc.dvd_of_dvd_mul_left h
  · intro h
    exact Dvd.dvd.mul_left h _
