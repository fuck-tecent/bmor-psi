import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

-- Statement from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- Independent proof for goldbach-19-8, PathArithmetic.lean (a1e203b0).

theorem Conjectures.Goldbach.Hx1454SharedDeterminant : (by
  classical
  exact
    ∀ x y q U V J U' V' J' p : ℤ, (IsCoprime U V) → (IsCoprime x q) → (IsCoprime y q) → (U * x - V * y = q * J) → (U' * x - V' * y = q * J') → ((p ∣ U ∧ p ∣ U') ∨ (p ∣ V ∧ p ∣ V')) → q * p ∣ U * V' - V * U') := by
  intro x y q U V J U' V' J' p huv hx hy h h' hp
  have hq : q ∣ U * V' - V * U' := by
    apply hx.symm.dvd_of_dvd_mul_left
    refine ⟨J * V' - V * J', ?_⟩
    linear_combination V' * h - V * h'
  obtain ⟨a, b, hab⟩ := huv
  rcases hp with ⟨hu, hu'⟩ | ⟨hv, hv'⟩
  · obtain ⟨s, t, hst⟩ := hy
    have hc : IsCoprime q U := by
      refine ⟨t - b * s * J, a * s * y + b * s * x, ?_⟩
      linear_combination s * y * hab + hst + b * s * h
    exact (hc.of_isCoprime_of_dvd_right hu).mul_dvd hq
      (dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hu' _))
  · obtain ⟨s, t, hst⟩ := hx
    have hc : IsCoprime q V := by
      refine ⟨t + a * s * J, b * s * x + a * s * y, ?_⟩
      linear_combination s * x * hab + hst - a * s * h
    exact (hc.of_isCoprime_of_dvd_right hv).mul_dvd hq
      (dvd_sub (dvd_mul_of_dvd_right hv' _) (dvd_mul_of_dvd_left hv _))
