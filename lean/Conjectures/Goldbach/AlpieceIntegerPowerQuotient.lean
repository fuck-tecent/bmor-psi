import Mathlib

theorem Conjectures.Goldbach.AlpieceIntegerPowerQuotient : (by
  classical
  exact
    ∀ {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ), u ^ z = u ^ z.toNat / u ^ (-z).toNat) := by
  intro L _ u hu z
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hu]
  congr 1
  omega
