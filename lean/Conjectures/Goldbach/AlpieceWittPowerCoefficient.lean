import Mathlib.RingTheory.WittVector.Basic

/-!
Witt 向量的第零个系数与自然数幂。
题源为 Levent Alpöge、匿名合作者与 Claude 的 part10，M44320.lean。
原名 w332148 对应 AlpieceWittPowerCoefficient。此处独立使用环同态重证。
-/

/-- 先取幂再取第零个系数，等于先取第零个系数再取幂。 -/

theorem Conjectures.Goldbach.AlpieceWittPowerCoefficient : (by
  classical
  exact
    ∀ {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
        (m : ℕ), (w ^ m).coeff 0 = w.coeff 0 ^ m) := by
  intro p hp S hS w m
  -- 第零个系数按定义就是环同态 constantCoeff 的值，故保自然数幂。
  exact map_pow WittVector.constantCoeff w m
