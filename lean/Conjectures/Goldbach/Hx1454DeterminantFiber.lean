import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

-- Statement from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- Independent proof for goldbach-19-8, PathArithmetic.lean (a1e203b0).

theorem Conjectures.Goldbach.Hx1454DeterminantFiber : (by
  classical
  exact
    ∀ U V a b c d : ℤ, (IsCoprime U V) → (U * b - V * a = U * d - V * c) → ∃! m : ℤ, a - c = U * m ∧ b - d = V * m) := by
  intro U V a b c d huv h
  obtain ⟨s, t, hst⟩ := huv
  refine ⟨s * (a - c) + t * (b - d), ⟨?_, ?_⟩, ?_⟩
  · linear_combination -(a - c) * hst - t * h
  · linear_combination -(b - d) * hst + s * h
  · rintro m ⟨ha, hb⟩
    rw [ha, hb]
    linear_combination -m * hst
