import Mathlib

theorem Conjectures.Goldbach.IntervalPairCount : (by
    classical
    exact ∀ (y : ℕ) (c : ℤ), |c| ≤ 2 * (y : ℤ) + 1 →
      (Finset.Icc (-(y : ℤ)) y |>.filter (fun a : ℤ => |c - a| ≤ (y : ℤ))).card =
        2 * y + 1 - c.natAbs) := by
  intro y c hc
  have hset : (Finset.Icc (-(y : ℤ)) y).filter (fun a : ℤ => |c - a| ≤ (y : ℤ)) =
      Finset.Icc (max (-(y : ℤ)) (c - y)) (min (y : ℤ) (c + y)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, abs_le, max_le_iff, le_min_iff]
    omega
  rw [hset, Int.card_Icc]
  have h1 : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
  omega
