import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Zsqrt2TotallyPositiveCharacterization : (by
    classical
    exact ∀ z : Zsqrtd 2,
      (0 < z.re ∧ 0 < z.norm) ↔
        (0 < (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 ∧
          0 < (z.re : ℝ) - (z.im : ℝ) * Real.sqrt 2)) := by
  classical
  intro z
  set a : ℝ := (z.re : ℝ)
  set b : ℝ := (z.im : ℝ) * Real.sqrt 2
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : (z.norm : ℝ) = (a + b) * (a - b) := by
    have hz : z.norm = z.re * z.re - 2 * (z.im * z.im) := by
      rw [Zsqrtd.norm_def]
      ring
    rw [hz]
    push_cast
    dsimp only [a, b]
    calc (z.re : ℝ) * (z.re : ℝ) - 2 * ((z.im : ℝ) * (z.im : ℝ))
        = (z.re : ℝ) * (z.re : ℝ) - (z.im : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by
            rw [hsq]
            ring
      _ = ((z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2) *
            ((z.re : ℝ) - (z.im : ℝ) * Real.sqrt 2) := by ring
  constructor
  · rintro ⟨hre, hn⟩
    have hreR : 0 < a := by change (0 : ℝ) < (z.re : ℝ); exact_mod_cast hre
    have hnR : 0 < (a + b) * (a - b) := by
      rw [← hnorm]
      exact_mod_cast hn
    constructor
    · by_contra hle
      have h1 : a + b ≤ 0 := not_lt.mp hle
      have h2 : 0 < a - b := by linarith only [hreR, h1]
      have h3 : (a + b) * (a - b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2.le
      linarith only [hnR, h3]
    · by_contra hle
      have h1 : a - b ≤ 0 := not_lt.mp hle
      have h2 : 0 < a + b := by linarith only [hreR, h1]
      have h3 : (a + b) * (a - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le h1
      linarith only [hnR, h3]
  · rintro ⟨h1, h2⟩
    have hreR : 0 < a := by linarith only [h1, h2]
    have hnR : 0 < (z.norm : ℝ) := by
      rw [hnorm]
      exact mul_pos h1 h2
    exact ⟨by exact_mod_cast (show (0 : ℝ) < (z.re : ℝ) from hreR), by exact_mod_cast hnR⟩
