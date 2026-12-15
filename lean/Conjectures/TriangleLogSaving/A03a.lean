import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.TriangleLogSaving.A03a : (∀ (C : ℕ → ℝ) (B : ℝ) (N h : ℕ), 0 ≤ B → N < 2*h → h ≤ N →
 (∀ j ≤ N, |C j| ≤ B * (N : ℝ)^2) → |(C N - C (N-h)) / (h : ℝ)| ≤ 4*B*N) := by
  intro C B N h hB hN _ bound
  have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hn : (N : ℝ) ≤ 2 * h := by exact_mod_cast hN.le
  have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ B * (N : ℝ) by positivity)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  obtain ⟨a, b⟩ := abs_le.mp (bound N le_rfl)
  obtain ⟨c, d⟩ := abs_le.mp (bound (N-h) (Nat.sub_le _ _))
  constructor <;> linarith
