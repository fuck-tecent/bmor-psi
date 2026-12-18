import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Gs05CyclicOrder : (by
  classical
  exact
    ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i < n, h i ∈ Set.Icc (0:ℝ) 2) → let T := fun h x y z : ℝ => (y+z+(h+3)*x-x^2)/6; let A := fun u : ℕ → ℝ => fun i : ℕ => T (h i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n)); ∀ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) → ∀ v : ℕ → ℝ, (∀ i < n, v i ∈ Set.Icc (0:ℝ) 1) → (∀ i < n, u i ≤ v i) → ∀ i < n, A u i ≤ A v i) := by
  intro n h hh
  dsimp only
  intro u hu v hv huv i hi
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hp := huv ((i+30) % n) (Nat.mod_lt _ hn)
  have hm := huv ((i+n-30) % n) (Nat.mod_lt _ hn)
  have hc : 0 ≤ h i + 3 - u i - v i := by
    linarith only [(hh i hi).1, (hu i hi).2, (hv i hi).2]
  have hd := mul_nonneg (sub_nonneg.mpr (huv i hi)) hc
  linarith only [hp, hm, hd]
