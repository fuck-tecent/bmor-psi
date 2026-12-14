import Conjectures.Erdos.P838.TreeParams

noncomputable section

namespace Erdos838.Poset.DenseTest

def correctionFactor (H : ℕ) (e : ℝ) : ℝ := 12 * H * e

end Erdos838.Poset.DenseTest

namespace Erdos838.Tree
open Poset Poset.DenseTest

def gridScale (H R j : ℕ) : ℕ := R * (R ^ (H + 1)) ^ j

theorem gridScale_succ (H R j : ℕ) : gridScale H R (j + 1) = gridScale H R j * R ^ (H + 1) := by
  unfold gridScale
  rw [pow_succ, mul_assoc]

theorem gridScale_mono (H : ℕ) {R : ℕ} (hR : 0 < R) : Monotone (gridScale H R) := by
  intro i j hij
  unfold gridScale
  exact Nat.mul_le_mul_left R (Nat.pow_le_pow_right (Nat.pow_pos hR) hij)

theorem gridScale_ge (H : ℕ) {R : ℕ} (hR : 0 < R) (j : ℕ) : R ≤ gridScale H R j := by
  simpa [gridScale] using gridScale_mono H hR (Nat.zero_le j)

def shiftError (H R : ℕ) : ℝ := 2 * Real.sqrt (11 * (H : ℝ)^2 / R) + (11 * (H : ℝ)^2 / R) * (1 + Real.log (H : ℝ))

structure DenseArithmetic (H R J : ℕ) (τ κ e : ℝ) : Prop where
  ratio : 4 ≤ R
  tau_pos : 0 < τ
  eps_pos : 0 < e
  eps_le : e ≤ 1
  bins : 2 * (1 / (R : ℝ) + 1 / (gridScale H R J : ℝ)^2) ≤ τ / 2
  shift : shiftError H R ≤ e^2 / 2 * (τ / 4)
  growth : Real.log (H : ℝ) < (1 + e^2 / 2)^J * (τ / 4)
  small : correctionFactor H e * Real.log (H : ℝ) ≤ 1
  tolerance : correctionFactor H e * (2 + Real.log (H : ℝ) - Real.log (correctionFactor H e * (τ / 4))) ≤ κ

end Erdos838.Tree
