import Mathlib

noncomputable section
namespace OrdinaryTailInput
open Filter Topology

def gap (X : ℝ) (m : ℕ) : ℝ :=
  1 - Real.log ((m.primeFactors.sup id : ℕ) : ℝ) / Real.log X

def tail (X a : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ Nat.smoothNumbers (⌊X ^ a⌋₊ + 1) then 0 else 1

def dev (X a : ℝ) (n : ℕ) : ℂ :=
  ((tail X a n + Real.log a : ℝ) : ℂ)

def hits (X u v : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 (⌊X⌋₊ - 1 - 1),
    if gap X n < u ∧ gap X (n+1) < v then (1:ℝ) else 0) / X

def cost (X : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 (⌊X⌋₊ - 1 - 1),
    (max 0 (3/28 - gap X n - gap X (n+1)))^2) / X

def pairLaw : Prop :=
  ∀ u v : ℝ, 0 < u → u ≤ 3/28 → 0 < v → v ≤ 3/28 →
    Tendsto (fun X => hits X u v) atTop (𝓝 (Real.log (1-u) * Real.log (1-v)))

end OrdinaryTailInput
