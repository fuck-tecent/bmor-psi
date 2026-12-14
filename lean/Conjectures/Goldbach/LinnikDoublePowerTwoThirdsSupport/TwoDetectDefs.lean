import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMaskLemmas

/- TwoDetectDefs -/
section

/-! Nonnegative trigonometric polynomials detecting a level set.
The divisor weight accounts for all factorizations of each nonzero frequency. -/
namespace Lin2
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

structure Detector (N : ℕ) (A : Set ℝ) where
  val : ℝ → ℝ
  freq : Finset ℤ
  coeff : ℤ → ℂ
  zero_mem : 0 ∈ freq
  small : ∀ h ∈ freq, h.natAbs ≤ N
  nonneg : ∀ x, 0 ≤ val x
  detects : ∀ x ∈ A, 1 ≤ val x
  expansion : ∀ x : ℝ, (val x : ℂ) = ∑ h ∈ freq, coeff h * phase ((h:ℝ)*x)

def Detector.cost {N : ℕ} {A : Set ℝ} (P : Detector N A) (Z : ℕ) : ℝ :=
  (Z:ℝ)^2 * ‖P.coeff 0‖ + ∑ h ∈ P.freq, (h.natAbs.divisors.card:ℝ) * ‖P.coeff h‖

end
end Lin2

end
