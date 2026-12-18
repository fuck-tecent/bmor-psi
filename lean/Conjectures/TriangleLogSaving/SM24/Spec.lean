import Conjectures.TriangleLogSaving.SM24.Defs

noncomputable section
namespace Mesh24

def Clear (q : ℝ) (Z : ℂ → ℂ) (x : ℝ) : Prop :=
  ∀ u : ℝ, |u-x| ≤ 2/q^21 → Z (u:ℂ) ≠ 0

def DiskBound (q a c L : ℝ) (Z Y : ℂ → ℂ) : Prop :=
  ∀ d r : ℝ, |d-c| + r ≤ a + 1/q^4 → 1/1000000 ≤ r → r ≤ 1/10000 →
    Clear q Z (d-r) → Clear q Z (d+r) →
    (∀ z : ℂ, ‖z-(d:ℂ)‖ = r → Z z ≠ 0 ∧ Y z ≠ 0) ∧
    diskSum Z (fun _ => 1) d r = diskSum Y (fun _ => 1) d r ∧
    ‖diskSum Z (smooth a c L) d r - diskSum Y (smooth a c L) d r‖ ≤ 1

def WeightBound (q a c L : ℝ) : Prop :=
  ∀ z : ℂ, (|z.im| ≤ 1/q^22 → |z.re-c| ≤ a + 1/q^4 →
     ‖w a c L z - smooth a c L z‖ ≤ 1000 / q^8) ∧
    (|z.re-c| > a → w a c L z = 0)

def Counted (q c : ℝ) (Z : ℂ → ℂ) : Prop :=
  ∃ A : Finset ℂ,
    (∀ z : ℂ, |z.re-c| ≤ 7 → |z.im| ≤ 1/10000 → Z z = 0 → z ∈ A) ∧
    (A.card:ℝ) ≤ 1000*q^16 ∧
    (∑ z ∈ A, (analyticOrderNatAt Z z : ℝ)) ≤ 1000*q^16

end Mesh24
