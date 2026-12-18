import Conjectures.TriangleLogSaving.SM12.Defs

open Filter Metric MeasureTheory Set Real
open scoped Topology
noncomputable section
namespace Mesh12.Jensen

def Test (D : Set ℂ) (w : ℂ → ℂ) : Prop :=
  Continuous w ∧ HasCompactSupport w ∧
  (∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, w z ≠ 0 → closedBall z ρ ⊆ D) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ z u : ℂ, ‖u‖ ≤ 1 →
    ‖w (z+u)+w (z-u)-2*w z‖ ≤ C * ‖u‖^2)

open scoped Classical in
def trace (D : Set ℂ) (w f : ℂ → ℂ) :=
  ∑ᶠ z : ℂ, if z ∈ D then (analyticOrderNatAt f z : ℂ)*w z else 0

def rate (D : Set ℂ) (w : ℂ → ℂ) (f : ℂ → ℂ) := ‖trace D w f‖^2

def cost (D : Set ℂ) (f g : ℂ → ℂ) :=
  ∫ z in D, |log ‖f z‖ - log ‖g z‖|

end Mesh12.Jensen
