import Conjectures.Tfc.Tf081.GroundDefs

/- Adapted from Tf082SmoothTests.GroundProfile for a variable kernel order. -/
open MeasureTheory Metric Set Function Filter Topology Real TF082Q
noncomputable section
namespace TF081

def scaled (k e s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X) (j : ℕ) :=
  Real.log (quotient (k j) (e j) (s j) (profile e u y j)) / (k j * (e j)^2)

def data (a b : ℝ) (k e s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X) :=
  ∀ j, 1/2 ≤ k j ∧ k j ≤ 2 ∧ 0 < e j ∧ e j < 1/2 ∧ a ≤ s j ∧ s j ≤ b ∧
    tuple (k j) (e j) (s j) (u j) ∧ TF082.centered (fun x => u j (y j+x))

end TF081
