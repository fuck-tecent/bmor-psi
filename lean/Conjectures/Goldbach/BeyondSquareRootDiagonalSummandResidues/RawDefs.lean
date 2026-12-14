import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag

noncomputable section
open Finset GreenTao Filter

def rawErr (r n : ℕ) : ℝ :=
  (r : ℝ) * (∑ p ∈ (range (n + 1)).filter
    (fun p => p ≠ n - p ∧ p % r = (n - p) % r), theta p * theta (n - p)) -
    ∑ p ∈ range (n + 1), theta p * theta (n - p)

def cutErr (m r n : ℕ) : ℝ :=
  (r : ℝ) * (∑ p ∈ range (n + 1),
    if p % r = (n - p) % r then truncTheta m p * truncTheta m (n - p) else 0) -
    ∑ p ∈ range (n + 1), truncTheta m p * truncTheta m (n - p)

def unitPairs (w s : ℕ) := ((unitsOf (gtW w)) ×ˢ (unitsOf (gtW w))).filter
  (fun z => (z.1 + z.2) % gtW w = s % gtW w)

end
end GBDiag
