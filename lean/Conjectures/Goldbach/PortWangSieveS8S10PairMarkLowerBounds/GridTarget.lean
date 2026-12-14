import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Meshes
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridDecode

open WangSieve Finset
open scoped Classical
noncomputable section
namespace PM.Grid

def interval (N m : ℕ) (a b : ℝ) : Finset ℕ :=
  m.primeFactors.filter (fun q => (N:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (N:ℝ)^b)

def ordered (N m : ℕ) (a A b B : ℝ) : Finset (ℕ × ℕ) :=
  (interval N m a A ×ˢ interval N m b B).filter fun z => z.1 < z.2

def whole (a A b B : ℝ) (N : ℕ) : ℝ :=
  (∑ p ∈ range N, if p ∈ primeInputs N ∧ hasSurvived N (N-p)
      then ((ordered N (N-p) a A b B).card:ℝ) else 0) / H N

structure Mesh.Inside (r : Mesh) (a A b B : ℝ) : Prop where
  left : a ≤ (r.x 0:ℝ)/M
  right : (r.x r.n:ℝ)/M ≤ A
  bottom : b ≤ (r.y 0:ℝ)/M
  top : (r.y r.n:ℝ)/M ≤ B

end PM.Grid
end
