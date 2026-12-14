import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridDefs
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Fees

noncomputable section
namespace PM.Grid.Box

def cell (b : Box) : Cell :=
  ⟨(b.s:ℝ)/M, (b.S:ℝ)/M, (b.t:ℝ)/M, (b.T:ℝ)/M, (b.H:ℝ)/M⟩

end PM.Grid.Box
end
