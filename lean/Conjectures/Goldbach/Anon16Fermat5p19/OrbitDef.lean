import Conjectures.Goldbach.Anon16Fermat5p19.LogNorm
import Conjectures.Goldbach.Anon16Fermat5p19.OrbitIdeal
import Conjectures.Goldbach.Anon16Fermat5p19.OrbitUnit
namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
variable {K : Type*} [Field K] [NumberField K]

def logTheta (J : IntIdeal K) (s : ℂ) (p : ℝ × logSpace K) :=
  Complex.exp (↑p.1*s) * (coneTheta (liftJ J) (Real.exp p.1) p.2 - 1)

end
end Fermat519.Mixed
