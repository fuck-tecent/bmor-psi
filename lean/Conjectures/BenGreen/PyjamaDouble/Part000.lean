import Conjectures.BenGreen.PyjamaDouble.Defs

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)












namespace OMA.Port25

open Complex Set Pointwise

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def DoubleExponentialBound : Prop :=
  ∃ C : ℝ, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, (minCopies ε : ℝ) ≤ Real.exp (Real.exp (ε ^ (-C)))

end OMA.Port25
