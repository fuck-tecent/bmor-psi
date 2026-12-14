import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-! We use the ordinary Rosser weights and totient mass of
`PortWangSieveS1BaseCountLowerPremise.SieveLayers`. The inclusive cutoff
`d` corresponds to its strict cutoff `d + 1`. -/

noncomputable section
namespace Wang2.Reverse

open Finset Dyadic2k.RI

def mass (b : Bool) (d : ℕ) (P : Finset ℕ) : ℝ :=
  oddTotientMass (d+1) (rosserArithmeticWeight P (d+1) b)

end Wang2.Reverse
