import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadic
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispRectOuter

namespace TwinSwitch.Disp

/-- Distribution of the prime rectangle for the three linked modulus factors. -/
theorem rectangleDistribution (hspec : ETwo.SpectralInput) : Sieve.RectangleDistribution :=
  rectangleDistribution_of_dyadic (dyadicHighDistribution hspec)

end TwinSwitch.Disp
