import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.Disp
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveFinal
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.Spectral

namespace TwinSwitch.Sieve

theorem rectUpper : RectUpper :=
  rectUpper_of_distribution (Disp.rectangleDistribution ETwo.spectralInput)

end TwinSwitch.Sieve
