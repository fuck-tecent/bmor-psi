import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetGlue
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetPrimesLemmaTwo
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetCount
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetNonvanishingMain
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetSizeBound
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetDivisibilityMain
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.DetEndpoint

/- Adapted from Peter W. Murphy, tenth-discriminant v1.3.0, DOI 10.5281/zenodo.23665245.
Source: determinant/formalization/ELEM/Main.lean. Apache-2.0; see the repository LICENSE.
Modified for the project toolchain, module layout, and reduced-form argument. -/

namespace ELEM

theorem impossible {d : ℕ} (h : AnalyticSetting d) : False :=
  false_of_analyticSetting Primes.lemmaTwoA Count.splitBound Count.auxPrime nonvanishing
    Size.sizeBound divisibilityBound Endpoint.endpoint h

end ELEM
