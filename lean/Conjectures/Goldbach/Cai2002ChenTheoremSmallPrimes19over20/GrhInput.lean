import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP

namespace CaiGrhInput

/-- Instantiation of `CaiGrhPrimeAP.GrhPsiHyp` from the verified GRH module `Main`
and the verified progression discrepancy module `Conjectures.Goldbach.GrhProgressionError`. -/
theorem grhPsiHyp_proved : CaiGrhPrimeAP.GrhPsiHyp :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

end CaiGrhInput
