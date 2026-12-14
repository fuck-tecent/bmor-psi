import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4SiegelLowerBound
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LandauSiegelToStandardBVCanonicalSmoothing
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem rawLandauSiegelLowerBound : RawLandauSiegelLowerBound := by
  intro η hη
  obtain ⟨c, hc, hbound⟩ :=
    Bombieri1965Theorem4.exists_uniform_quadratic_LFunction_one_lower_bound η hη
  exact ⟨c, hc, fun q _ χ hprim hquad hχ => hbound q χ hprim hχ hquad⟩

theorem nonprincipalPrimitivePsiSiegelWalfiszSource :
    NonprincipalPrimitivePsiSiegelWalfiszSource :=
  nonprincipalPrimitivePsiSiegelWalfiszSource_of_rawLandauSiegelLowerBound
    rawLandauSiegelLowerBound standardBVCanonicalSmoothing_contDiff
    standardBVCanonicalSmoothing_nonneg standardBVCanonicalSmoothing_support
    standardBVCanonicalSmoothing_mass_one

theorem standardBombieriVinogradov :
    MathlibNt.SieveTheory.BombieriVinogradov.StandardBombieriVinogradov :=
  standardBombieriVinogradov_of_nonprincipalPrimitivePsi
    nonprincipalPrimitivePsiSiegelWalfiszSource

theorem richert418 : Richert418BombieriVinogradov :=
  richert418_of_nonprincipalPrimitivePsi nonprincipalPrimitivePsiSiegelWalfiszSource

end AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
