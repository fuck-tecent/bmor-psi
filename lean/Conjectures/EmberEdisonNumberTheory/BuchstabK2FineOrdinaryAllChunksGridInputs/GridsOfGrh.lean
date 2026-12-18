import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound


/-!
# Validity of all five shared prime grids from the upstream GRH premise

Lines 357-368 of `BuchstabSwitchingK2/FiniteSlabs/OrdAuditChunks/OrdinaryAllChunks.lean`
(upstream commit `9cd39507d69a9b9029674950f834f6fdfc7be926`), copied verbatim.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

theorem all5_grids_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValid SharedDataInternal.sharedGrid16 285 ∧
    PrimeGridValid SharedDataInternal.sharedGrid8 603 ∧
    PrimeGridValid SharedDataInternal.sharedGrid4 458 ∧
    PrimeGridValid SharedDataInternal.sharedGrid2 590 ∧
    PrimeGridValid sharedGridExt1 1201 := by
  have hPsi : PsiSchoenfeldBound19 := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  exact ⟨sharedGrid16_all_valid,
         sharedGrid8_all_valid_of_psi hPsi,
         sharedGrid4_all_valid_of_psi hPsi,
         sharedGrid2_all_valid_of_psi hPsi hGRH,
         sharedGridExt1_all_valid_of_psi hPsi hGRH⟩

end BuchstabSwitchingK2.FiniteSlabs
