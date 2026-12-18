import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells336Through351

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact four-field certificate for the 32 alpha cells 320 through 351 of the
Landau recursive certificate at the canonical parameters 1200, 300 and 160.

The two archived 16-cell equalities are combined with the archived range
additivity law.  No per-cell integer replay is redone in this module. -/
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg4 :
    Landau.recursiveCertificateDataRange 1200 300 160 320 32 =
      ⟨24204885016559, 11536184623440, 10641886510397, 32⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 320
  calc
    _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 320 16)
          (Landau.recursiveCertificateDataRange 1200 300 160 336 16) := split 16 16
    _ = _ := by rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells336Through351] <;> rfl
