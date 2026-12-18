import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact four-field certificate for the 32 alpha cells 192 through 223 of the
Landau recursive certificate at the canonical parameters 1200, 300 and 160.

The two archived 16-cell equalities are combined with the archived range
additivity law.  No per-cell integer replay is redone in this module. -/
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg0 :
    Landau.recursiveCertificateDataRange 1200 300 160 192 32 =
      ⟨26885694736544, 9997839916149, 5369758437640, 32⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 192
  calc
    _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 192 16)
          (Landau.recursiveCertificateDataRange 1200 300 160 208 16) := split 16 16
    _ = _ := by rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells192Through207, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells208Through223] <;> rfl
