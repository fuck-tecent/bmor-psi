import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact four-field certificate for the 32 alpha cells 224 through 255 of the
Landau recursive certificate at the canonical parameters 1200, 300 and 160.

The two archived 16-cell equalities are combined with the archived range
additivity law.  No per-cell integer replay is redone in this module. -/
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg1 :
    Landau.recursiveCertificateDataRange 1200 300 160 224 32 =
      ⟨26429002002768, 10531970309699, 6389675278593, 32⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 224
  calc
    _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 224 16)
          (Landau.recursiveCertificateDataRange 1200 300 160 240 16) := split 16 16
    _ = _ := by rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells224Through239, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells240Through255] <;> rfl
