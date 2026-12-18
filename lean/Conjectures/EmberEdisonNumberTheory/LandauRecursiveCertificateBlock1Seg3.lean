import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact four-field certificate for the 32 alpha cells 288 through 319 of the
Landau recursive certificate at the canonical parameters 1200, 300 and 160.

The two archived 16-cell equalities are combined with the archived range
additivity law.  No per-cell integer replay is redone in this module. -/
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg3 :
    Landau.recursiveCertificateDataRange 1200 300 160 288 32 =
      ⟨24998657949540, 11202831425778, 8991073711194, 32⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 288
  calc
    _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 288 16)
          (Landau.recursiveCertificateDataRange 1200 300 160 304 16) := split 16 16
    _ = _ := by rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells288Through303, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells304Through319] <;> rfl
