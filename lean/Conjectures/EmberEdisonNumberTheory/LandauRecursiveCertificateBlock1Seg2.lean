import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact four-field certificate for the 32 alpha cells 256 through 287 of the
Landau recursive certificate at the canonical parameters 1200, 300 and 160.

The two archived 16-cell equalities are combined with the archived range
additivity law.  No per-cell integer replay is redone in this module. -/
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg2 :
    Landau.recursiveCertificateDataRange 1200 300 160 256 32 =
      ⟨25744261525754, 10875227884174, 7586535178786, 32⟩ := by
  have split := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.1 1200 300 160 256
  calc
    _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 256 16)
          (Landau.recursiveCertificateDataRange 1200 300 160 272 16) := split 16 16
    _ = _ := by rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells256Through271, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells272Through287] <;> rfl
