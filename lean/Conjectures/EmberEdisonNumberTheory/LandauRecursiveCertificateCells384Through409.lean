import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409

private theorem landau384Until388 : Landau.recursiveCertificateDataRange 1200 300 160 384 4 = ⟨2855864681921, 1507870057431, 1727697486354, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 2 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 2) (Landau.recursiveCertificateDataRange 1200 300 160 386 2) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells384Part385, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells386Part387] <;> rfl

private theorem landau384Until390 : Landau.recursiveCertificateDataRange 1200 300 160 384 6 = ⟨4278532523126, 2263933500230, 2605294797786, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 4 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 4) (Landau.recursiveCertificateDataRange 1200 300 160 388 2) = _
  rw [landau384Until388, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells388Part389] <;> rfl

private theorem landau384Until392 : Landau.recursiveCertificateDataRange 1200 300 160 384 8 = ⟨5697302911405, 3021199911445, 3492042946195, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 6 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 6) (Landau.recursiveCertificateDataRange 1200 300 160 390 2) = _
  rw [landau384Until390, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells390Part391] <;> rfl

private theorem landau384Until394 : Landau.recursiveCertificateDataRange 1200 300 160 384 10 = ⟨7112468389865, 3779760609001, 4388262607418, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 8 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 8) (Landau.recursiveCertificateDataRange 1200 300 160 392 2) = _
  rw [landau384Until392, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells392Part393] <;> rfl

private theorem landau384Until396 : Landau.recursiveCertificateDataRange 1200 300 160 384 12 = ⟨8524104853116, 4539718825115, 5294047316294, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 10 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 10) (Landau.recursiveCertificateDataRange 1200 300 160 394 2) = _
  rw [landau384Until394, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells394Part395] <;> rfl

private theorem landau384Until398 : Landau.recursiveCertificateDataRange 1200 300 160 384 14 = ⟨9932012279170, 5301119067950, 6209274857492, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 12 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 12) (Landau.recursiveCertificateDataRange 1200 300 160 396 2) = _
  rw [landau384Until396, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells396Part397] <;> rfl

private theorem landau384Until400 : Landau.recursiveCertificateDataRange 1200 300 160 384 16 = ⟨11336256673378, 6063814591081, 7134281759267, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 14 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 14) (Landau.recursiveCertificateDataRange 1200 300 160 398 2) = _
  rw [landau384Until398, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells398Part399] <;> rfl

private theorem landau384Until402 : Landau.recursiveCertificateDataRange 1200 300 160 384 18 = ⟨12736836823510, 6827824298958, 8069173163354, 18⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 16 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 16) (Landau.recursiveCertificateDataRange 1200 300 160 400 2) = _
  rw [landau384Until400, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells400Part401] <;> rfl

private theorem landau384Until404 : Landau.recursiveCertificateDataRange 1200 300 160 384 20 = ⟨14133623789327, 7593284902193, 9013810181089, 20⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 18 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 18) (Landau.recursiveCertificateDataRange 1200 300 160 402 2) = _
  rw [landau384Until402, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells402Part403] <;> rfl

private theorem landau384Until406 : Landau.recursiveCertificateDataRange 1200 300 160 384 22 = ⟨15526454330272, 8360073339691, 9968280919290, 22⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 20 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 20) (Landau.recursiveCertificateDataRange 1200 300 160 404 2) = _
  rw [landau384Until404, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells404Part405] <;> rfl

private theorem landau384Until408 : Landau.recursiveCertificateDataRange 1200 300 160 384 24 = ⟨16915843426573, 9128198721930, 10933221079892, 24⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 22 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 22) (Landau.recursiveCertificateDataRange 1200 300 160 406 2) = _
  rw [landau384Until406, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells406Part407] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through409 : Landau.recursiveCertificateDataRange 1200 300 160 384 26 = ⟨18301277031431, 9897688479452, 11908220585585, 26⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 24 2).trans ?_
  change Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 24) (Landau.recursiveCertificateDataRange 1200 300 160 408 2) = _
  rw [landau384Until408, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells408Part409] <;> rfl
