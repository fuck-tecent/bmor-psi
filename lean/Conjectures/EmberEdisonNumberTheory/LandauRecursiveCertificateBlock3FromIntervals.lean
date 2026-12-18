import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock3FromIntervals :
  ∀ (h576 : Landau.recursiveCertificateDataRange 1200 300 160 576 96 = ⟨35237694153952, 43172536078601, 153567139971527, 96⟩)
  (h672 : Landau.recursiveCertificateDataRange 1200 300 160 672 32 = ⟨5453275781457, 14433922502700, 73775470584870, 32⟩)
  (h704 : Landau.recursiveCertificateDataRange 1200 300 160 704 64 = ⟨1234830066857, 28242086148695, 200252623056763, 23⟩),
  Landau.recursiveCertificateDataRange 1200 300 160 576 192 = ⟨41925800002266, 85848544729996, 427595233613160, 151⟩ := by
  intro h576 h672 h704
  have hTail704 : Landau.recursiveCertificateDataRange 1200 300 160 704 64 = ⟨1234830066857, 28242086148695, 200252623056763, 23⟩ := h704
  have hTail672 : Landau.recursiveCertificateDataRange 1200 300 160 672 96 = ⟨6688105848314, 42676008651395, 274028093641633, 55⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 672 32 64).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 672 32) (Landau.recursiveCertificateDataRange 1200 300 160 704 64) = _
    rw [h672, hTail704] <;> rfl
  have hTail576 : Landau.recursiveCertificateDataRange 1200 300 160 576 192 = ⟨41925800002266, 85848544729996, 427595233613160, 151⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 576 96 96).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 576 96) (Landau.recursiveCertificateDataRange 1200 300 160 672 96) = _
    rw [h576, hTail672] <;> rfl
  exact hTail576
