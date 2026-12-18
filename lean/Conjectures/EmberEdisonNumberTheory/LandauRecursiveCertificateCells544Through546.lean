import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through546.Cell544
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through546.Cell545
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through546.Cell546

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells544Through546 :
    Landau.recursiveCertificateDataRange 1200 300 160 544 3 = ⟨1596669204790, 1296565963810, 3050834672621, 3⟩ := by
  have split := Landau.recursiveCertificateDataRange_add 1200 300 160 544
  have h1 := Landau.CertificateCells544Through546.cell544
  have h2 : Landau.recursiveCertificateDataRange 1200 300 160 544 2 = ⟨1066163211051, 864186325140, 2028320979139, 2⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 544 1)
            (Landau.recursiveCertificateDataRange 1200 300 160 545 1) := split 1 1
      _ = _ := by rw [h1, Landau.CertificateCells544Through546.cell545] <;> rfl
  have h3 : Landau.recursiveCertificateDataRange 1200 300 160 544 3 = ⟨1596669204790, 1296565963810, 3050834672621, 3⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 544 2)
            (Landau.recursiveCertificateDataRange 1200 300 160 546 1) := split 2 1
      _ = _ := by rw [h2, Landau.CertificateCells544Through546.cell546] <;> rfl
  exact h3
