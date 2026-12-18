import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells520Through522.Cell520
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells520Through522.Cell521
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells520Through522.Cell522

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells520Through522 :
    Landau.recursiveCertificateDataRange 1200 300 160 520 3 = ⟨1700593445165, 1270760759691, 2675660416087, 3⟩ := by
  have split := Landau.recursiveCertificateDataRange_add 1200 300 160 520
  have h1 := Landau.CertificateCells520Through522.cell520
  have h2 : Landau.recursiveCertificateDataRange 1200 300 160 520 2 = ⟨1134919787897, 846904752972, 1778648369642, 2⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 520 1)
            (Landau.recursiveCertificateDataRange 1200 300 160 521 1) := split 1 1
      _ = _ := by rw [h1, Landau.CertificateCells520Through522.cell521] <;> rfl
  have h3 : Landau.recursiveCertificateDataRange 1200 300 160 520 3 = ⟨1700593445165, 1270760759691, 2675660416087, 3⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 520 2)
            (Landau.recursiveCertificateDataRange 1200 300 160 522 1) := split 2 1
      _ = _ := by rw [h2, Landau.CertificateCells520Through522.cell522] <;> rfl
  exact h3
