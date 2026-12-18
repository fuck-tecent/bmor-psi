import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602.Cell600
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602.Cell601
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602.Cell602

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells600Through602 :
    Landau.recursiveCertificateDataRange 1200 300 160 600 3 = ⟨1279391536548, 1342256989003, 4160350326460, 3⟩ := by
  have split := Landau.recursiveCertificateDataRange_add 1200 300 160 600
  have h1 := Landau.CertificateCells600Through602.cell600
  have h2 : Landau.recursiveCertificateDataRange 1200 300 160 600 2 = ⟨854699046477, 894561365977, 2765357707270, 2⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 600 1)
            (Landau.recursiveCertificateDataRange 1200 300 160 601 1) := split 1 1
      _ = _ := by rw [h1, Landau.CertificateCells600Through602.cell601] <;> rfl
  have h3 : Landau.recursiveCertificateDataRange 1200 300 160 600 3 = ⟨1279391536548, 1342256989003, 4160350326460, 3⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 600 2)
            (Landau.recursiveCertificateDataRange 1200 300 160 602 1) := split 2 1
      _ = _ := by rw [h2, Landau.CertificateCells600Through602.cell602] <;> rfl
  exact h3
