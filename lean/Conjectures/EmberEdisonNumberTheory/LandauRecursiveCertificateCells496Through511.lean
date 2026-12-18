import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell496
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell497
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell498
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell499
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell500
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell501
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell502
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell503
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell504
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell505
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell506
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell507
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell508
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell509
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511.Cell510
import Conjectures.EmberEdisonNumberTheory.LandauCertCell511

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells496Through511 :
    Landau.recursiveCertificateDataRange 1200 300 160 496 16 = ⟨9431657159993, 6677077780752, 12975486976256, 16⟩ := by
  have split := Landau.recursiveCertificateDataRange_add 1200 300 160 496
  have h1 := Landau.CertificateCells496Through511.cell496
  have h2 : Landau.recursiveCertificateDataRange 1200 300 160 496 2 = ⟨1196631095165, 829863012018, 1560983045526, 2⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 1)
            (Landau.recursiveCertificateDataRange 1200 300 160 497 1) := split 1 1
      _ = _ := by rw [h1, Landau.CertificateCells496Through511.cell497] <;> rfl
  have h3 : Landau.recursiveCertificateDataRange 1200 300 160 496 3 = ⟨1793052323703, 1245208442164, 2347908216804, 3⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 2)
            (Landau.recursiveCertificateDataRange 1200 300 160 498 1) := split 2 1
      _ = _ := by rw [h2, Landau.CertificateCells496Through511.cell498] <;> rfl
  have h4 : Landau.recursiveCertificateDataRange 1200 300 160 496 4 = ⟨2388163107497, 1660980720051, 3138962957869, 4⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 3)
            (Landau.recursiveCertificateDataRange 1200 300 160 499 1) := split 3 1
      _ = _ := by rw [h3, Landau.CertificateCells496Through511.cell499] <;> rfl
  have h5 : Landau.recursiveCertificateDataRange 1200 300 160 496 5 = ⟨2981825341238, 2077038589827, 3934179862915, 5⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 4)
            (Landau.recursiveCertificateDataRange 1200 300 160 500 1) := split 4 1
      _ = _ := by rw [h4, Landau.CertificateCells496Through511.cell500] <;> rfl
  have h6 : Landau.recursiveCertificateDataRange 1200 300 160 496 6 = ⟨3574623408581, 2493395322697, 4734159684271, 6⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 5)
            (Landau.recursiveCertificateDataRange 1200 300 160 501 1) := split 5 1
      _ = _ := by rw [h5, Landau.CertificateCells496Through511.cell501] <;> rfl
  have h7 : Landau.recursiveCertificateDataRange 1200 300 160 496 7 = ⟨4166082134123, 2910172074107, 5538335928573, 7⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 6)
            (Landau.recursiveCertificateDataRange 1200 300 160 502 1) := split 6 1
      _ = _ := by rw [h6, Landau.CertificateCells496Through511.cell502] <;> rfl
  have h8 : Landau.recursiveCertificateDataRange 1200 300 160 496 8 = ⟨4756143755489, 3327316306335, 6346733407932, 8⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 7)
            (Landau.recursiveCertificateDataRange 1200 300 160 503 1) := split 7 1
      _ = _ := by rw [h7, Landau.CertificateCells496Through511.cell503] <;> rfl
  have h9 : Landau.recursiveCertificateDataRange 1200 300 160 496 9 = ⟨5344739305850, 3744752544907, 7159388867510, 9⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 8)
            (Landau.recursiveCertificateDataRange 1200 300 160 504 1) := split 8 1
      _ = _ := by rw [h8, Landau.CertificateCells496Through511.cell504] <;> rfl
  have h10 : Landau.recursiveCertificateDataRange 1200 300 160 496 10 = ⟨5932501267529, 4162533224685, 7976912794548, 10⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 9)
            (Landau.recursiveCertificateDataRange 1200 300 160 505 1) := split 9 1
      _ = _ := by rw [h9, Landau.CertificateCells496Through511.cell505] <;> rfl
  have h11 : Landau.recursiveCertificateDataRange 1200 300 160 496 11 = ⟨6518828834264, 4580667183095, 8798726189193, 11⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 10)
            (Landau.recursiveCertificateDataRange 1200 300 160 506 1) := split 10 1
      _ = _ := by rw [h10, Landau.CertificateCells496Through511.cell506] <;> rfl
  have h12 : Landau.recursiveCertificateDataRange 1200 300 160 496 12 = ⟨7103699793579, 4999136166756, 9624855941552, 12⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 11)
            (Landau.recursiveCertificateDataRange 1200 300 160 507 1) := split 11 1
      _ = _ := by rw [h11, Landau.CertificateCells496Through511.cell507] <;> rfl
  have h13 : Landau.recursiveCertificateDataRange 1200 300 160 496 13 = ⟨7687792689799, 5418018118797, 10455933709278, 13⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 12)
            (Landau.recursiveCertificateDataRange 1200 300 160 508 1) := split 12 1
      _ = _ := by rw [h12, Landau.CertificateCells496Through511.cell508] <;> rfl
  have h14 : Landau.recursiveCertificateDataRange 1200 300 160 496 14 = ⟨8270577829943, 5837379620144, 11291394483865, 14⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 13)
            (Landau.recursiveCertificateDataRange 1200 300 160 509 1) := split 13 1
      _ = _ := by rw [h13, Landau.CertificateCells496Through511.cell509] <;> rfl
  have h15 : Landau.recursiveCertificateDataRange 1200 300 160 496 15 = ⟨8851898305565, 6257092901339, 12131240601934, 15⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 14)
            (Landau.recursiveCertificateDataRange 1200 300 160 510 1) := split 14 1
      _ = _ := by rw [h14, Landau.CertificateCells496Through511.cell510] <;> rfl
  have h16 : Landau.recursiveCertificateDataRange 1200 300 160 496 16 = ⟨9431657159993, 6677077780752, 12975486976256, 16⟩ := by
    calc
      _ = Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 496 15)
            (Landau.recursiveCertificateDataRange 1200 300 160 511 1) := split 15 1
      _ = _ := by rw [h15, Conjectures.EmberEdisonNumberTheory.LandauCertCell511] <;> rfl
  exact h16
