import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell352
import Conjectures.EmberEdisonNumberTheory.LandauCertCell353
import Conjectures.EmberEdisonNumberTheory.LandauCertCell354
import Conjectures.EmberEdisonNumberTheory.LandauCertCell355
import Conjectures.EmberEdisonNumberTheory.LandauCertCell356
import Conjectures.EmberEdisonNumberTheory.LandauCertCell357
import Conjectures.EmberEdisonNumberTheory.LandauCertCell358
import Conjectures.EmberEdisonNumberTheory.LandauCertCell359
import Conjectures.EmberEdisonNumberTheory.LandauCertCell360
import Conjectures.EmberEdisonNumberTheory.LandauCertCell361
import Conjectures.EmberEdisonNumberTheory.LandauCertCell362
import Conjectures.EmberEdisonNumberTheory.LandauCertCell363
import Conjectures.EmberEdisonNumberTheory.LandauCertCell364
import Conjectures.EmberEdisonNumberTheory.LandauCertCell365
import Conjectures.EmberEdisonNumberTheory.LandauCertCell366
import Conjectures.EmberEdisonNumberTheory.LandauCertCell367

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells352Through367 : (Landau.recursiveCertificateDataRange 1200 300 160 352 16 = ⟨11787324001938, 5894307333573, 6030669370073, 16⟩) := by
  have h352n2 : Landau.recursiveCertificateDataRange 1200 300 160 352 2 = ⟨1485281496865, 732142517776, 726525276892, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 352 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 352 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 353 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 352 1 1
      _ = ⟨1485281496865, 732142517776, 726525276892, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell352, Conjectures.EmberEdisonNumberTheory.LandauCertCell353]; rfl
  have h354n2 : Landau.recursiveCertificateDataRange 1200 300 160 354 2 = ⟨1481927658536, 733497865250, 734139522913, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 354 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 354 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 355 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 354 1 1
      _ = ⟨1481927658536, 733497865250, 734139522913, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell354, Conjectures.EmberEdisonNumberTheory.LandauCertCell355]; rfl
  have h356n2 : Landau.recursiveCertificateDataRange 1200 300 160 356 2 = ⟨1478642222932, 734939817634, 741832485860, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 356 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 356 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 357 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 356 1 1
      _ = ⟨1478642222932, 734939817634, 741832485860, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell356, Conjectures.EmberEdisonNumberTheory.LandauCertCell357]; rfl
  have h358n2 : Landau.recursiveCertificateDataRange 1200 300 160 358 2 = ⟨1474904170548, 735953658256, 749598975981, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 358 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 358 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 359 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 358 1 1
      _ = ⟨1474904170548, 735953658256, 749598975981, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell358, Conjectures.EmberEdisonNumberTheory.LandauCertCell359]; rfl
  have h360n2 : Landau.recursiveCertificateDataRange 1200 300 160 360 2 = ⟨1471720257587, 737548409481, 757437854719, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 360 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 360 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 361 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 360 1 1
      _ = ⟨1471720257587, 737548409481, 757437854719, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell360, Conjectures.EmberEdisonNumberTheory.LandauCertCell361]; rfl
  have h362n2 : Landau.recursiveCertificateDataRange 1200 300 160 362 2 = ⟨1468433666130, 738741614103, 765675905259, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 362 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 362 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 363 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 362 1 1
      _ = ⟨1468433666130, 738741614103, 765675905259, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell362, Conjectures.EmberEdisonNumberTheory.LandauCertCell363]; rfl
  have h364n2 : Landau.recursiveCertificateDataRange 1200 300 160 364 2 = ⟨1464913454962, 740029926717, 773686690401, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 364 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 364 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 365 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 364 1 1
      _ = ⟨1464913454962, 740029926717, 773686690401, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell364, Conjectures.EmberEdisonNumberTheory.LandauCertCell365]; rfl
  have h366n2 : Landau.recursiveCertificateDataRange 1200 300 160 366 2 = ⟨1461501074378, 741453524356, 781772658048, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 366 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 366 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 367 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 366 1 1
      _ = ⟨1461501074378, 741453524356, 781772658048, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell366, Conjectures.EmberEdisonNumberTheory.LandauCertCell367]; rfl
  have h352n4 : Landau.recursiveCertificateDataRange 1200 300 160 352 4 = ⟨2967209155401, 1465640383026, 1460664799805, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 352 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 352 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 354 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 352 2 2
      _ = ⟨2967209155401, 1465640383026, 1460664799805, 4⟩ := by rw [h352n2, h354n2]; rfl
  have h356n4 : Landau.recursiveCertificateDataRange 1200 300 160 356 4 = ⟨2953546393480, 1470893475890, 1491431461841, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 356 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 356 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 358 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 356 2 2
      _ = ⟨2953546393480, 1470893475890, 1491431461841, 4⟩ := by rw [h356n2, h358n2]; rfl
  have h360n4 : Landau.recursiveCertificateDataRange 1200 300 160 360 4 = ⟨2940153923717, 1476290023584, 1523113759978, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 360 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 360 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 362 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 360 2 2
      _ = ⟨2940153923717, 1476290023584, 1523113759978, 4⟩ := by rw [h360n2, h362n2]; rfl
  have h364n4 : Landau.recursiveCertificateDataRange 1200 300 160 364 4 = ⟨2926414529340, 1481483451073, 1555459348449, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 364 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 364 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 366 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 364 2 2
      _ = ⟨2926414529340, 1481483451073, 1555459348449, 4⟩ := by rw [h364n2, h366n2]; rfl
  have h352n8 : Landau.recursiveCertificateDataRange 1200 300 160 352 8 = ⟨5920755548881, 2936533858916, 2952096261646, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 352 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 352 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 356 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 352 4 4
      _ = ⟨5920755548881, 2936533858916, 2952096261646, 8⟩ := by rw [h352n4, h356n4]; rfl
  have h360n8 : Landau.recursiveCertificateDataRange 1200 300 160 360 8 = ⟨5866568453057, 2957773474657, 3078573108427, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 360 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 360 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 364 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 360 4 4
      _ = ⟨5866568453057, 2957773474657, 3078573108427, 8⟩ := by rw [h360n4, h364n4]; rfl
  have h352n16 : Landau.recursiveCertificateDataRange 1200 300 160 352 16 = ⟨11787324001938, 5894307333573, 6030669370073, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 352 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 352 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 360 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 352 8 8
      _ = ⟨11787324001938, 5894307333573, 6030669370073, 16⟩ := by rw [h352n8, h360n8]; rfl
  exact h352n16
