import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell416
import Conjectures.EmberEdisonNumberTheory.LandauCertCell417
import Conjectures.EmberEdisonNumberTheory.LandauCertCell418
import Conjectures.EmberEdisonNumberTheory.LandauCertCell419
import Conjectures.EmberEdisonNumberTheory.LandauCertCell420
import Conjectures.EmberEdisonNumberTheory.LandauCertCell421
import Conjectures.EmberEdisonNumberTheory.LandauCertCell422
import Conjectures.EmberEdisonNumberTheory.LandauCertCell423
import Conjectures.EmberEdisonNumberTheory.LandauCertCell424
import Conjectures.EmberEdisonNumberTheory.LandauCertCell425
import Conjectures.EmberEdisonNumberTheory.LandauCertCell426
import Conjectures.EmberEdisonNumberTheory.LandauCertCell427
import Conjectures.EmberEdisonNumberTheory.LandauCertCell428
import Conjectures.EmberEdisonNumberTheory.LandauCertCell429
import Conjectures.EmberEdisonNumberTheory.LandauCertCell430
import Conjectures.EmberEdisonNumberTheory.LandauCertCell431

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells416Through431 : (Landau.recursiveCertificateDataRange 1200 300 160 416 16 = ⟨10854146225092, 6240985970963, 8446238300961, 16⟩) := by
  have h416n2 : Landau.recursiveCertificateDataRange 1200 300 160 416 2 = ⟨1370286771583, 775084895254, 1017120517073, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 416 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 416 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 417 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 416 1 1
      _ = ⟨1370286771583, 775084895254, 1017120517073, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell416, Conjectures.EmberEdisonNumberTheory.LandauCertCell417]; rfl
  have h418n2 : Landau.recursiveCertificateDataRange 1200 300 160 418 2 = ⟨1366520787404, 776489250055, 1028010693268, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 418 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 418 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 419 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 418 1 1
      _ = ⟨1366520787404, 776489250055, 1028010693268, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell418, Conjectures.EmberEdisonNumberTheory.LandauCertCell419]; rfl
  have h420n2 : Landau.recursiveCertificateDataRange 1200 300 160 420 2 = ⟨1362470751968, 777935573751, 1038716133936, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 420 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 420 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 421 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 420 1 1
      _ = ⟨1362470751968, 777935573751, 1038716133936, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell420, Conjectures.EmberEdisonNumberTheory.LandauCertCell421]; rfl
  have h422n2 : Landau.recursiveCertificateDataRange 1200 300 160 422 2 = ⟨1358793437067, 779466764016, 1049852444020, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 422 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 422 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 423 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 422 1 1
      _ = ⟨1358793437067, 779466764016, 1049852444020, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell422, Conjectures.EmberEdisonNumberTheory.LandauCertCell423]; rfl
  have h424n2 : Landau.recursiveCertificateDataRange 1200 300 160 424 2 = ⟨1355105748698, 781012497256, 1061108608440, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 424 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 424 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 425 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 424 1 1
      _ = ⟨1355105748698, 781012497256, 1061108608440, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell424, Conjectures.EmberEdisonNumberTheory.LandauCertCell425]; rfl
  have h426n2 : Landau.recursiveCertificateDataRange 1200 300 160 426 2 = ⟨1350716160371, 782205857809, 1072161797874, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 426 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 426 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 427 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 426 1 1
      _ = ⟨1350716160371, 782205857809, 1072161797874, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell426, Conjectures.EmberEdisonNumberTheory.LandauCertCell427]; rfl
  have h428n2 : Landau.recursiveCertificateDataRange 1200 300 160 428 2 = ⟨1347398152035, 783851166845, 1083982976810, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 428 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 428 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 429 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 428 1 1
      _ = ⟨1347398152035, 783851166845, 1083982976810, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell428, Conjectures.EmberEdisonNumberTheory.LandauCertCell429]; rfl
  have h430n2 : Landau.recursiveCertificateDataRange 1200 300 160 430 2 = ⟨1342854415966, 784939965977, 1095285129540, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 430 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 430 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 431 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 430 1 1
      _ = ⟨1342854415966, 784939965977, 1095285129540, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell430, Conjectures.EmberEdisonNumberTheory.LandauCertCell431]; rfl
  have h416n4 : Landau.recursiveCertificateDataRange 1200 300 160 416 4 = ⟨2736807558987, 1551574145309, 2045131210341, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 416 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 416 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 418 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 416 2 2
      _ = ⟨2736807558987, 1551574145309, 2045131210341, 4⟩ := by rw [h416n2, h418n2]; rfl
  have h420n4 : Landau.recursiveCertificateDataRange 1200 300 160 420 4 = ⟨2721264189035, 1557402337767, 2088568577956, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 420 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 420 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 422 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 420 2 2
      _ = ⟨2721264189035, 1557402337767, 2088568577956, 4⟩ := by rw [h420n2, h422n2]; rfl
  have h424n4 : Landau.recursiveCertificateDataRange 1200 300 160 424 4 = ⟨2705821909069, 1563218355065, 2133270406314, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 424 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 424 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 426 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 424 2 2
      _ = ⟨2705821909069, 1563218355065, 2133270406314, 4⟩ := by rw [h424n2, h426n2]; rfl
  have h428n4 : Landau.recursiveCertificateDataRange 1200 300 160 428 4 = ⟨2690252568001, 1568791132822, 2179268106350, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 428 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 428 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 430 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 428 2 2
      _ = ⟨2690252568001, 1568791132822, 2179268106350, 4⟩ := by rw [h428n2, h430n2]; rfl
  have h416n8 : Landau.recursiveCertificateDataRange 1200 300 160 416 8 = ⟨5458071748022, 3108976483076, 4133699788297, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 416 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 416 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 420 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 416 4 4
      _ = ⟨5458071748022, 3108976483076, 4133699788297, 8⟩ := by rw [h416n4, h420n4]; rfl
  have h424n8 : Landau.recursiveCertificateDataRange 1200 300 160 424 8 = ⟨5396074477070, 3132009487887, 4312538512664, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 424 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 424 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 428 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 424 4 4
      _ = ⟨5396074477070, 3132009487887, 4312538512664, 8⟩ := by rw [h424n4, h428n4]; rfl
  have h416n16 : Landau.recursiveCertificateDataRange 1200 300 160 416 16 = ⟨10854146225092, 6240985970963, 8446238300961, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 416 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 416 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 424 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 416 8 8
      _ = ⟨10854146225092, 6240985970963, 8446238300961, 16⟩ := by rw [h416n8, h424n8]; rfl
  exact h416n16
