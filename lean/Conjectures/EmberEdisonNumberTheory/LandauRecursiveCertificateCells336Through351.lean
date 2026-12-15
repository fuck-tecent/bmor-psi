import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell336
import Conjectures.EmberEdisonNumberTheory.LandauCertCell337
import Conjectures.EmberEdisonNumberTheory.LandauCertCell338
import Conjectures.EmberEdisonNumberTheory.LandauCertCell339
import Conjectures.EmberEdisonNumberTheory.LandauCertCell340
import Conjectures.EmberEdisonNumberTheory.LandauCertCell341
import Conjectures.EmberEdisonNumberTheory.LandauCertCell342
import Conjectures.EmberEdisonNumberTheory.LandauCertCell343
import Conjectures.EmberEdisonNumberTheory.LandauCertCell344
import Conjectures.EmberEdisonNumberTheory.LandauCertCell345
import Conjectures.EmberEdisonNumberTheory.LandauCertCell346
import Conjectures.EmberEdisonNumberTheory.LandauCertCell347
import Conjectures.EmberEdisonNumberTheory.LandauCertCell348
import Conjectures.EmberEdisonNumberTheory.LandauCertCell349
import Conjectures.EmberEdisonNumberTheory.LandauCertCell350
import Conjectures.EmberEdisonNumberTheory.LandauCertCell351

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells336Through351 : (Landau.recursiveCertificateDataRange 1200 300 160 336 16 = ⟨11999692388960, 5809950248158, 5544463418775, 16⟩) := by
  have h336n2 : Landau.recursiveCertificateDataRange 1200 300 160 336 2 = ⟨1511202398186, 721537014757, 667824508300, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 336 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 336 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 337 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 336 1 1
      _ = ⟨1511202398186, 721537014757, 667824508300, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell336, Conjectures.EmberEdisonNumberTheory.LandauCertCell337]; rfl
  have h338n2 : Landau.recursiveCertificateDataRange 1200 300 160 338 2 = ⟨1508192133536, 723093659632, 674844024523, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 338 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 338 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 339 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 338 1 1
      _ = ⟨1508192133536, 723093659632, 674844024523, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell338, Conjectures.EmberEdisonNumberTheory.LandauCertCell339]; rfl
  have h340n2 : Landau.recursiveCertificateDataRange 1200 300 160 340 2 = ⟨1504754437035, 724123419021, 682051521743, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 340 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 340 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 341 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 340 1 1
      _ = ⟨1504754437035, 724123419021, 682051521743, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell340, Conjectures.EmberEdisonNumberTheory.LandauCertCell341]; rfl
  have h342n2 : Landau.recursiveCertificateDataRange 1200 300 160 342 2 = ⟨1501798857029, 725659223989, 689324618300, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 342 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 342 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 343 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 342 1 1
      _ = ⟨1501798857029, 725659223989, 689324618300, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell342, Conjectures.EmberEdisonNumberTheory.LandauCertCell343]; rfl
  have h344n2 : Landau.recursiveCertificateDataRange 1200 300 160 344 2 = ⟨1498401351733, 726877510782, 696563851019, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 344 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 344 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 345 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 344 1 1
      _ = ⟨1498401351733, 726877510782, 696563851019, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell344, Conjectures.EmberEdisonNumberTheory.LandauCertCell345]; rfl
  have h346n2 : Landau.recursiveCertificateDataRange 1200 300 160 346 2 = ⟨1495156525408, 728265927608, 703877202837, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 346 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 346 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 347 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 346 1 1
      _ = ⟨1495156525408, 728265927608, 703877202837, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell346, Conjectures.EmberEdisonNumberTheory.LandauCertCell347]; rfl
  have h348n2 : Landau.recursiveCertificateDataRange 1200 300 160 348 2 = ⟨1491746774604, 729513133665, 711259452879, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 348 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 348 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 349 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 348 1 1
      _ = ⟨1491746774604, 729513133665, 711259452879, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell348, Conjectures.EmberEdisonNumberTheory.LandauCertCell349]; rfl
  have h350n2 : Landau.recursiveCertificateDataRange 1200 300 160 350 2 = ⟨1488439911429, 730880358704, 718718239174, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 350 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 350 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 351 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 350 1 1
      _ = ⟨1488439911429, 730880358704, 718718239174, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell350, Conjectures.EmberEdisonNumberTheory.LandauCertCell351]; rfl
  have h336n4 : Landau.recursiveCertificateDataRange 1200 300 160 336 4 = ⟨3019394531722, 1444630674389, 1342668532823, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 336 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 336 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 338 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 336 2 2
      _ = ⟨3019394531722, 1444630674389, 1342668532823, 4⟩ := by rw [h336n2, h338n2]; rfl
  have h340n4 : Landau.recursiveCertificateDataRange 1200 300 160 340 4 = ⟨3006553294064, 1449782643010, 1371376140043, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 340 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 340 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 342 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 340 2 2
      _ = ⟨3006553294064, 1449782643010, 1371376140043, 4⟩ := by rw [h340n2, h342n2]; rfl
  have h344n4 : Landau.recursiveCertificateDataRange 1200 300 160 344 4 = ⟨2993557877141, 1455143438390, 1400441053856, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 344 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 344 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 346 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 344 2 2
      _ = ⟨2993557877141, 1455143438390, 1400441053856, 4⟩ := by rw [h344n2, h346n2]; rfl
  have h348n4 : Landau.recursiveCertificateDataRange 1200 300 160 348 4 = ⟨2980186686033, 1460393492369, 1429977692053, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 348 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 348 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 350 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 348 2 2
      _ = ⟨2980186686033, 1460393492369, 1429977692053, 4⟩ := by rw [h348n2, h350n2]; rfl
  have h336n8 : Landau.recursiveCertificateDataRange 1200 300 160 336 8 = ⟨6025947825786, 2894413317399, 2714044672866, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 336 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 336 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 340 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 336 4 4
      _ = ⟨6025947825786, 2894413317399, 2714044672866, 8⟩ := by rw [h336n4, h340n4]; rfl
  have h344n8 : Landau.recursiveCertificateDataRange 1200 300 160 344 8 = ⟨5973744563174, 2915536930759, 2830418745909, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 344 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 344 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 348 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 344 4 4
      _ = ⟨5973744563174, 2915536930759, 2830418745909, 8⟩ := by rw [h344n4, h348n4]; rfl
  have h336n16 : Landau.recursiveCertificateDataRange 1200 300 160 336 16 = ⟨11999692388960, 5809950248158, 5544463418775, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 336 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 336 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 344 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 336 8 8
      _ = ⟨11999692388960, 5809950248158, 5544463418775, 16⟩ := by rw [h336n8, h344n8]; rfl
  exact h336n16
