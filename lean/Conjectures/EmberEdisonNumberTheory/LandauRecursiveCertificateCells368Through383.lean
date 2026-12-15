import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell368
import Conjectures.EmberEdisonNumberTheory.LandauCertCell369
import Conjectures.EmberEdisonNumberTheory.LandauCertCell370
import Conjectures.EmberEdisonNumberTheory.LandauCertCell371
import Conjectures.EmberEdisonNumberTheory.LandauCertCell372
import Conjectures.EmberEdisonNumberTheory.LandauCertCell373
import Conjectures.EmberEdisonNumberTheory.LandauCertCell374
import Conjectures.EmberEdisonNumberTheory.LandauCertCell375
import Conjectures.EmberEdisonNumberTheory.LandauCertCell376
import Conjectures.EmberEdisonNumberTheory.LandauCertCell377
import Conjectures.EmberEdisonNumberTheory.LandauCertCell378
import Conjectures.EmberEdisonNumberTheory.LandauCertCell379
import Conjectures.EmberEdisonNumberTheory.LandauCertCell380
import Conjectures.EmberEdisonNumberTheory.LandauCertCell381
import Conjectures.EmberEdisonNumberTheory.LandauCertCell382
import Conjectures.EmberEdisonNumberTheory.LandauCertCell383

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells368Through383 : (Landau.recursiveCertificateDataRange 1200 300 160 368 16 = ⟨11566007169472, 5978949580346, 6558765355712, 16⟩) := by
  have h368n2 : Landau.recursiveCertificateDataRange 1200 300 160 368 2 = ⟨1457956792440, 742760841665, 789946831845, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 368 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 368 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 369 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 368 1 1
      _ = ⟨1457956792440, 742760841665, 789946831845, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell368, Conjectures.EmberEdisonNumberTheory.LandauCertCell369]; rfl
  have h370n2 : Landau.recursiveCertificateDataRange 1200 300 160 370 2 = ⟨1454625000623, 744142227008, 798364461204, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 370 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 370 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 371 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 370 1 1
      _ = ⟨1454625000623, 744142227008, 798364461204, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell370, Conjectures.EmberEdisonNumberTheory.LandauCertCell371]; rfl
  have h372n2 : Landau.recursiveCertificateDataRange 1200 300 160 372 2 = ⟨1451079018176, 745307249362, 806890520135, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 372 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 372 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 373 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 372 1 1
      _ = ⟨1451079018176, 745307249362, 806890520135, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell372, Conjectures.EmberEdisonNumberTheory.LandauCertCell373]; rfl
  have h374n2 : Landau.recursiveCertificateDataRange 1200 300 160 374 2 = ⟨1447627975606, 746773221169, 815318066147, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 374 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 374 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 375 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 374 1 1
      _ = ⟨1447627975606, 746773221169, 815318066147, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell374, Conjectures.EmberEdisonNumberTheory.LandauCertCell375]; rfl
  have h376n2 : Landau.recursiveCertificateDataRange 1200 300 160 376 2 = ⟨1443866668345, 747956443234, 823826850902, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 376 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 376 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 377 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 376 1 1
      _ = ⟨1443866668345, 747956443234, 823826850902, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell376, Conjectures.EmberEdisonNumberTheory.LandauCertCell377]; rfl
  have h378n2 : Landau.recursiveCertificateDataRange 1200 300 160 378 2 = ⟨1440526663025, 749384914975, 832621714838, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 378 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 378 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 379 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 378 1 1
      _ = ⟨1440526663025, 749384914975, 832621714838, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell378, Conjectures.EmberEdisonNumberTheory.LandauCertCell379]; rfl
  have h380n2 : Landau.recursiveCertificateDataRange 1200 300 160 380 2 = ⟨1436997771774, 750643106884, 841509291932, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 380 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 380 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 381 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 380 1 1
      _ = ⟨1436997771774, 750643106884, 841509291932, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell380, Conjectures.EmberEdisonNumberTheory.LandauCertCell381]; rfl
  have h382n2 : Landau.recursiveCertificateDataRange 1200 300 160 382 2 = ⟨1433327279483, 751981576049, 850287618709, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 382 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 382 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 383 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 382 1 1
      _ = ⟨1433327279483, 751981576049, 850287618709, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell382, Conjectures.EmberEdisonNumberTheory.LandauCertCell383]; rfl
  have h368n4 : Landau.recursiveCertificateDataRange 1200 300 160 368 4 = ⟨2912581793063, 1486903068673, 1588311293049, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 368 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 368 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 370 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 368 2 2
      _ = ⟨2912581793063, 1486903068673, 1588311293049, 4⟩ := by rw [h368n2, h370n2]; rfl
  have h372n4 : Landau.recursiveCertificateDataRange 1200 300 160 372 4 = ⟨2898706993782, 1492080470531, 1622208586282, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 372 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 372 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 374 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 372 2 2
      _ = ⟨2898706993782, 1492080470531, 1622208586282, 4⟩ := by rw [h372n2, h374n2]; rfl
  have h376n4 : Landau.recursiveCertificateDataRange 1200 300 160 376 4 = ⟨2884393331370, 1497341358209, 1656448565740, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 376 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 376 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 378 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 376 2 2
      _ = ⟨2884393331370, 1497341358209, 1656448565740, 4⟩ := by rw [h376n2, h378n2]; rfl
  have h380n4 : Landau.recursiveCertificateDataRange 1200 300 160 380 4 = ⟨2870325051257, 1502624682933, 1691796910641, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 380 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 380 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 382 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 380 2 2
      _ = ⟨2870325051257, 1502624682933, 1691796910641, 4⟩ := by rw [h380n2, h382n2]; rfl
  have h368n8 : Landau.recursiveCertificateDataRange 1200 300 160 368 8 = ⟨5811288786845, 2978983539204, 3210519879331, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 368 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 368 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 372 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 368 4 4
      _ = ⟨5811288786845, 2978983539204, 3210519879331, 8⟩ := by rw [h368n4, h372n4]; rfl
  have h376n8 : Landau.recursiveCertificateDataRange 1200 300 160 376 8 = ⟨5754718382627, 2999966041142, 3348245476381, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 376 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 376 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 380 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 376 4 4
      _ = ⟨5754718382627, 2999966041142, 3348245476381, 8⟩ := by rw [h376n4, h380n4]; rfl
  have h368n16 : Landau.recursiveCertificateDataRange 1200 300 160 368 16 = ⟨11566007169472, 5978949580346, 6558765355712, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 368 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 368 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 376 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 368 8 8
      _ = ⟨11566007169472, 5978949580346, 6558765355712, 16⟩ := by rw [h368n8, h376n8]; rfl
  exact h368n16
