import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell480
import Conjectures.EmberEdisonNumberTheory.LandauCertCell481
import Conjectures.EmberEdisonNumberTheory.LandauCertCell482
import Conjectures.EmberEdisonNumberTheory.LandauCertCell483
import Conjectures.EmberEdisonNumberTheory.LandauCertCell484
import Conjectures.EmberEdisonNumberTheory.LandauCertCell485
import Conjectures.EmberEdisonNumberTheory.LandauCertCell486
import Conjectures.EmberEdisonNumberTheory.LandauCertCell487
import Conjectures.EmberEdisonNumberTheory.LandauCertCell488
import Conjectures.EmberEdisonNumberTheory.LandauCertCell489
import Conjectures.EmberEdisonNumberTheory.LandauCertCell490
import Conjectures.EmberEdisonNumberTheory.LandauCertCell491
import Conjectures.EmberEdisonNumberTheory.LandauCertCell492
import Conjectures.EmberEdisonNumberTheory.LandauCertCell493
import Conjectures.EmberEdisonNumberTheory.LandauCertCell494
import Conjectures.EmberEdisonNumberTheory.LandauCertCell495

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells480Through495 : (Landau.recursiveCertificateDataRange 1200 300 160 480 16 = ⟨9747000359598, 6591929885681, 11895341793286, 16⟩) := by
  have h480n2 : Landau.recursiveCertificateDataRange 1200 300 160 480 2 = ⟨1234163900745, 818688849291, 1430975722743, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 480 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 480 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 481 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 480 1 1
      _ = ⟨1234163900745, 818688849291, 1430975722743, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell480, Conjectures.EmberEdisonNumberTheory.LandauCertCell481]; rfl
  have h482n2 : Landau.recursiveCertificateDataRange 1200 300 160 482 2 = ⟨1230294925562, 820346740535, 1447028650687, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 482 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 482 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 483 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 482 1 1
      _ = ⟨1230294925562, 820346740535, 1447028650687, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell482, Conjectures.EmberEdisonNumberTheory.LandauCertCell483]; rfl
  have h484n2 : Landau.recursiveCertificateDataRange 1200 300 160 484 2 = ⟨1225120860599, 821743965860, 1462248496047, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 484 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 484 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 485 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 484 1 1
      _ = ⟨1225120860599, 821743965860, 1462248496047, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell484, Conjectures.EmberEdisonNumberTheory.LandauCertCell485]; rfl
  have h486n2 : Landau.recursiveCertificateDataRange 1200 300 160 486 2 = ⟨1220965014418, 823163258594, 1478678608032, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 486 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 486 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 487 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 486 1 1
      _ = ⟨1220965014418, 823163258594, 1478678608032, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell486, Conjectures.EmberEdisonNumberTheory.LandauCertCell487]; rfl
  have h488n2 : Landau.recursiveCertificateDataRange 1200 300 160 488 2 = ⟨1215983399358, 824841866829, 1494240567663, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 488 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 488 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 489 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 488 1 1
      _ = ⟨1215983399358, 824841866829, 1494240567663, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell488, Conjectures.EmberEdisonNumberTheory.LandauCertCell489]; rfl
  have h490n2 : Landau.recursiveCertificateDataRange 1200 300 160 490 2 = ⟨1211859695031, 826345459787, 1511055245354, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 490 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 490 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 491 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 490 1 1
      _ = ⟨1211859695031, 826345459787, 1511055245354, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell490, Conjectures.EmberEdisonNumberTheory.LandauCertCell491]; rfl
  have h492n2 : Landau.recursiveCertificateDataRange 1200 300 160 492 2 = ⟨1206804476354, 828044299413, 1526965859289, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 492 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 492 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 493 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 492 1 1
      _ = ⟨1206804476354, 828044299413, 1526965859289, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell492, Conjectures.EmberEdisonNumberTheory.LandauCertCell493]; rfl
  have h494n2 : Landau.recursiveCertificateDataRange 1200 300 160 494 2 = ⟨1201808087531, 828755445372, 1544148643471, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 494 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 494 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 495 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 494 1 1
      _ = ⟨1201808087531, 828755445372, 1544148643471, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell494, Conjectures.EmberEdisonNumberTheory.LandauCertCell495]; rfl
  have h480n4 : Landau.recursiveCertificateDataRange 1200 300 160 480 4 = ⟨2464458826307, 1639035589826, 2878004373430, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 480 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 480 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 482 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 480 2 2
      _ = ⟨2464458826307, 1639035589826, 2878004373430, 4⟩ := by rw [h480n2, h482n2]; rfl
  have h484n4 : Landau.recursiveCertificateDataRange 1200 300 160 484 4 = ⟨2446085875017, 1644907224454, 2940927104079, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 484 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 484 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 486 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 484 2 2
      _ = ⟨2446085875017, 1644907224454, 2940927104079, 4⟩ := by rw [h484n2, h486n2]; rfl
  have h488n4 : Landau.recursiveCertificateDataRange 1200 300 160 488 4 = ⟨2427843094389, 1651187326616, 3005295813017, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 488 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 488 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 490 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 488 2 2
      _ = ⟨2427843094389, 1651187326616, 3005295813017, 4⟩ := by rw [h488n2, h490n2]; rfl
  have h492n4 : Landau.recursiveCertificateDataRange 1200 300 160 492 4 = ⟨2408612563885, 1656799744785, 3071114502760, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 492 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 492 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 494 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 492 2 2
      _ = ⟨2408612563885, 1656799744785, 3071114502760, 4⟩ := by rw [h492n2, h494n2]; rfl
  have h480n8 : Landau.recursiveCertificateDataRange 1200 300 160 480 8 = ⟨4910544701324, 3283942814280, 5818931477509, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 480 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 480 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 484 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 480 4 4
      _ = ⟨4910544701324, 3283942814280, 5818931477509, 8⟩ := by rw [h480n4, h484n4]; rfl
  have h488n8 : Landau.recursiveCertificateDataRange 1200 300 160 488 8 = ⟨4836455658274, 3307987071401, 6076410315777, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 488 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 488 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 492 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 488 4 4
      _ = ⟨4836455658274, 3307987071401, 6076410315777, 8⟩ := by rw [h488n4, h492n4]; rfl
  have h480n16 : Landau.recursiveCertificateDataRange 1200 300 160 480 16 = ⟨9747000359598, 6591929885681, 11895341793286, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 480 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 480 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 488 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 480 8 8
      _ = ⟨9747000359598, 6591929885681, 11895341793286, 16⟩ := by rw [h480n8, h488n8]; rfl
  exact h480n16
