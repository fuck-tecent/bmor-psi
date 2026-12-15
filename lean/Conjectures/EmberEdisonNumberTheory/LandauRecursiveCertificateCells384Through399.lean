import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell384
import Conjectures.EmberEdisonNumberTheory.LandauCertCell385
import Conjectures.EmberEdisonNumberTheory.LandauCertCell386
import Conjectures.EmberEdisonNumberTheory.LandauCertCell387
import Conjectures.EmberEdisonNumberTheory.LandauCertCell388
import Conjectures.EmberEdisonNumberTheory.LandauCertCell389
import Conjectures.EmberEdisonNumberTheory.LandauCertCell390
import Conjectures.EmberEdisonNumberTheory.LandauCertCell391
import Conjectures.EmberEdisonNumberTheory.LandauCertCell392
import Conjectures.EmberEdisonNumberTheory.LandauCertCell393
import Conjectures.EmberEdisonNumberTheory.LandauCertCell394
import Conjectures.EmberEdisonNumberTheory.LandauCertCell395
import Conjectures.EmberEdisonNumberTheory.LandauCertCell396
import Conjectures.EmberEdisonNumberTheory.LandauCertCell397
import Conjectures.EmberEdisonNumberTheory.LandauCertCell398
import Conjectures.EmberEdisonNumberTheory.LandauCertCell399

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through399 : (Landau.recursiveCertificateDataRange 1200 300 160 384 16 = ⟨11336256673378, 6063814591081, 7134281759267, 16⟩) := by
  have h384n2 : Landau.recursiveCertificateDataRange 1200 300 160 384 2 = ⟨1429738535192, 753424569439, 859157124407, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 384 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 385 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 384 1 1
      _ = ⟨1429738535192, 753424569439, 859157124407, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell384, Conjectures.EmberEdisonNumberTheory.LandauCertCell385]; rfl
  have h386n2 : Landau.recursiveCertificateDataRange 1200 300 160 386 2 = ⟨1426126146729, 754445487992, 868540361947, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 386 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 386 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 387 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 386 1 1
      _ = ⟨1426126146729, 754445487992, 868540361947, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell386, Conjectures.EmberEdisonNumberTheory.LandauCertCell387]; rfl
  have h388n2 : Landau.recursiveCertificateDataRange 1200 300 160 388 2 = ⟨1422667841205, 756063442799, 877597311432, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 388 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 388 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 389 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 388 1 1
      _ = ⟨1422667841205, 756063442799, 877597311432, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell388, Conjectures.EmberEdisonNumberTheory.LandauCertCell389]; rfl
  have h390n2 : Landau.recursiveCertificateDataRange 1200 300 160 390 2 = ⟨1418770388279, 757266411215, 886748148409, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 390 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 390 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 391 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 390 1 1
      _ = ⟨1418770388279, 757266411215, 886748148409, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell390, Conjectures.EmberEdisonNumberTheory.LandauCertCell391]; rfl
  have h392n2 : Landau.recursiveCertificateDataRange 1200 300 160 392 2 = ⟨1415165478460, 758560697556, 896219661223, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 392 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 392 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 393 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 392 1 1
      _ = ⟨1415165478460, 758560697556, 896219661223, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell392, Conjectures.EmberEdisonNumberTheory.LandauCertCell393]; rfl
  have h394n2 : Landau.recursiveCertificateDataRange 1200 300 160 394 2 = ⟨1411636463251, 759958216114, 905784708876, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 394 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 394 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 395 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 394 1 1
      _ = ⟨1411636463251, 759958216114, 905784708876, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell394, Conjectures.EmberEdisonNumberTheory.LandauCertCell395]; rfl
  have h396n2 : Landau.recursiveCertificateDataRange 1200 300 160 396 2 = ⟨1407907426054, 761400242835, 915227541198, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 396 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 396 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 397 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 396 1 1
      _ = ⟨1407907426054, 761400242835, 915227541198, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell396, Conjectures.EmberEdisonNumberTheory.LandauCertCell397]; rfl
  have h398n2 : Landau.recursiveCertificateDataRange 1200 300 160 398 2 = ⟨1404244394208, 762695523131, 925006901775, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 398 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 398 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 399 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 398 1 1
      _ = ⟨1404244394208, 762695523131, 925006901775, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell398, Conjectures.EmberEdisonNumberTheory.LandauCertCell399]; rfl
  have h384n4 : Landau.recursiveCertificateDataRange 1200 300 160 384 4 = ⟨2855864681921, 1507870057431, 1727697486354, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 384 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 386 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 384 2 2
      _ = ⟨2855864681921, 1507870057431, 1727697486354, 4⟩ := by rw [h384n2, h386n2]; rfl
  have h388n4 : Landau.recursiveCertificateDataRange 1200 300 160 388 4 = ⟨2841438229484, 1513329854014, 1764345459841, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 388 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 388 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 390 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 388 2 2
      _ = ⟨2841438229484, 1513329854014, 1764345459841, 4⟩ := by rw [h388n2, h390n2]; rfl
  have h392n4 : Landau.recursiveCertificateDataRange 1200 300 160 392 4 = ⟨2826801941711, 1518518913670, 1802004370099, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 392 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 392 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 394 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 392 2 2
      _ = ⟨2826801941711, 1518518913670, 1802004370099, 4⟩ := by rw [h392n2, h394n2]; rfl
  have h396n4 : Landau.recursiveCertificateDataRange 1200 300 160 396 4 = ⟨2812151820262, 1524095765966, 1840234442973, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 396 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 396 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 398 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 396 2 2
      _ = ⟨2812151820262, 1524095765966, 1840234442973, 4⟩ := by rw [h396n2, h398n2]; rfl
  have h384n8 : Landau.recursiveCertificateDataRange 1200 300 160 384 8 = ⟨5697302911405, 3021199911445, 3492042946195, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 384 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 388 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 384 4 4
      _ = ⟨5697302911405, 3021199911445, 3492042946195, 8⟩ := by rw [h384n4, h388n4]; rfl
  have h392n8 : Landau.recursiveCertificateDataRange 1200 300 160 392 8 = ⟨5638953761973, 3042614679636, 3642238813072, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 392 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 392 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 396 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 392 4 4
      _ = ⟨5638953761973, 3042614679636, 3642238813072, 8⟩ := by rw [h392n4, h396n4]; rfl
  have h384n16 : Landau.recursiveCertificateDataRange 1200 300 160 384 16 = ⟨11336256673378, 6063814591081, 7134281759267, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 384 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 384 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 392 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 384 8 8
      _ = ⟨11336256673378, 6063814591081, 7134281759267, 16⟩ := by rw [h384n8, h392n8]; rfl
  exact h384n16
