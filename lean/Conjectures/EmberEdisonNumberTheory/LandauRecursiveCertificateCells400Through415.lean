import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell400
import Conjectures.EmberEdisonNumberTheory.LandauCertCell401
import Conjectures.EmberEdisonNumberTheory.LandauCertCell402
import Conjectures.EmberEdisonNumberTheory.LandauCertCell403
import Conjectures.EmberEdisonNumberTheory.LandauCertCell404
import Conjectures.EmberEdisonNumberTheory.LandauCertCell405
import Conjectures.EmberEdisonNumberTheory.LandauCertCell406
import Conjectures.EmberEdisonNumberTheory.LandauCertCell407
import Conjectures.EmberEdisonNumberTheory.LandauCertCell408
import Conjectures.EmberEdisonNumberTheory.LandauCertCell409
import Conjectures.EmberEdisonNumberTheory.LandauCertCell410
import Conjectures.EmberEdisonNumberTheory.LandauCertCell411
import Conjectures.EmberEdisonNumberTheory.LandauCertCell412
import Conjectures.EmberEdisonNumberTheory.LandauCertCell413
import Conjectures.EmberEdisonNumberTheory.LandauCertCell414
import Conjectures.EmberEdisonNumberTheory.LandauCertCell415

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells400Through415 : (Landau.recursiveCertificateDataRange 1200 300 160 400 16 = ⟨11098817891640, 6150715870038, 7761674604486, 16⟩) := by
  have h400n2 : Landau.recursiveCertificateDataRange 1200 300 160 400 2 = ⟨1400580150132, 764009707877, 934891404087, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 400 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 400 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 401 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 400 1 1
      _ = ⟨1400580150132, 764009707877, 934891404087, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell400, Conjectures.EmberEdisonNumberTheory.LandauCertCell401]; rfl
  have h402n2 : Landau.recursiveCertificateDataRange 1200 300 160 402 2 = ⟨1396786965817, 765460603235, 944637017735, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 402 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 402 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 403 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 402 1 1
      _ = ⟨1396786965817, 765460603235, 944637017735, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell402, Conjectures.EmberEdisonNumberTheory.LandauCertCell403]; rfl
  have h404n2 : Landau.recursiveCertificateDataRange 1200 300 160 404 2 = ⟨1392830540945, 766788437498, 954470738201, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 404 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 404 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 405 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 404 1 1
      _ = ⟨1392830540945, 766788437498, 954470738201, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell404, Conjectures.EmberEdisonNumberTheory.LandauCertCell405]; rfl
  have h406n2 : Landau.recursiveCertificateDataRange 1200 300 160 406 2 = ⟨1389389096301, 768125382239, 964940160602, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 406 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 406 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 407 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 406 1 1
      _ = ⟨1389389096301, 768125382239, 964940160602, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell406, Conjectures.EmberEdisonNumberTheory.LandauCertCell407]; rfl
  have h408n2 : Landau.recursiveCertificateDataRange 1200 300 160 408 2 = ⟨1385433604858, 769489757522, 974999505693, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 408 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 408 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 409 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 408 1 1
      _ = ⟨1385433604858, 769489757522, 974999505693, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell408, Conjectures.EmberEdisonNumberTheory.LandauCertCell409]; rfl
  have h410n2 : Landau.recursiveCertificateDataRange 1200 300 160 410 2 = ⟨1381796277658, 770946255367, 985417881785, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 410 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 410 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 411 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 410 1 1
      _ = ⟨1381796277658, 770946255367, 985417881785, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell410, Conjectures.EmberEdisonNumberTheory.LandauCertCell411]; rfl
  have h412n2 : Landau.recursiveCertificateDataRange 1200 300 160 412 2 = ⟨1377986329277, 772230348762, 995970643510, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 412 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 412 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 413 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 412 1 1
      _ = ⟨1377986329277, 772230348762, 995970643510, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell412, Conjectures.EmberEdisonNumberTheory.LandauCertCell413]; rfl
  have h414n2 : Landau.recursiveCertificateDataRange 1200 300 160 414 2 = ⟨1374014926652, 773665377538, 1006347252873, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 414 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 414 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 415 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 414 1 1
      _ = ⟨1374014926652, 773665377538, 1006347252873, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell414, Conjectures.EmberEdisonNumberTheory.LandauCertCell415]; rfl
  have h400n4 : Landau.recursiveCertificateDataRange 1200 300 160 400 4 = ⟨2797367115949, 1529470311112, 1879528421822, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 400 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 400 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 402 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 400 2 2
      _ = ⟨2797367115949, 1529470311112, 1879528421822, 4⟩ := by rw [h400n2, h402n2]; rfl
  have h404n4 : Landau.recursiveCertificateDataRange 1200 300 160 404 4 = ⟨2782219637246, 1534913819737, 1919410898803, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 404 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 404 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 406 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 404 2 2
      _ = ⟨2782219637246, 1534913819737, 1919410898803, 4⟩ := by rw [h404n2, h406n2]; rfl
  have h408n4 : Landau.recursiveCertificateDataRange 1200 300 160 408 4 = ⟨2767229882516, 1540436012889, 1960417387478, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 408 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 408 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 410 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 408 2 2
      _ = ⟨2767229882516, 1540436012889, 1960417387478, 4⟩ := by rw [h408n2, h410n2]; rfl
  have h412n4 : Landau.recursiveCertificateDataRange 1200 300 160 412 4 = ⟨2752001255929, 1545895726300, 2002317896383, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 412 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 412 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 414 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 412 2 2
      _ = ⟨2752001255929, 1545895726300, 2002317896383, 4⟩ := by rw [h412n2, h414n2]; rfl
  have h400n8 : Landau.recursiveCertificateDataRange 1200 300 160 400 8 = ⟨5579586753195, 3064384130849, 3798939320625, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 400 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 400 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 404 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 400 4 4
      _ = ⟨5579586753195, 3064384130849, 3798939320625, 8⟩ := by rw [h400n4, h404n4]; rfl
  have h408n8 : Landau.recursiveCertificateDataRange 1200 300 160 408 8 = ⟨5519231138445, 3086331739189, 3962735283861, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 408 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 408 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 412 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 408 4 4
      _ = ⟨5519231138445, 3086331739189, 3962735283861, 8⟩ := by rw [h408n4, h412n4]; rfl
  have h400n16 : Landau.recursiveCertificateDataRange 1200 300 160 400 16 = ⟨11098817891640, 6150715870038, 7761674604486, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 400 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 400 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 408 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 400 8 8
      _ = ⟨11098817891640, 6150715870038, 7761674604486, 16⟩ := by rw [h400n8, h408n8]; rfl
  exact h400n16
