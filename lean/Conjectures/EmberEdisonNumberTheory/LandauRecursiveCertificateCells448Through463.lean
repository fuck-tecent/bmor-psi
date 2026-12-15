import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell448
import Conjectures.EmberEdisonNumberTheory.LandauCertCell449
import Conjectures.EmberEdisonNumberTheory.LandauCertCell450
import Conjectures.EmberEdisonNumberTheory.LandauCertCell451
import Conjectures.EmberEdisonNumberTheory.LandauCertCell452
import Conjectures.EmberEdisonNumberTheory.LandauCertCell453
import Conjectures.EmberEdisonNumberTheory.LandauCertCell454
import Conjectures.EmberEdisonNumberTheory.LandauCertCell455
import Conjectures.EmberEdisonNumberTheory.LandauCertCell456
import Conjectures.EmberEdisonNumberTheory.LandauCertCell457
import Conjectures.EmberEdisonNumberTheory.LandauCertCell458
import Conjectures.EmberEdisonNumberTheory.LandauCertCell459
import Conjectures.EmberEdisonNumberTheory.LandauCertCell460
import Conjectures.EmberEdisonNumberTheory.LandauCertCell461
import Conjectures.EmberEdisonNumberTheory.LandauCertCell462
import Conjectures.EmberEdisonNumberTheory.LandauCertCell463

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells448Through463 : (Landau.recursiveCertificateDataRange 1200 300 160 448 16 = ⟨10324616681032, 6414677901792, 10013812460678, 16⟩) := by
  have h448n2 : Landau.recursiveCertificateDataRange 1200 300 160 448 2 = ⟨1305346202325, 796657332822, 1205546224093, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 448 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 448 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 449 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 448 1 1
      _ = ⟨1305346202325, 796657332822, 1205546224093, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell448, Conjectures.EmberEdisonNumberTheory.LandauCertCell449]; rfl
  have h450n2 : Landau.recursiveCertificateDataRange 1200 300 160 450 2 = ⟨1300920966084, 798188741625, 1218133038703, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 450 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 450 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 451 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 450 1 1
      _ = ⟨1300920966084, 798188741625, 1218133038703, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell450, Conjectures.EmberEdisonNumberTheory.LandauCertCell451]; rfl
  have h452n2 : Landau.recursiveCertificateDataRange 1200 300 160 452 2 = ⟨1297084253162, 799535367107, 1231665363446, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 452 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 452 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 453 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 452 1 1
      _ = ⟨1297084253162, 799535367107, 1231665363446, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell452, Conjectures.EmberEdisonNumberTheory.LandauCertCell453]; rfl
  have h454n2 : Landau.recursiveCertificateDataRange 1200 300 160 454 2 = ⟨1292719212275, 801186731157, 1244539006931, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 454 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 454 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 455 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 454 1 1
      _ = ⟨1292719212275, 801186731157, 1244539006931, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell454, Conjectures.EmberEdisonNumberTheory.LandauCertCell455]; rfl
  have h456n2 : Landau.recursiveCertificateDataRange 1200 300 160 456 2 = ⟨1288273713848, 802381206706, 1257965681866, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 456 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 456 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 457 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 456 1 1
      _ = ⟨1288273713848, 802381206706, 1257965681866, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell456, Conjectures.EmberEdisonNumberTheory.LandauCertCell457]; rfl
  have h458n2 : Landau.recursiveCertificateDataRange 1200 300 160 458 2 = ⟨1284401940142, 804179228380, 1271541383005, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 458 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 458 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 459 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 458 1 1
      _ = ⟨1284401940142, 804179228380, 1271541383005, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell458, Conjectures.EmberEdisonNumberTheory.LandauCertCell459]; rfl
  have h460n2 : Landau.recursiveCertificateDataRange 1200 300 160 460 2 = ⟨1279933916775, 805411950695, 1285267262996, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 460 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 460 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 461 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 460 1 1
      _ = ⟨1279933916775, 805411950695, 1285267262996, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell460, Conjectures.EmberEdisonNumberTheory.LandauCertCell461]; rfl
  have h462n2 : Landau.recursiveCertificateDataRange 1200 300 160 462 2 = ⟨1275936476421, 807137343300, 1299154499638, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 462 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 462 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 463 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 462 1 1
      _ = ⟨1275936476421, 807137343300, 1299154499638, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell462, Conjectures.EmberEdisonNumberTheory.LandauCertCell463]; rfl
  have h448n4 : Landau.recursiveCertificateDataRange 1200 300 160 448 4 = ⟨2606267168409, 1594846074447, 2423679262796, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 448 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 448 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 450 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 448 2 2
      _ = ⟨2606267168409, 1594846074447, 2423679262796, 4⟩ := by rw [h448n2, h450n2]; rfl
  have h452n4 : Landau.recursiveCertificateDataRange 1200 300 160 452 4 = ⟨2589803465437, 1600722098264, 2476204370377, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 452 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 452 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 454 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 452 2 2
      _ = ⟨2589803465437, 1600722098264, 2476204370377, 4⟩ := by rw [h452n2, h454n2]; rfl
  have h456n4 : Landau.recursiveCertificateDataRange 1200 300 160 456 4 = ⟨2572675653990, 1606560435086, 2529507064871, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 456 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 456 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 458 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 456 2 2
      _ = ⟨2572675653990, 1606560435086, 2529507064871, 4⟩ := by rw [h456n2, h458n2]; rfl
  have h460n4 : Landau.recursiveCertificateDataRange 1200 300 160 460 4 = ⟨2555870393196, 1612549293995, 2584421762634, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 460 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 460 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 462 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 460 2 2
      _ = ⟨2555870393196, 1612549293995, 2584421762634, 4⟩ := by rw [h460n2, h462n2]; rfl
  have h448n8 : Landau.recursiveCertificateDataRange 1200 300 160 448 8 = ⟨5196070633846, 3195568172711, 4899883633173, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 448 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 448 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 452 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 448 4 4
      _ = ⟨5196070633846, 3195568172711, 4899883633173, 8⟩ := by rw [h448n4, h452n4]; rfl
  have h456n8 : Landau.recursiveCertificateDataRange 1200 300 160 456 8 = ⟨5128546047186, 3219109729081, 5113928827505, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 456 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 456 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 460 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 456 4 4
      _ = ⟨5128546047186, 3219109729081, 5113928827505, 8⟩ := by rw [h456n4, h460n4]; rfl
  have h448n16 : Landau.recursiveCertificateDataRange 1200 300 160 448 16 = ⟨10324616681032, 6414677901792, 10013812460678, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 448 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 448 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 456 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 448 8 8
      _ = ⟨10324616681032, 6414677901792, 10013812460678, 16⟩ := by rw [h448n8, h456n8]; rfl
  exact h448n16
