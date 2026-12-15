import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell464
import Conjectures.EmberEdisonNumberTheory.LandauCertCell465
import Conjectures.EmberEdisonNumberTheory.LandauCertCell466
import Conjectures.EmberEdisonNumberTheory.LandauCertCell467
import Conjectures.EmberEdisonNumberTheory.LandauCertCell468
import Conjectures.EmberEdisonNumberTheory.LandauCertCell469
import Conjectures.EmberEdisonNumberTheory.LandauCertCell470
import Conjectures.EmberEdisonNumberTheory.LandauCertCell471
import Conjectures.EmberEdisonNumberTheory.LandauCertCell472
import Conjectures.EmberEdisonNumberTheory.LandauCertCell473
import Conjectures.EmberEdisonNumberTheory.LandauCertCell474
import Conjectures.EmberEdisonNumberTheory.LandauCertCell475
import Conjectures.EmberEdisonNumberTheory.LandauCertCell476
import Conjectures.EmberEdisonNumberTheory.LandauCertCell477
import Conjectures.EmberEdisonNumberTheory.LandauCertCell478
import Conjectures.EmberEdisonNumberTheory.LandauCertCell479

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells464Through479 : (Landau.recursiveCertificateDataRange 1200 300 160 464 16 = ⟨10040434266877, 6500952013445, 10911093094809, 16⟩) := by
  have h464n2 : Landau.recursiveCertificateDataRange 1200 300 160 464 2 = ⟨1271461466427, 808415325974, 1313197370855, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 464 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 464 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 465 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 464 1 1
      _ = ⟨1271461466427, 808415325974, 1313197370855, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell464, Conjectures.EmberEdisonNumberTheory.LandauCertCell465]; rfl
  have h466n2 : Landau.recursiveCertificateDataRange 1200 300 160 466 2 = ⟨1266641969985, 809379988126, 1327397255665, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 466 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 466 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 467 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 466 1 1
      _ = ⟨1266641969985, 809379988126, 1327397255665, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell466, Conjectures.EmberEdisonNumberTheory.LandauCertCell467]; rfl
  have h468n2 : Landau.recursiveCertificateDataRange 1200 300 160 468 2 = ⟨1261375546603, 810372031024, 1341313433455, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 468 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 468 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 469 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 468 1 1
      _ = ⟨1261375546603, 810372031024, 1341313433455, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell468, Conjectures.EmberEdisonNumberTheory.LandauCertCell469]; rfl
  have h470n2 : Landau.recursiveCertificateDataRange 1200 300 160 470 2 = ⟨1257412418530, 811790184904, 1356299854157, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 470 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 470 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 471 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 470 1 1
      _ = ⟨1257412418530, 811790184904, 1356299854157, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell470, Conjectures.EmberEdisonNumberTheory.LandauCertCell471]; rfl
  have h472n2 : Landau.recursiveCertificateDataRange 1200 300 160 472 2 = ⟨1252393213673, 813113253673, 1370520836552, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 472 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 472 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 473 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 472 1 1
      _ = ⟨1252393213673, 813113253673, 1370520836552, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell472, Conjectures.EmberEdisonNumberTheory.LandauCertCell473]; rfl
  have h474n2 : Landau.recursiveCertificateDataRange 1200 300 160 474 2 = ⟨1248418077133, 814565672766, 1385854623034, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 474 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 474 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 475 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 474 1 1
      _ = ⟨1248418077133, 814565672766, 1385854623034, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell474, Conjectures.EmberEdisonNumberTheory.LandauCertCell475]; rfl
  have h476n2 : Landau.recursiveCertificateDataRange 1200 300 160 476 2 = ⟨1243331746275, 815889474228, 1400406490116, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 476 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 476 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 477 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 476 1 1
      _ = ⟨1243331746275, 815889474228, 1400406490116, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell476, Conjectures.EmberEdisonNumberTheory.LandauCertCell477]; rfl
  have h478n2 : Landau.recursiveCertificateDataRange 1200 300 160 478 2 = ⟨1239399828251, 817426082750, 1416103230975, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 478 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 478 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 479 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 478 1 1
      _ = ⟨1239399828251, 817426082750, 1416103230975, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell478, Conjectures.EmberEdisonNumberTheory.LandauCertCell479]; rfl
  have h464n4 : Landau.recursiveCertificateDataRange 1200 300 160 464 4 = ⟨2538103436412, 1617795314100, 2640594626520, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 464 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 464 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 466 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 464 2 2
      _ = ⟨2538103436412, 1617795314100, 2640594626520, 4⟩ := by rw [h464n2, h466n2]; rfl
  have h468n4 : Landau.recursiveCertificateDataRange 1200 300 160 468 4 = ⟨2518787965133, 1622162215928, 2697613287612, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 468 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 468 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 470 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 468 2 2
      _ = ⟨2518787965133, 1622162215928, 2697613287612, 4⟩ := by rw [h468n2, h470n2]; rfl
  have h472n4 : Landau.recursiveCertificateDataRange 1200 300 160 472 4 = ⟨2500811290806, 1627678926439, 2756375459586, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 472 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 472 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 474 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 472 2 2
      _ = ⟨2500811290806, 1627678926439, 2756375459586, 4⟩ := by rw [h472n2, h474n2]; rfl
  have h476n4 : Landau.recursiveCertificateDataRange 1200 300 160 476 4 = ⟨2482731574526, 1633315556978, 2816509721091, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 476 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 476 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 478 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 476 2 2
      _ = ⟨2482731574526, 1633315556978, 2816509721091, 4⟩ := by rw [h476n2, h478n2]; rfl
  have h464n8 : Landau.recursiveCertificateDataRange 1200 300 160 464 8 = ⟨5056891401545, 3239957530028, 5338207914132, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 464 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 464 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 468 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 464 4 4
      _ = ⟨5056891401545, 3239957530028, 5338207914132, 8⟩ := by rw [h464n4, h468n4]; rfl
  have h472n8 : Landau.recursiveCertificateDataRange 1200 300 160 472 8 = ⟨4983542865332, 3260994483417, 5572885180677, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 472 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 472 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 476 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 472 4 4
      _ = ⟨4983542865332, 3260994483417, 5572885180677, 8⟩ := by rw [h472n4, h476n4]; rfl
  have h464n16 : Landau.recursiveCertificateDataRange 1200 300 160 464 16 = ⟨10040434266877, 6500952013445, 10911093094809, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 464 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 464 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 472 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 464 8 8
      _ = ⟨10040434266877, 6500952013445, 10911093094809, 16⟩ := by rw [h464n8, h472n8]; rfl
  exact h464n16
