import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauCertCell432
import Conjectures.EmberEdisonNumberTheory.LandauCertCell433
import Conjectures.EmberEdisonNumberTheory.LandauCertCell434
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447.Cell435
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447.Cell436
import Conjectures.EmberEdisonNumberTheory.LandauCertCell437
import Conjectures.EmberEdisonNumberTheory.LandauCertCell438
import Conjectures.EmberEdisonNumberTheory.LandauCertCell439
import Conjectures.EmberEdisonNumberTheory.LandauCertCell440
import Conjectures.EmberEdisonNumberTheory.LandauCertCell441
import Conjectures.EmberEdisonNumberTheory.LandauCertCell442
import Conjectures.EmberEdisonNumberTheory.LandauCertCell443
import Conjectures.EmberEdisonNumberTheory.LandauCertCell444
import Conjectures.EmberEdisonNumberTheory.LandauCertCell445
import Conjectures.EmberEdisonNumberTheory.LandauCertCell446
import Conjectures.EmberEdisonNumberTheory.LandauCertCell447

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447 : (Landau.recursiveCertificateDataRange 1200 300 160 432 16 = ⟨10591523216167, 6324366481549, 9194420079928, 16⟩) := by
  have h432n2 : Landau.recursiveCertificateDataRange 1200 300 160 432 2 = ⟨1338639592260, 786058544066, 1107038465837, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 432 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 432 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 433 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 432 1 1
      _ = ⟨1338639592260, 786058544066, 1107038465837, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell432, Conjectures.EmberEdisonNumberTheory.LandauCertCell433]; rfl
  have h434n2 : Landau.recursiveCertificateDataRange 1200 300 160 434 2 = ⟨1334452268047, 787221568206, 1118928792145, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 434 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 434 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 435 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 434 1 1
      _ = ⟨1334452268047, 787221568206, 1118928792145, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell434, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447.Cell435.result]; rfl
  have h436n2 : Landau.recursiveCertificateDataRange 1200 300 160 436 2 = ⟨1330008392212, 788517880550, 1130585128540, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 436 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 436 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 437 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 436 1 1
      _ = ⟨1330008392212, 788517880550, 1130585128540, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells432Through447.Cell436.result, Conjectures.EmberEdisonNumberTheory.LandauCertCell437]; rfl
  have h438n2 : Landau.recursiveCertificateDataRange 1200 300 160 438 2 = ⟨1326151403712, 789708753728, 1143091583402, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 438 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 438 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 439 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 438 1 1
      _ = ⟨1326151403712, 789708753728, 1143091583402, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell438, Conjectures.EmberEdisonNumberTheory.LandauCertCell439]; rfl
  have h440n2 : Landau.recursiveCertificateDataRange 1200 300 160 440 2 = ⟨1321847823313, 791192007342, 1155018827351, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 440 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 440 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 441 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 440 1 1
      _ = ⟨1321847823313, 791192007342, 1155018827351, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell440, Conjectures.EmberEdisonNumberTheory.LandauCertCell441]; rfl
  have h442n2 : Landau.recursiveCertificateDataRange 1200 300 160 442 2 = ⟨1317695174701, 792495816050, 1167438208170, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 442 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 442 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 443 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 442 1 1
      _ = ⟨1317695174701, 792495816050, 1167438208170, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell442, Conjectures.EmberEdisonNumberTheory.LandauCertCell443]; rfl
  have h444n2 : Landau.recursiveCertificateDataRange 1200 300 160 444 2 = ⟨1313721739323, 793997089382, 1180003125856, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 444 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 444 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 445 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 444 1 1
      _ = ⟨1313721739323, 793997089382, 1180003125856, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell444, Conjectures.EmberEdisonNumberTheory.LandauCertCell445]; rfl
  have h446n2 : Landau.recursiveCertificateDataRange 1200 300 160 446 2 = ⟨1309006822599, 795174822225, 1192315948627, 2⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 446 2 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 446 1)
          (Landau.recursiveCertificateDataRange 1200 300 160 447 1) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 446 1 1
      _ = ⟨1309006822599, 795174822225, 1192315948627, 2⟩ := by rw [Conjectures.EmberEdisonNumberTheory.LandauCertCell446, Conjectures.EmberEdisonNumberTheory.LandauCertCell447]; rfl
  have h432n4 : Landau.recursiveCertificateDataRange 1200 300 160 432 4 = ⟨2673091860307, 1573280112272, 2225967257982, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 432 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 432 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 434 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 432 2 2
      _ = ⟨2673091860307, 1573280112272, 2225967257982, 4⟩ := by rw [h432n2, h434n2]; rfl
  have h436n4 : Landau.recursiveCertificateDataRange 1200 300 160 436 4 = ⟨2656159795924, 1578226634278, 2273676711942, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 436 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 436 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 438 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 436 2 2
      _ = ⟨2656159795924, 1578226634278, 2273676711942, 4⟩ := by rw [h436n2, h438n2]; rfl
  have h440n4 : Landau.recursiveCertificateDataRange 1200 300 160 440 4 = ⟨2639542998014, 1583687823392, 2322457035521, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 440 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 440 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 442 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 440 2 2
      _ = ⟨2639542998014, 1583687823392, 2322457035521, 4⟩ := by rw [h440n2, h442n2]; rfl
  have h444n4 : Landau.recursiveCertificateDataRange 1200 300 160 444 4 = ⟨2622728561922, 1589171911607, 2372319074483, 4⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 444 4 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 444 2)
          (Landau.recursiveCertificateDataRange 1200 300 160 446 2) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 444 2 2
      _ = ⟨2622728561922, 1589171911607, 2372319074483, 4⟩ := by rw [h444n2, h446n2]; rfl
  have h432n8 : Landau.recursiveCertificateDataRange 1200 300 160 432 8 = ⟨5329251656231, 3151506746550, 4499643969924, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 432 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 432 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 436 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 432 4 4
      _ = ⟨5329251656231, 3151506746550, 4499643969924, 8⟩ := by rw [h432n4, h436n4]; rfl
  have h440n8 : Landau.recursiveCertificateDataRange 1200 300 160 440 8 = ⟨5262271559936, 3172859734999, 4694776110004, 8⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 440 8 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 440 4)
          (Landau.recursiveCertificateDataRange 1200 300 160 444 4) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 440 4 4
      _ = ⟨5262271559936, 3172859734999, 4694776110004, 8⟩ := by rw [h440n4, h444n4]; rfl
  have h432n16 : Landau.recursiveCertificateDataRange 1200 300 160 432 16 = ⟨10591523216167, 6324366481549, 9194420079928, 16⟩ := by
    calc
      Landau.recursiveCertificateDataRange 1200 300 160 432 16 =
        Landau.addRecursiveCertificateData (Landau.recursiveCertificateDataRange 1200 300 160 432 8)
          (Landau.recursiveCertificateDataRange 1200 300 160 440 8) :=
        Landau.recursiveCertificateDataRange_add 1200 300 160 432 8 8
      _ = ⟨10591523216167, 6324366481549, 9194420079928, 16⟩ := by rw [h432n8, h440n8]; rfl
  exact h432n16
