import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData428
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData429
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData430
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData431
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData432
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData433
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData434
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData435
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData436
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData437
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData438

private theorem oneCellRange (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving, tailSum := 0 + cell.tail,
         a3Sum := 0 + cell.a3, positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

private theorem cell428 : Landau.recursiveCertificateDataRange 1200 300 160 428 1 = ⟨674264291053, 391788451176, 540586429894, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData428] <;> rfl

private theorem cell429 : Landau.recursiveCertificateDataRange 1200 300 160 429 1 = ⟨673133860982, 392062715669, 543396546916, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData429] <;> rfl

private theorem join430 : Landau.recursiveCertificateDataRange 1200 300 160 428 2 = ⟨1347398152035, 783851166845, 1083982976810, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 1) (Landau.recursiveCertificateDataRange 1200 300 160 429 1) = _
  rw [cell428, cell429] <;> rfl

private theorem cell430 : Landau.recursiveCertificateDataRange 1200 300 160 430 1 = ⟨671971746766, 392306864309, 546223926980, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData430] <;> rfl

private theorem join431 : Landau.recursiveCertificateDataRange 1200 300 160 428 3 = ⟨2019369898801, 1176158031154, 1630206903790, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 2 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 2) (Landau.recursiveCertificateDataRange 1200 300 160 430 1) = _
  rw [join430, cell430] <;> rfl

private theorem cell431 : Landau.recursiveCertificateDataRange 1200 300 160 431 1 = ⟨670882669200, 392633101668, 549061202560, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData431] <;> rfl

private theorem join432 : Landau.recursiveCertificateDataRange 1200 300 160 428 4 = ⟨2690252568001, 1568791132822, 2179268106350, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 3 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 3) (Landau.recursiveCertificateDataRange 1200 300 160 431 1) = _
  rw [join431, cell431] <;> rfl

private theorem cell432 : Landau.recursiveCertificateDataRange 1200 300 160 432 1 = ⟨669721592746, 392888608725, 551916274038, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData432] <;> rfl

private theorem join433 : Landau.recursiveCertificateDataRange 1200 300 160 428 5 = ⟨3359974160747, 1961679741547, 2731184380388, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 4 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 4) (Landau.recursiveCertificateDataRange 1200 300 160 432 1) = _
  rw [join432, cell432] <;> rfl

private theorem cell433 : Landau.recursiveCertificateDataRange 1200 300 160 433 1 = ⟨668917999514, 393169935341, 555122191799, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData433] <;> rfl

private theorem join434 : Landau.recursiveCertificateDataRange 1200 300 160 428 6 = ⟨4028892160261, 2354849676888, 3286306572187, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 5 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 5) (Landau.recursiveCertificateDataRange 1200 300 160 433 1) = _
  rw [join433, cell433] <;> rfl

private theorem cell434 : Landau.recursiveCertificateDataRange 1200 300 160 434 1 = ⟨667769353642, 393439998441, 558013621545, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData434] <;> rfl

private theorem join435 : Landau.recursiveCertificateDataRange 1200 300 160 428 7 = ⟨4696661513903, 2748289675329, 3844320193732, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 6 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 6) (Landau.recursiveCertificateDataRange 1200 300 160 434 1) = _
  rw [join434, cell434] <;> rfl

private theorem cell435 : Landau.recursiveCertificateDataRange 1200 300 160 435 1 = ⟨666682914405, 393781569765, 560915170600, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData435] <;> rfl

private theorem join436 : Landau.recursiveCertificateDataRange 1200 300 160 428 8 = ⟨5363344428308, 3142071245094, 4405235364332, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 7 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 7) (Landau.recursiveCertificateDataRange 1200 300 160 435 1) = _
  rw [join435, cell435] <;> rfl

private theorem cell436 : Landau.recursiveCertificateDataRange 1200 300 160 436 1 = ⟨665570013685, 394105550816, 563827389553, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData436] <;> rfl

private theorem join437 : Landau.recursiveCertificateDataRange 1200 300 160 428 9 = ⟨6028914441993, 3536176795910, 4969062753885, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 8 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 8) (Landau.recursiveCertificateDataRange 1200 300 160 436 1) = _
  rw [join436, cell436] <;> rfl

private theorem cell437 : Landau.recursiveCertificateDataRange 1200 300 160 437 1 = ⟨664438378527, 394412329734, 566757738987, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData437] <;> rfl

private theorem join438 : Landau.recursiveCertificateDataRange 1200 300 160 428 10 = ⟨6693352820520, 3930589125644, 5535820492872, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 9 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 9) (Landau.recursiveCertificateDataRange 1200 300 160 437 1) = _
  rw [join437, cell437] <;> rfl

private theorem cell438 : Landau.recursiveCertificateDataRange 1200 300 160 438 1 = ⟨663589573201, 394647643120, 570062168660, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData438] <;> rfl

private theorem join439 : Landau.recursiveCertificateDataRange 1200 300 160 428 11 = ⟨7356942393721, 4325236768764, 6105882661532, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 428 10 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 428 10) (Landau.recursiveCertificateDataRange 1200 300 160 438 1) = _
  rw [join438, cell438] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells428Through438 : Landau.recursiveCertificateDataRange 1200 300 160 428 11 = ⟨7356942393721, 4325236768764, 6105882661532, 11⟩ := join439
