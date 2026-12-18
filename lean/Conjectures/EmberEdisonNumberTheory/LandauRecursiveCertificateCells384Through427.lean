import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through409
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData410
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData411
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData412
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData413
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData414
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData415
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData416
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData417
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData418
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData419
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData420
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData421
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData422
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData423
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData424
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData425
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData426
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData427

private theorem oneCellRange (start : Nat) :
    Landau.recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := Landau.recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving, tailSum := 0 + cell.tail,
         a3Sum := 0 + cell.a3, positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

private theorem cell410 : Landau.recursiveCertificateDataRange 1200 300 160 410 1 = ⟨691297987985, 385340236254, 491294281680, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData410] <;> rfl

private theorem join411 : Landau.recursiveCertificateDataRange 1200 300 160 384 27 = ⟨18992575019416, 10283028715706, 12399514867265, 27⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 26 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 26) (Landau.recursiveCertificateDataRange 1200 300 160 410 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through409, cell410] <;> rfl

private theorem cell411 : Landau.recursiveCertificateDataRange 1200 300 160 411 1 = ⟨690498289673, 385606019113, 494123600105, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData411] <;> rfl

private theorem join412 : Landau.recursiveCertificateDataRange 1200 300 160 384 28 = ⟨19683073309089, 10668634734819, 12893638467370, 28⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 27 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 27) (Landau.recursiveCertificateDataRange 1200 300 160 411 1) = _
  rw [join411, cell411] <;> rfl

private theorem cell412 : Landau.recursiveCertificateDataRange 1200 300 160 412 1 = ⟨689462990265, 385913247151, 496692747913, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData412] <;> rfl

private theorem join413 : Landau.recursiveCertificateDataRange 1200 300 160 384 29 = ⟨20372536299354, 11054547981970, 13390331215283, 29⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 28 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 28) (Landau.recursiveCertificateDataRange 1200 300 160 412 1) = _
  rw [join412, cell412] <;> rfl

private theorem cell413 : Landau.recursiveCertificateDataRange 1200 300 160 413 1 = ⟨688523339012, 386317101611, 499277895597, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData413] <;> rfl

private theorem join414 : Landau.recursiveCertificateDataRange 1200 300 160 384 30 = ⟨21061059638366, 11440865083581, 13889609110880, 30⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 29 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 29) (Landau.recursiveCertificateDataRange 1200 300 160 413 1) = _
  rw [join413, cell413] <;> rfl

private theorem cell414 : Landau.recursiveCertificateDataRange 1200 300 160 414 1 = ⟨687538606092, 386683879379, 501872119101, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData414] <;> rfl

private theorem join415 : Landau.recursiveCertificateDataRange 1200 300 160 384 31 = ⟨21748598244458, 11827548962960, 14391481229981, 31⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 30 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 30) (Landau.recursiveCertificateDataRange 1200 300 160 414 1) = _
  rw [join414, cell414] <;> rfl

private theorem cell415 : Landau.recursiveCertificateDataRange 1200 300 160 415 1 = ⟨686476320560, 386981498159, 504475133772, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData415] <;> rfl

private theorem join416 : Landau.recursiveCertificateDataRange 1200 300 160 384 32 = ⟨22435074565018, 12214530461119, 14895956363753, 32⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 31 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 31) (Landau.recursiveCertificateDataRange 1200 300 160 415 1) = _
  rw [join415, cell415] <;> rfl

private theorem cell416 : Landau.recursiveCertificateDataRange 1200 300 160 416 1 = ⟨685470901441, 387337341844, 507094078929, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData416] <;> rfl

private theorem join417 : Landau.recursiveCertificateDataRange 1200 300 160 384 33 = ⟨23120545466459, 12601867802963, 15403050442682, 33⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 32 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 32) (Landau.recursiveCertificateDataRange 1200 300 160 416 1) = _
  rw [join416, cell416] <;> rfl

private theorem cell417 : Landau.recursiveCertificateDataRange 1200 300 160 417 1 = ⟨684815870142, 387747553410, 510026438144, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData417] <;> rfl

private theorem join418 : Landau.recursiveCertificateDataRange 1200 300 160 384 34 = ⟨23805361336601, 12989615356373, 15913076880826, 34⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 33 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 33) (Landau.recursiveCertificateDataRange 1200 300 160 417 1) = _
  rw [join417, cell417] <;> rfl

private theorem cell418 : Landau.recursiveCertificateDataRange 1200 300 160 418 1 = ⟨683794079745, 388096341634, 512670961626, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData418] <;> rfl

private theorem join419 : Landau.recursiveCertificateDataRange 1200 300 160 384 35 = ⟨24489155416346, 13377711698007, 16425747842452, 35⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 34 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 34) (Landau.recursiveCertificateDataRange 1200 300 160 418 1) = _
  rw [join418, cell418] <;> rfl

private theorem cell419 : Landau.recursiveCertificateDataRange 1200 300 160 419 1 = ⟨682726707659, 388392908421, 515339731642, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData419] <;> rfl

private theorem join420 : Landau.recursiveCertificateDataRange 1200 300 160 384 36 = ⟨25171882124005, 13766104606428, 16941087574094, 36⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 35 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 35) (Landau.recursiveCertificateDataRange 1200 300 160 419 1) = _
  rw [join419, cell419] <;> rfl

private theorem cell420 : Landau.recursiveCertificateDataRange 1200 300 160 420 1 = ⟨681692837175, 388738717679, 518010474768, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData420] <;> rfl

private theorem join421 : Landau.recursiveCertificateDataRange 1200 300 160 384 37 = ⟨25853574961180, 14154843324107, 17459098048862, 37⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 36 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 36) (Landau.recursiveCertificateDataRange 1200 300 160 420 1) = _
  rw [join420, cell420] <;> rfl

private theorem cell421 : Landau.recursiveCertificateDataRange 1200 300 160 421 1 = ⟨680777914793, 389196856072, 520705659168, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData421] <;> rfl

private theorem join422 : Landau.recursiveCertificateDataRange 1200 300 160 384 38 = ⟨26534352875973, 14544040180179, 17979803708030, 38⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 37 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 37) (Landau.recursiveCertificateDataRange 1200 300 160 421 1) = _
  rw [join421, cell421] <;> rfl

private theorem cell422 : Landau.recursiveCertificateDataRange 1200 300 160 422 1 = ⟨679786824847, 389587457755, 523410143889, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData422] <;> rfl

private theorem join423 : Landau.recursiveCertificateDataRange 1200 300 160 384 39 = ⟨27214139700820, 14933627637934, 18503213851919, 39⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 38 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 38) (Landau.recursiveCertificateDataRange 1200 300 160 422 1) = _
  rw [join422, cell422] <;> rfl

private theorem cell423 : Landau.recursiveCertificateDataRange 1200 300 160 423 1 = ⟨679006612220, 389879306261, 526442300131, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData423] <;> rfl

private theorem join424 : Landau.recursiveCertificateDataRange 1200 300 160 384 40 = ⟨27893146313040, 15323506944195, 19029656152050, 40⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 39 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 39) (Landau.recursiveCertificateDataRange 1200 300 160 423 1) = _
  rw [join423, cell423] <;> rfl

private theorem cell424 : Landau.recursiveCertificateDataRange 1200 300 160 424 1 = ⟨678021428469, 390278386724, 529180404552, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData424] <;> rfl

private theorem join425 : Landau.recursiveCertificateDataRange 1200 300 160 384 41 = ⟨28571167741509, 15713785330919, 19558836556602, 41⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 40 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 40) (Landau.recursiveCertificateDataRange 1200 300 160 424 1) = _
  rw [join424, cell424] <;> rfl

private theorem cell425 : Landau.recursiveCertificateDataRange 1200 300 160 425 1 = ⟨677084320229, 390734110532, 531928203888, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData425] <;> rfl

private theorem join426 : Landau.recursiveCertificateDataRange 1200 300 160 384 42 = ⟨29248252061738, 16104519441451, 20090764760490, 42⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 41 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 41) (Landau.recursiveCertificateDataRange 1200 300 160 425 1) = _
  rw [join425, cell425] <;> rfl

private theorem cell426 : Landau.recursiveCertificateDataRange 1200 300 160 426 1 = ⟨675912935116, 390956476763, 534693459000, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData426] <;> rfl

private theorem join427 : Landau.recursiveCertificateDataRange 1200 300 160 384 43 = ⟨29924164996854, 16495475918214, 20625458219490, 43⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 42 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 42) (Landau.recursiveCertificateDataRange 1200 300 160 426 1) = _
  rw [join426, cell426] <;> rfl

private theorem cell427 : Landau.recursiveCertificateDataRange 1200 300 160 427 1 = ⟨674803225255, 391249381046, 537468338874, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData427] <;> rfl

private theorem join428 : Landau.recursiveCertificateDataRange 1200 300 160 384 44 = ⟨30598968222109, 16886725299260, 21162926558364, 44⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 43 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 384 43) (Landau.recursiveCertificateDataRange 1200 300 160 427 1) = _
  rw [join427, cell427] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells384Through427 : Landau.recursiveCertificateDataRange 1200 300 160 384 44 = ⟨30598968222109, 16886725299260, 21162926558364, 44⟩ := join428
