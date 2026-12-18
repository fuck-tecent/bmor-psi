import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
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

private theorem cell411 : Landau.recursiveCertificateDataRange 1200 300 160 411 1 = ⟨690498289673, 385606019113, 494123600105, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData411] <;> rfl

private theorem join412 : Landau.recursiveCertificateDataRange 1200 300 160 410 2 = ⟨1381796277658, 770946255367, 985417881785, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 1) (Landau.recursiveCertificateDataRange 1200 300 160 411 1) = _
  rw [cell410, cell411] <;> rfl

private theorem cell412 : Landau.recursiveCertificateDataRange 1200 300 160 412 1 = ⟨689462990265, 385913247151, 496692747913, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData412] <;> rfl

private theorem join413 : Landau.recursiveCertificateDataRange 1200 300 160 410 3 = ⟨2071259267923, 1156859502518, 1482110629698, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 2 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 2) (Landau.recursiveCertificateDataRange 1200 300 160 412 1) = _
  rw [join412, cell412] <;> rfl

private theorem cell413 : Landau.recursiveCertificateDataRange 1200 300 160 413 1 = ⟨688523339012, 386317101611, 499277895597, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData413] <;> rfl

private theorem join414 : Landau.recursiveCertificateDataRange 1200 300 160 410 4 = ⟨2759782606935, 1543176604129, 1981388525295, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 3 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 3) (Landau.recursiveCertificateDataRange 1200 300 160 413 1) = _
  rw [join413, cell413] <;> rfl

private theorem cell414 : Landau.recursiveCertificateDataRange 1200 300 160 414 1 = ⟨687538606092, 386683879379, 501872119101, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData414] <;> rfl

private theorem join415 : Landau.recursiveCertificateDataRange 1200 300 160 410 5 = ⟨3447321213027, 1929860483508, 2483260644396, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 4 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 4) (Landau.recursiveCertificateDataRange 1200 300 160 414 1) = _
  rw [join414, cell414] <;> rfl

private theorem cell415 : Landau.recursiveCertificateDataRange 1200 300 160 415 1 = ⟨686476320560, 386981498159, 504475133772, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData415] <;> rfl

private theorem join416 : Landau.recursiveCertificateDataRange 1200 300 160 410 6 = ⟨4133797533587, 2316841981667, 2987735778168, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 5 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 5) (Landau.recursiveCertificateDataRange 1200 300 160 415 1) = _
  rw [join415, cell415] <;> rfl

private theorem cell416 : Landau.recursiveCertificateDataRange 1200 300 160 416 1 = ⟨685470901441, 387337341844, 507094078929, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData416] <;> rfl

private theorem join417 : Landau.recursiveCertificateDataRange 1200 300 160 410 7 = ⟨4819268435028, 2704179323511, 3494829857097, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 6 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 6) (Landau.recursiveCertificateDataRange 1200 300 160 416 1) = _
  rw [join416, cell416] <;> rfl

private theorem cell417 : Landau.recursiveCertificateDataRange 1200 300 160 417 1 = ⟨684815870142, 387747553410, 510026438144, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData417] <;> rfl

private theorem join418 : Landau.recursiveCertificateDataRange 1200 300 160 410 8 = ⟨5504084305170, 3091926876921, 4004856295241, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 7 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 7) (Landau.recursiveCertificateDataRange 1200 300 160 417 1) = _
  rw [join417, cell417] <;> rfl

private theorem cell418 : Landau.recursiveCertificateDataRange 1200 300 160 418 1 = ⟨683794079745, 388096341634, 512670961626, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData418] <;> rfl

private theorem join419 : Landau.recursiveCertificateDataRange 1200 300 160 410 9 = ⟨6187878384915, 3480023218555, 4517527256867, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 8 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 8) (Landau.recursiveCertificateDataRange 1200 300 160 418 1) = _
  rw [join418, cell418] <;> rfl

private theorem cell419 : Landau.recursiveCertificateDataRange 1200 300 160 419 1 = ⟨682726707659, 388392908421, 515339731642, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData419] <;> rfl

private theorem join420 : Landau.recursiveCertificateDataRange 1200 300 160 410 10 = ⟨6870605092574, 3868416126976, 5032866988509, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 9 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 9) (Landau.recursiveCertificateDataRange 1200 300 160 419 1) = _
  rw [join419, cell419] <;> rfl

private theorem cell420 : Landau.recursiveCertificateDataRange 1200 300 160 420 1 = ⟨681692837175, 388738717679, 518010474768, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData420] <;> rfl

private theorem join421 : Landau.recursiveCertificateDataRange 1200 300 160 410 11 = ⟨7552297929749, 4257154844655, 5550877463277, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 10 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 10) (Landau.recursiveCertificateDataRange 1200 300 160 420 1) = _
  rw [join420, cell420] <;> rfl

private theorem cell421 : Landau.recursiveCertificateDataRange 1200 300 160 421 1 = ⟨680777914793, 389196856072, 520705659168, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData421] <;> rfl

private theorem join422 : Landau.recursiveCertificateDataRange 1200 300 160 410 12 = ⟨8233075844542, 4646351700727, 6071583122445, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 11 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 11) (Landau.recursiveCertificateDataRange 1200 300 160 421 1) = _
  rw [join421, cell421] <;> rfl

private theorem cell422 : Landau.recursiveCertificateDataRange 1200 300 160 422 1 = ⟨679786824847, 389587457755, 523410143889, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData422] <;> rfl

private theorem join423 : Landau.recursiveCertificateDataRange 1200 300 160 410 13 = ⟨8912862669389, 5035939158482, 6594993266334, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 12 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 12) (Landau.recursiveCertificateDataRange 1200 300 160 422 1) = _
  rw [join422, cell422] <;> rfl

private theorem cell423 : Landau.recursiveCertificateDataRange 1200 300 160 423 1 = ⟨679006612220, 389879306261, 526442300131, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData423] <;> rfl

private theorem join424 : Landau.recursiveCertificateDataRange 1200 300 160 410 14 = ⟨9591869281609, 5425818464743, 7121435566465, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 13 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 13) (Landau.recursiveCertificateDataRange 1200 300 160 423 1) = _
  rw [join423, cell423] <;> rfl

private theorem cell424 : Landau.recursiveCertificateDataRange 1200 300 160 424 1 = ⟨678021428469, 390278386724, 529180404552, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData424] <;> rfl

private theorem join425 : Landau.recursiveCertificateDataRange 1200 300 160 410 15 = ⟨10269890710078, 5816096851467, 7650615971017, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 14 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 14) (Landau.recursiveCertificateDataRange 1200 300 160 424 1) = _
  rw [join424, cell424] <;> rfl

private theorem cell425 : Landau.recursiveCertificateDataRange 1200 300 160 425 1 = ⟨677084320229, 390734110532, 531928203888, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData425] <;> rfl

private theorem join426 : Landau.recursiveCertificateDataRange 1200 300 160 410 16 = ⟨10946975030307, 6206830961999, 8182544174905, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 15 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 15) (Landau.recursiveCertificateDataRange 1200 300 160 425 1) = _
  rw [join425, cell425] <;> rfl

private theorem cell426 : Landau.recursiveCertificateDataRange 1200 300 160 426 1 = ⟨675912935116, 390956476763, 534693459000, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData426] <;> rfl

private theorem join427 : Landau.recursiveCertificateDataRange 1200 300 160 410 17 = ⟨11622887965423, 6597787438762, 8717237633905, 17⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 16 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 16) (Landau.recursiveCertificateDataRange 1200 300 160 426 1) = _
  rw [join426, cell426] <;> rfl

private theorem cell427 : Landau.recursiveCertificateDataRange 1200 300 160 427 1 = ⟨674803225255, 391249381046, 537468338874, 1⟩ := by
  rw [oneCellRange, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCellData427] <;> rfl

private theorem join428 : Landau.recursiveCertificateDataRange 1200 300 160 410 18 = ⟨12297691190678, 6989036819808, 9254705972779, 18⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 410 17 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 410 17) (Landau.recursiveCertificateDataRange 1200 300 160 427 1) = _
  rw [join427, cell427] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells410Through427 : Landau.recursiveCertificateDataRange 1200 300 160 410 18 = ⟨12297691190678, 6989036819808, 9254705972779, 18⟩ := join428
