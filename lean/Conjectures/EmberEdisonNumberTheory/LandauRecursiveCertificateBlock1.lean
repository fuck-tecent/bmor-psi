import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg0
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg1
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg2
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg3
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells352Through367
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1 :
    Landau.recursiveCertificateDataRange 1200 300 160 192 192 = ⟨151615832402575, 66017311073159, 51568363842395, 192⟩ := by
  have suffix382 : Landau.recursiveCertificateDataRange 1200 300 160 382 2 = ⟨1433327279483, 751981576049, 850287618709, 2⟩ := Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells382Part383
  have suffix380 : Landau.recursiveCertificateDataRange 1200 300 160 380 4 = ⟨2870325051257, 1502624682933, 1691796910641, 4⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 380 2 2).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 380 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 382 2) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells380Part381, suffix382] <;> rfl
  have suffix378 : Landau.recursiveCertificateDataRange 1200 300 160 378 6 = ⟨4310851714282, 2252009597908, 2524418625479, 6⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 378 2 4).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 378 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 380 4) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells378Part379, suffix380] <;> rfl
  have suffix376 : Landau.recursiveCertificateDataRange 1200 300 160 376 8 = ⟨5754718382627, 2999966041142, 3348245476381, 8⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 376 2 6).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 376 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 378 6) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells376Part377, suffix378] <;> rfl
  have suffix374 : Landau.recursiveCertificateDataRange 1200 300 160 374 10 = ⟨7202346358233, 3746739262311, 4163563542528, 10⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 374 2 8).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 374 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 376 8) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells374Part375, suffix376] <;> rfl
  have suffix372 : Landau.recursiveCertificateDataRange 1200 300 160 372 12 = ⟨8653425376409, 4492046511673, 4970454062663, 12⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 372 2 10).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 372 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 374 10) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells372Part373, suffix374] <;> rfl
  have suffix370 : Landau.recursiveCertificateDataRange 1200 300 160 370 14 = ⟨10108050377032, 5236188738681, 5768818523867, 14⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 370 2 12).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 370 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 372 12) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells370Part371, suffix372] <;> rfl
  have suffix368 : Landau.recursiveCertificateDataRange 1200 300 160 368 16 = ⟨11566007169472, 5978949580346, 6558765355712, 16⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 368 2 14).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 368 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 370 14) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells368Part369, suffix370] <;> rfl
  have suffix352 : Landau.recursiveCertificateDataRange 1200 300 160 352 32 = ⟨23353331171410, 11873256913919, 12589434725785, 32⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 352 16 16).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 352 16)
      (Landau.recursiveCertificateDataRange 1200 300 160 368 16) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells352Through367, suffix368] <;> rfl
  have suffix350 : Landau.recursiveCertificateDataRange 1200 300 160 350 34 = ⟨24841771082839, 12604137272623, 13308152964959, 34⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 350 2 32).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 350 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 352 32) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351, suffix352] <;> rfl
  have suffix348 : Landau.recursiveCertificateDataRange 1200 300 160 348 36 = ⟨26333517857443, 13333650406288, 14019412417838, 36⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 348 2 34).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 348 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 350 34) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells348Part349, suffix350] <;> rfl
  have suffix346 : Landau.recursiveCertificateDataRange 1200 300 160 346 38 = ⟨27828674382851, 14061916333896, 14723289620675, 38⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 346 2 36).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 346 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 348 36) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells346Part347, suffix348] <;> rfl
  have suffix344 : Landau.recursiveCertificateDataRange 1200 300 160 344 40 = ⟨29327075734584, 14788793844678, 15419853471694, 40⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 344 2 38).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 344 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 346 38) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells344Part345, suffix346] <;> rfl
  have suffix342 : Landau.recursiveCertificateDataRange 1200 300 160 342 42 = ⟨30828874591613, 15514453068667, 16109178089994, 42⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 342 2 40).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 342 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 344 40) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells342Part343, suffix344] <;> rfl
  have suffix340 : Landau.recursiveCertificateDataRange 1200 300 160 340 44 = ⟨32333629028648, 16238576487688, 16791229611737, 44⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 340 2 42).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 340 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 342 42) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells340Part341, suffix342] <;> rfl
  have suffix338 : Landau.recursiveCertificateDataRange 1200 300 160 338 46 = ⟨33841821162184, 16961670147320, 17466073636260, 46⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 338 2 44).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 338 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 340 44) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells338Part339, suffix340] <;> rfl
  have suffix336 : Landau.recursiveCertificateDataRange 1200 300 160 336 48 = ⟨35353023560370, 17683207162077, 18133898144560, 48⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 336 2 46).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 336 2)
      (Landau.recursiveCertificateDataRange 1200 300 160 338 46) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells336Part337, suffix338] <;> rfl
  have suffix320 : Landau.recursiveCertificateDataRange 1200 300 160 320 64 = ⟨47558216187969, 23409441537359, 23231321236182, 64⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 320 16 48).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 320 16)
      (Landau.recursiveCertificateDataRange 1200 300 160 336 48) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells320Through335, suffix336] <;> rfl
  have suffix288 : Landau.recursiveCertificateDataRange 1200 300 160 288 96 = ⟨72556874137509, 34612272963137, 32222394947376, 96⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 288 32 64).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 288 32)
      (Landau.recursiveCertificateDataRange 1200 300 160 320 64) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg3, suffix320] <;> rfl
  have suffix256 : Landau.recursiveCertificateDataRange 1200 300 160 256 128 = ⟨98301135663263, 45487500847311, 39808930126162, 128⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 256 32 96).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 256 32)
      (Landau.recursiveCertificateDataRange 1200 300 160 288 96) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg2, suffix288] <;> rfl
  have suffix224 : Landau.recursiveCertificateDataRange 1200 300 160 224 160 = ⟨124730137666031, 56019471157010, 46198605404755, 160⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 224 32 128).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 224 32)
      (Landau.recursiveCertificateDataRange 1200 300 160 256 128) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg1, suffix256] <;> rfl
  have suffix192 : Landau.recursiveCertificateDataRange 1200 300 160 192 192 = ⟨151615832402575, 66017311073159, 51568363842395, 192⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 192 32 160).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 192 32)
      (Landau.recursiveCertificateDataRange 1200 300 160 224 160) = _
    rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock1Seg0, suffix224] <;> rfl
  exact suffix192
