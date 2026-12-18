import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateBlock2FromIntervals :
  ∀ (h384 : Landau.recursiveCertificateDataRange 1200 300 160 384 112 = ⟨73992795313784, 44287442714549, 65356862093415, 112⟩)
  (h496 : Landau.recursiveCertificateDataRange 1200 300 160 496 16 = ⟨9431657159993, 6677077780752, 12975486976256, 16⟩)
  (h512 : Landau.recursiveCertificateDataRange 1200 300 160 512 16 = ⟨9101159120442, 6769196510681, 14157979630083, 16⟩)
  (h528 : Landau.recursiveCertificateDataRange 1200 300 160 528 16 = ⟨8738490289009, 6857524501455, 15450729521463, 16⟩)
  (h544 : Landau.recursiveCertificateDataRange 1200 300 160 544 16 = ⟨8340231094068, 6944438362870, 16864033065065, 16⟩)
  (h560 : Landau.recursiveCertificateDataRange 1200 300 160 560 16 = ⟨7906367385976, 7033143112057, 18413001719423, 16⟩),
  Landau.recursiveCertificateDataRange 1200 300 160 384 192 = ⟨117510700363272, 78568822982364, 143218093005705, 192⟩ := by
  intro h384 h496 h512 h528 h544 h560
  have hTail560 : Landau.recursiveCertificateDataRange 1200 300 160 560 16 = ⟨7906367385976, 7033143112057, 18413001719423, 16⟩ := h560
  have hTail544 : Landau.recursiveCertificateDataRange 1200 300 160 544 32 = ⟨16246598480044, 13977581474927, 35277034784488, 32⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 544 16 16).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 544 16) (Landau.recursiveCertificateDataRange 1200 300 160 560 16) = _
    rw [h544, hTail560] <;> rfl
  have hTail528 : Landau.recursiveCertificateDataRange 1200 300 160 528 48 = ⟨24985088769053, 20835105976382, 50727764305951, 48⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 16 32).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 528 16) (Landau.recursiveCertificateDataRange 1200 300 160 544 32) = _
    rw [h528, hTail544] <;> rfl
  have hTail512 : Landau.recursiveCertificateDataRange 1200 300 160 512 64 = ⟨34086247889495, 27604302487063, 64885743936034, 64⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 512 16 48).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 512 16) (Landau.recursiveCertificateDataRange 1200 300 160 528 48) = _
    rw [h512, hTail528] <;> rfl
  have hTail496 : Landau.recursiveCertificateDataRange 1200 300 160 496 80 = ⟨43517905049488, 34281380267815, 77861230912290, 80⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 496 16 64).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 496 16) (Landau.recursiveCertificateDataRange 1200 300 160 512 64) = _
    rw [h496, hTail512] <;> rfl
  have hTail384 : Landau.recursiveCertificateDataRange 1200 300 160 384 192 = ⟨117510700363272, 78568822982364, 143218093005705, 192⟩ := by
    refine (Landau.recursiveCertificateDataRange_add 1200 300 160 384 112 80).trans ?_
    change Landau.addRecursiveCertificateData
      (Landau.recursiveCertificateDataRange 1200 300 160 384 112) (Landau.recursiveCertificateDataRange 1200 300 160 496 80) = _
    rw [h384, hTail496] <;> rfl
  exact hTail384
