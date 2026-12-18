import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd.Partition
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell528
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell529
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell530
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell531
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell532
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell533
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell534
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell535
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell536
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell537
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell538
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell539
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell540
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell541
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell542
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell543

private theorem join530 : Landau.recursiveCertificateDataRange 1200 300 160 528 2 = ⟨1112199326639, 851824764640, 1858223899137, 2⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 1 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 1) (Landau.recursiveCertificateDataRange 1200 300 160 529 1) = _
  rw [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell528, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell529] <;> rfl

private theorem join531 : Landau.recursiveCertificateDataRange 1200 300 160 528 3 = ⟨1666245028821, 1278272831184, 2795045428566, 3⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 2 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 2) (Landau.recursiveCertificateDataRange 1200 300 160 530 1) = _
  rw [join530, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell530] <;> rfl

private theorem join532 : Landau.recursiveCertificateDataRange 1200 300 160 528 4 = ⟨2218740748723, 1705179011972, 3736773333466, 4⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 3 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 3) (Landau.recursiveCertificateDataRange 1200 300 160 531 1) = _
  rw [join531, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell531] <;> rfl

private theorem join533 : Landau.recursiveCertificateDataRange 1200 300 160 528 5 = ⟨2770238007769, 2132385031325, 4684153964896, 5⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 4 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 4) (Landau.recursiveCertificateDataRange 1200 300 160 532 1) = _
  rw [join532, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell532] <;> rfl

private theorem join534 : Landau.recursiveCertificateDataRange 1200 300 160 528 6 = ⟨3320091390639, 2559969789878, 5636499813840, 6⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 5 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 5) (Landau.recursiveCertificateDataRange 1200 300 160 533 1) = _
  rw [join533, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell533] <;> rfl

private theorem join535 : Landau.recursiveCertificateDataRange 1200 300 160 528 7 = ⟨3868288506953, 2987892079431, 6593876760196, 7⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 6 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 6) (Landau.recursiveCertificateDataRange 1200 300 160 534 1) = _
  rw [join534, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell534] <;> rfl

private theorem join536 : Landau.recursiveCertificateDataRange 1200 300 160 528 8 = ⟨4414886019826, 3416262548638, 7556268137050, 8⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 7 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 7) (Landau.recursiveCertificateDataRange 1200 300 160 535 1) = _
  rw [join535, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell535] <;> rfl

private theorem join537 : Landau.recursiveCertificateDataRange 1200 300 160 528 9 = ⟨4960462575548, 3844937616906, 8524433748991, 9⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 8 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 8) (Landau.recursiveCertificateDataRange 1200 300 160 536 1) = _
  rw [join536, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell536] <;> rfl

private theorem join538 : Landau.recursiveCertificateDataRange 1200 300 160 528 10 = ⟨5504490782114, 4274128636457, 9497672690723, 10⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 9 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 9) (Landau.recursiveCertificateDataRange 1200 300 160 537 1) = _
  rw [join537, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell537] <;> rfl

private theorem join539 : Landau.recursiveCertificateDataRange 1200 300 160 528 11 = ⟨6046873314870, 4703703043706, 10476058303477, 11⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 10 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 10) (Landau.recursiveCertificateDataRange 1200 300 160 538 1) = _
  rw [join538, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell538] <;> rfl

private theorem join540 : Landau.recursiveCertificateDataRange 1200 300 160 528 12 = ⟨6588204390798, 5133571249348, 11460312761036, 12⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 11 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 11) (Landau.recursiveCertificateDataRange 1200 300 160 539 1) = _
  rw [join539, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell539] <;> rfl

private theorem join541 : Landau.recursiveCertificateDataRange 1200 300 160 528 13 = ⟨7127882795236, 5563885339999, 12449721397381, 13⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 12 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 12) (Landau.recursiveCertificateDataRange 1200 300 160 540 1) = _
  rw [join540, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell540] <;> rfl

private theorem join542 : Landau.recursiveCertificateDataRange 1200 300 160 528 14 = ⟨7666046010056, 5994789971940, 13444315943137, 14⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 13 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 13) (Landau.recursiveCertificateDataRange 1200 300 160 541 1) = _
  rw [join541, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell541] <;> rfl

private theorem join543 : Landau.recursiveCertificateDataRange 1200 300 160 528 15 = ⟨8203083598625, 6425936966481, 14444873317318, 15⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 14 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 14) (Landau.recursiveCertificateDataRange 1200 300 160 542 1) = _
  rw [join542, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell542] <;> rfl

private theorem join544 : Landau.recursiveCertificateDataRange 1200 300 160 528 16 = ⟨8738490289009, 6857524501455, 15450729521463, 16⟩ := by
  refine (Landau.recursiveCertificateDataRange_add 1200 300 160 528 15 1).trans ?_
  change Landau.addRecursiveCertificateData
    (Landau.recursiveCertificateDataRange 1200 300 160 528 15) (Landau.recursiveCertificateDataRange 1200 300 160 543 1) = _
  rw [join543, Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell543] <;> rfl

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCells528Through543 : Landau.recursiveCertificateDataRange 1200 300 160 528 16 = ⟨8738490289009, 6857524501455, 15450729521463, 16⟩ := join544
