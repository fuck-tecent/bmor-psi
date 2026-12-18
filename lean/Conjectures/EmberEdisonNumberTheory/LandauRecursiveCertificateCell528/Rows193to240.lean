import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR193to208
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR209to224
import Conjectures.EmberEdisonNumberTheory.Landau528TripleR225to240

private theorem addChunks (start left right : Nat) :
    Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) start (left + right) = Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) start left + Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) (start + left) right := by
  unfold Landau.weightedTripleChunk
  simpa only [Nat.add_assoc] using
    Landau.range_map_sum_add (fun j => Landau.weightedTripleRowTerm 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) (start + j + 1)) left right

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell528.Rows193to240 : Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 192 48 = 188128214694 := by
  have suffix : Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 208 32 = 129690598121 := by
    calc
      Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 208 32 = Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 208 16 + Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 224 16 := by
        simpa only [show (16 : Nat) + 16 = 32 from rfl, show (208 : Nat) + 16 = 224 from rfl] using
          (addChunks 208 16 16)
      _ = 129690598121 := by rw [Conjectures.EmberEdisonNumberTheory.Landau528TripleR209to224, Conjectures.EmberEdisonNumberTheory.Landau528TripleR225to240] <;> rfl
  calc
    Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 192 48 = Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 192 16 + Landau.weightedTripleChunk 1200 300 528 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 528 - 3) (72 * 1200 * 300)) 208 32 := by
      simpa only [show (16 : Nat) + 32 = 48 from rfl, show (192 : Nat) + 16 = 208 from rfl] using
        (addChunks 192 16 32)
    _ = 188128214694 := by rw [Conjectures.EmberEdisonNumberTheory.Landau528TripleR193to208, suffix] <;> rfl
