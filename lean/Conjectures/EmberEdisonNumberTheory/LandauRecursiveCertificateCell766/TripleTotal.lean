import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows271To299

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleTotal : Landau.weightedTripleLower 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) = 3102290853365 := by
  let lengths : List Nat := [52, 44, 38, 30, 28, 26, 26, 26, 29]
  rewrite [Landau.weightedTripleLower_eq_chunks 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) lengths (by decide)]
  change ([Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 0 52,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 52 44,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 96 38,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 134 30,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 164 28,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 192 26,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 218 26,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 244 26,
    Landau.weightedTripleChunk 1200 300 766 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 766 - 3) (72 * 1200 * 300)) 270 29] : List Nat).sum = _
  rewrite [Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows1To52,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows53To96,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows97To134,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows135To164,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows165To192,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows193To218,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows219To244,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows245To270,
    Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TripleRows271To299]
  rfl
