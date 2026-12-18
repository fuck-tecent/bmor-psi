import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell1.ChunkReduction
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.TailLast
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.TripleHigh
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.TripleLow
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastWeightedTriple.FasterCoveringWeight
import Mathlib

section

/-
SPDX-License-Identifier: Apache-2.0
Combine accepted row certificates with the canonical Landau grid arithmetic.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauCertCell350.Assemble.Result

open Landau

private theorem cell350_wtl_chunk_00 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 0 16 = 145524671 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauRecursiveCertificateCell350Triple00

private theorem cell350_wtl_chunk_01 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 16 16 = 928059701 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR17to64.Rows17.replay

private theorem cell350_wtl_chunk_02 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 32 16 = 2266874623 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR17to64.Rows33.replay

private theorem cell350_wtl_chunk_03 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 48 16 = 3633251902 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR17to64.Rows49.replay

private theorem cell350_wtl_chunk_04 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 64 16 = 5112004722 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR65to112.Rows65.replay

private theorem cell350_wtl_chunk_05 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 80 16 = 7633768344 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR65to112.Rows81.replay

private theorem cell350_wtl_chunk_06 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 96 16 = 10107554438 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR65to112.Rows97.replay

private theorem cell350_wtl_chunk_07 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 112 16 = 12489541064 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR113to160.Rows113.replay

private theorem cell350_wtl_chunk_08 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 128 16 = 14767529724 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR113to160.Rows129.replay

private theorem cell350_wtl_chunk_09 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 144 16 = 16973016534 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR113to160.Rows145.replay

private theorem cell350_wtl_chunk_10 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 160 16 = 19128697315 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR161to208.Rows161.replay

private theorem cell350_wtl_chunk_11 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 176 16 = 21222415735 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR161to208.Rows177.replay

private theorem cell350_wtl_chunk_12 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 192 16 = 23245513531 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR161to208.Rows193.replay

private theorem cell350_wtl_chunk_13 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 208 16 = 25192415513 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR209to256.Rows209.replay

private theorem cell350_wtl_chunk_14 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 224 16 = 27006923060 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR209to256.Rows225.replay

private theorem cell350_wtl_chunk_15 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 240 16 = 28560817553 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR209to256.Rows241.replay

private theorem cell350_wtl_chunk_16 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 256 16 = 29857021654 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR257to295.Rows257.replay

private theorem cell350_wtl_chunk_17 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 272 16 = 30918766720 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR257to295.Rows273.replay

private theorem cell350_wtl_chunk_18 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 288 7 = 13805379270 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TripleR257to295.Rows289.replay

private theorem cell350_wtl_chunk_19 :
    Landau.weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300) (Landau.floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 295 4 = 7954973617 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauCert350TripleR296to299

private theorem cell350_tail_chunk_00 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 0 8 = 47360689173 :=
  Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauRecursiveCertificateCell350Tail00

private theorem cell350_tail_chunk_01 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 8 8 = 44084576954 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 8 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR9to40.Rows9.replay

private theorem cell350_tail_chunk_02 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 16 8 = 40855028783 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 16 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR9to40.Rows17.replay

private theorem cell350_tail_chunk_03 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 24 8 = 37576556119 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 24 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR9to40.Rows25.replay

private theorem cell350_tail_chunk_04 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 32 8 = 34353751054 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 32 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR9to40.Rows33.replay

private theorem cell350_tail_chunk_05 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 40 8 = 31085610831 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 40 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR41to72.Rows41.replay

private theorem cell350_tail_chunk_06 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 48 8 = 27768846414 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 48 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR41to72.Rows49.replay

private theorem cell350_tail_chunk_07 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 56 8 = 24520466192 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 56 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR41to72.Rows57.replay

private theorem cell350_tail_chunk_08 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 64 8 = 21188412514 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 64 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR41to72.Rows65.replay

private theorem cell350_tail_chunk_09 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 72 8 = 17890576873 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 72 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR73to104.Rows73.replay

private theorem cell350_tail_chunk_10 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 80 8 = 14592397462 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 80 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR73to104.Rows81.replay

private theorem cell350_tail_chunk_11 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 88 8 = 11195550578 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 88 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR73to104.Rows89.replay

private theorem cell350_tail_chunk_12 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 96 8 = 7763624735 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 96 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR73to104.Rows97.replay

private theorem cell350_tail_chunk_13 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 104 8 = 4246453764 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 104 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR105to136.Rows105.replay

private theorem cell350_tail_chunk_14 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 112 8 = 848044904 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 112 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR105to136.Rows113.replay

private theorem cell350_tail_chunk_15 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 120 8 = 0 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 120 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR105to136.Rows121.replay

private theorem cell350_tail_chunk_16 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 128 8 = 0 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 128 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR105to136.Rows129.replay

private theorem cell350_tail_chunk_17 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 136 8 = 0 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 136 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR137to160.Rows137.replay

private theorem cell350_tail_chunk_18 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 144 8 = 0 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 144 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR137to160.Rows145.replay

private theorem cell350_tail_chunk_19 :
    Landau.recursiveTailChunk (Landau.recursiveAlphaBounds 350 1200) 160 152 8 = 0 :=
  Eq.trans (Landau.recursiveTailChunkFast_eq (Landau.recursiveAlphaBounds 350 1200) 160 152 8).symm Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.Landau350TailR137to160.Rows153.replay

def cell350WtlLens : List Nat := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 7, 4]

theorem cell350_wtl_chunkList :
    chunkSums (fun index => weightedTripleRowTermFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) (index + 1))
      cell350WtlLens 0 =
      [weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 0 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 16 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 32 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 48 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 64 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 80 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 96 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 112 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 128 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 144 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 160 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 176 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 192 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 208 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 224 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 240 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 256 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 272 16,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 288 7,
       weightedTripleChunkFast 1200 300 350 (72 * 1200 * 300)
        (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) 295 4] := rfl

theorem cell350_triple_eq :
    weightedTripleLower 1200 300 350 (72 * 1200 * 300)
      (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) = 300950049691 := by
  rw [weightedTripleLower_eq_chunksFast 1200 300 350 (72 * 1200 * 300)
    (floorScaled (4 * 1200 + 5 * 350 - 3) (72 * 1200 * 300)) cell350WtlLens (by decide)]
  rw [cell350_wtl_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell350_wtl_chunk_00,
    cell350_wtl_chunk_01,
    cell350_wtl_chunk_02,
    cell350_wtl_chunk_03,
    cell350_wtl_chunk_04,
    cell350_wtl_chunk_05,
    cell350_wtl_chunk_06,
    cell350_wtl_chunk_07,
    cell350_wtl_chunk_08,
    cell350_wtl_chunk_09,
    cell350_wtl_chunk_10,
    cell350_wtl_chunk_11,
    cell350_wtl_chunk_12,
    cell350_wtl_chunk_13,
    cell350_wtl_chunk_14,
    cell350_wtl_chunk_15,
    cell350_wtl_chunk_16,
    cell350_wtl_chunk_17,
    cell350_wtl_chunk_18,
    cell350_wtl_chunk_19]
  all_goals decide +kernel

def cell350TailLens : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem cell350_tail_chunkList :
    chunkSums (recursiveTailRowLower (recursiveAlphaBounds 350 1200) 160) cell350TailLens 0 =
      [recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 0 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 8 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 16 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 24 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 32 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 40 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 48 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 56 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 64 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 72 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 80 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 88 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 96 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 104 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 112 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 120 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 128 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 136 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 144 8,
       recursiveTailChunk (recursiveAlphaBounds 350 1200) 160 152 8] := rfl

theorem cell350_tail_eq :
    recursiveTailLower (recursiveAlphaBounds 350 1200) 160 = 365330586350 := by
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 350 1200) 160 cell350TailLens (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 350 1200).gammaMin ∧
      (recursiveAlphaBounds 350 1200).tauMax < (recursiveAlphaBounds 350 1200).aMin := by
    decide
  rw [if_pos hguard]
  rw [cell350_tail_chunkList]
  simp only [
    List.sum_cons,
    List.sum_nil,
    Nat.add_zero,
    cell350_tail_chunk_00,
    cell350_tail_chunk_01,
    cell350_tail_chunk_02,
    cell350_tail_chunk_03,
    cell350_tail_chunk_04,
    cell350_tail_chunk_05,
    cell350_tail_chunk_06,
    cell350_tail_chunk_07,
    cell350_tail_chunk_08,
    cell350_tail_chunk_09,
    cell350_tail_chunk_10,
    cell350_tail_chunk_11,
    cell350_tail_chunk_12,
    cell350_tail_chunk_13,
    cell350_tail_chunk_14,
    cell350_tail_chunk_15,
    cell350_tail_chunk_16,
    cell350_tail_chunk_17,
    cell350_tail_chunk_18,
    cell350_tail_chunk_19]
  all_goals decide +kernel

set_option maxRecDepth 100000 in
theorem cell350_recursiveCellData :
    Landau.recursiveCellData 1200 300 160 350 = ⟨744696897676, 365330586350, 358423149458⟩ := by
  dsimp only [Landau.recursiveCellData]
  have hcut : ¬(122 * 12 * 1200 ≤ 100 * (14 * 1200 + 350) ∨ 1200 ≤ 350 + 1) := by decide
  have hwidth : ¬(4 * 1200 + 5 * 350 - 3 = 0) := by decide
  rw [if_neg hcut, if_neg hwidth]
  rw [cell350_triple_eq, cell350_tail_eq] <;> decide +kernel



private theorem oneCellRange (start : ℕ) :
    recursiveCertificateDataRange 1200 300 160 start 1 =
      (let cell := recursiveCellData 1200 300 160 start
       { savingSum := 0 + cell.saving
         tailSum := 0 + cell.tail
         a3Sum := 0 + cell.a3
         positive := 0 + if 0 < cell.saving then 1 else 0 }) := rfl

theorem cell350_certificateDataRange : recursiveCertificateDataRange 1200 300 160 350 1 = ⟨744696897676, 365330586350, 358423149458, 1⟩ := by
  rw [oneCellRange, cell350_recursiveCellData] <;> decide +kernel

end Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauCertCell350.Assemble.Result

end

section

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauCertCell350 : (Landau.recursiveCertificateDataRange 1200 300 160 350 1 = ⟨744696897676, 365330586350, 358423149458, 1⟩) := by
  exact Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCompactCells350Part351.Cell350.Original.LandauCertCell350.Assemble.Result.cell350_certificateDataRange

end
