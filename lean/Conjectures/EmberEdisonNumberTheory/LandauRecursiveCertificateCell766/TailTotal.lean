import Conjectures.EmberEdisonNumberTheory.LandauRecursiveFastTail.FastTail
import Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32
import Conjectures.EmberEdisonNumberTheory.Landau766TailR33to64
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows65To72
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows73To80
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows81To88
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows89To96
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows97To104
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows105To112
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows113To120
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows137To144
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows145To152
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal.Rows153To160

namespace Landau.WholeCell766.TailTotal

private theorem slow_eq_fast (start len : Nat) :
    recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 start len =
      recursiveTailChunkFast (recursiveAlphaBounds 766 1200) 160 start len := by
  exact (Landau.recursiveTailChunkFast_eq _ _ _ _).symm

theorem tailTotal : Landau.recursiveTailLower (Landau.recursiveAlphaBounds 766 1200) 160 = 432916320962 := by
  let lengths : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8]
  rw [recursiveTailLower_eq_chunks (recursiveAlphaBounds 766 1200) 160 lengths (by decide)]
  have hguard : 0 < (recursiveAlphaBounds 766 1200).gammaMin ∧
      (recursiveAlphaBounds 766 1200).tauMax < (recursiveAlphaBounds 766 1200).aMin := by decide
  rw [if_pos hguard]
  have chunks : chunkSums (recursiveTailRowLower (recursiveAlphaBounds 766 1200) 160)
      lengths 0 = [recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 0 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 8 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 16 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 24 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 32 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 40 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 48 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 56 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 64 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 72 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 80 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 88 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 96 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 104 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 112 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 120 16,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 136 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 144 8,
      recursiveTailChunk (recursiveAlphaBounds 766 1200) 160 152 8] := rfl
  rw [chunks]
  have h0 := (slow_eq_fast 0 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.1
  have h8 := (slow_eq_fast 8 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.2.1
  have h16 := (slow_eq_fast 16 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.2.2.1
  have h24 := (slow_eq_fast 24 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR1to32.2.2.2
  have h32 := (slow_eq_fast 32 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR33to64.1
  have h40 := (slow_eq_fast 40 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR33to64.2.1
  have h48 := (slow_eq_fast 48 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR33to64.2.2.1
  have h56 := (slow_eq_fast 56 8).trans Conjectures.EmberEdisonNumberTheory.Landau766TailR33to64.2.2.2
  have h120 := (slow_eq_fast 120 16).trans Conjectures.EmberEdisonNumberTheory.LandauRecursiveTailIntervalSweep
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero,
    h0, h8, h16, h24, h32, h40, h48, h56, rows65To72, rows73To80, rows81To88, rows89To96, rows97To104, rows105To112, rows113To120, h120, rows137To144, rows145To152, rows153To160]

end Landau.WholeCell766.TailTotal

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateCell766.TailTotal :
    Landau.recursiveTailLower (Landau.recursiveAlphaBounds 766 1200) 160 = 432916320962 :=
  Landau.WholeCell766.TailTotal.tailTotal
