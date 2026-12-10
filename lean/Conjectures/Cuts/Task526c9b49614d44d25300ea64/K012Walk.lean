import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T0s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T0s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T1s0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T1s1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2Ends0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K2T2Ends1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1EndT0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K1EndT1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0Ends0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K0Ends1

noncomputable section
namespace Ap2PowK012Walk
open Finset Ap2PowWords Ap2PowMomentEngine Ap2PowBanksAll Ap2PowScalar4 Ap2PowWalk

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private noncomputable def p0_2 : List (List (ℕ × ℕ)) :=
  [Ap2PowK2T0s0.p00_val, Ap2PowK2T1s0.p01_val, Ap2PowK2T2Ends0.p02_val]

private noncomputable def p1_2 : List (List (ℕ × ℕ)) :=
  [Ap2PowK2T0s1.p10_val, Ap2PowK2T1s1.p11_val, Ap2PowK2T2Ends1.p12_val]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def words2_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 2 p0_2 p1_2 Ap2PowK2T0s0.s8_0_2} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def words2 : List (ℕ × ℕ) := words2_raw.1

private theorem words2_eq : words2 = reconstructFromPairs 2 p0_2 p1_2 Ap2PowK2T0s0.s8_0_2 := words2_raw.2

private theorem words2_emp : words2.isEmpty = false := by
  have hp0 : ∀ t ≤ 2, PairSoundAt 2 0 t (p0_2.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Ap2PowK2T0s0.p00_sound
    · exact Ap2PowK2T1s0.p01_sound
    · exact Ap2PowK2T2Ends0.p02_sound
  have hp1 : ∀ t ≤ 2, PairSoundAt 2 1 t (p1_2.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Ap2PowK2T0s1.p10_sound
    · exact Ap2PowK2T1s1.p11_sound
    · exact Ap2PowK2T2Ends1.p12_sound
  have hr := (reconstructFromPairs_eq (by decide) (atom_logBin_supp 2 (by decide)) (scalar_bounds_all 2 (by decide))
    Ap2PowK2T0s0.s8_0_2_eq hp0 hp1).1
  refine isEmpty_false_of_len_pos ?_
  rw [words2_eq, hr]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ep_k2 : checkEndpointsFast 2 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_0 : checkChunkWide 2 0 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_1 : checkChunkWide 2 8192 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_2 : checkChunkWide 2 16384 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_3 : checkChunkWide 2 24576 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_4 : checkChunkWide 2 32768 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_5 : checkChunkWide 2 40960 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_6 : checkChunkWide 2 49152 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_7 : checkChunkWide 2 57344 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_8 : checkChunkWide 2 65536 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_9 : checkChunkWide 2 73728 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_10 : checkChunkWide 2 81920 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_11 : checkChunkWide 2 90112 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_12 : checkChunkWide 2 98304 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_13 : checkChunkWide 2 106496 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_14 : checkChunkWide 2 114688 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_15 : checkChunkWide 2 122880 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_16 : checkChunkWide 2 131072 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_17 : checkChunkWide 2 139264 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_18 : checkChunkWide 2 147456 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_19 : checkChunkWide 2 155648 8192 wm256.1 words2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk2_20 : checkChunkWide 2 163840 95 wm256.1 words2 = true := by decide +kernel

theorem psi_bound_k2 :
    ∀ a n : ℕ, a < 16 → a.Coprime 16 → 1000000000000 ≤ n → n < xCutK 2 →
      |∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 16 = a % 16),
          ArithmeticFunction.vonMangoldt m - (n : ℝ) / ((16 : ℕ).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hp0 : ∀ t ≤ 2, PairSoundAt 2 0 t (p0_2.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Ap2PowK2T0s0.p00_sound
    · exact Ap2PowK2T1s0.p01_sound
    · exact Ap2PowK2T2Ends0.p02_sound
  have hp1 : ∀ t ≤ 2, PairSoundAt 2 1 t (p1_2.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Ap2PowK2T0s1.p10_sound
    · exact Ap2PowK2T1s1.p11_sound
    · exact Ap2PowK2T2Ends1.p12_sound
  have hsupp := atom_logBin_supp 2 (by decide)
  have hb := scalar_bounds_all 2 (by decide)
  have hw0 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 0) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_0)
  have hw1 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 8192) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_1)
  have hw2 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 16384) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_2)
  have hw3 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 24576) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_3)
  have hw4 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 32768) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_4)
  have hw5 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 40960) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_5)
  have hw6 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 49152) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_6)
  have hw7 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 57344) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_7)
  have hw8 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 65536) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_8)
  have hw9 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 73728) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_9)
  have hw10 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 81920) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_10)
  have hw11 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 90112) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_11)
  have hw12 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 98304) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_12)
  have hw13 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 106496) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_13)
  have hw14 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 114688) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_14)
  have hw15 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 122880) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_15)
  have hw16 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 131072) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_16)
  have hw17 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 139264) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_17)
  have hw18 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 147456) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_18)
  have hw19 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 155648) (len := 8192) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_19)
  have hw20 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 2) (i0 := 163840) (len := 95) (by decide) hsupp hb Ap2PowK2T0s0.s8_0_2_eq hp0 hp1 (by rw [← words2_eq]; exact chk2_20)
  have h1 := walk_stitch hw0 hw1
  have h2 := walk_stitch h1 hw2
  have h3 := walk_stitch h2 hw3
  have h4 := walk_stitch h3 hw4
  have h5 := walk_stitch h4 hw5
  have h6 := walk_stitch h5 hw6
  have h7 := walk_stitch h6 hw7
  have h8 := walk_stitch h7 hw8
  have h9 := walk_stitch h8 hw9
  have h10 := walk_stitch h9 hw10
  have h11 := walk_stitch h10 hw11
  have h12 := walk_stitch h11 hw12
  have h13 := walk_stitch h12 hw13
  have h14 := walk_stitch h13 hw14
  have h15 := walk_stitch h14 hw15
  have h16 := walk_stitch h15 hw16
  have h17 := walk_stitch h16 hw17
  have h18 := walk_stitch h17 hw18
  have h19 := walk_stitch h18 hw19
  have h20 := walk_stitch h19 hw20
  refine walk_of_full_range (k := 2) (by decide) ep_k2 ?_
  rw [show 0 + (Ap2PowScalarChain.NGrid 2 - 1) = 163840 + 95 by decide]
  exact h20

private noncomputable def p0_1 : List (List (ℕ × ℕ)) :=
  [Ap2PowK1EndT0.p00_val, Ap2PowK1EndT1.p01_val]

private noncomputable def p1_1 : List (List (ℕ × ℕ)) :=
  [Ap2PowK1EndT0.p10_val, Ap2PowK1EndT1.p11_val]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def words1_raw :
    {w : List (ℕ × ℕ) // w = cond words2.isEmpty [] (reconstructFromPairs 1 p0_1 p1_1 Ap2PowK1EndT0.s8_0_1)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def words1 : List (ℕ × ℕ) := words1_raw.1

private theorem words1_eq : words1 = reconstructFromPairs 1 p0_1 p1_1 Ap2PowK1EndT0.s8_0_1 := by refine words1_raw.2.trans ?_; rw [words2_emp, cond_false_eq]

private theorem words1_emp : words1.isEmpty = false := by
  have hp0 : ∀ t ≤ 1, PairSoundAt 1 0 t (p0_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Ap2PowK1EndT0.p00_sound
    · exact Ap2PowK1EndT1.p01_sound
  have hp1 : ∀ t ≤ 1, PairSoundAt 1 1 t (p1_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Ap2PowK1EndT0.p10_sound
    · exact Ap2PowK1EndT1.p11_sound
  have hr := (reconstructFromPairs_eq (by decide) (atom_logBin_supp 1 (by decide)) (scalar_bounds_all 1 (by decide))
    Ap2PowK1EndT0.s8_0_1_eq hp0 hp1).1
  refine isEmpty_false_of_len_pos ?_
  rw [words1_eq, hr]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ep_k1 : checkEndpointsFast 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_0 : checkChunkWide 1 0 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_1 : checkChunkWide 1 8192 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_2 : checkChunkWide 1 16384 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_3 : checkChunkWide 1 24576 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_4 : checkChunkWide 1 32768 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_5 : checkChunkWide 1 40960 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_6 : checkChunkWide 1 49152 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_7 : checkChunkWide 1 57344 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_8 : checkChunkWide 1 65536 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_9 : checkChunkWide 1 73728 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_10 : checkChunkWide 1 81920 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_11 : checkChunkWide 1 90112 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_12 : checkChunkWide 1 98304 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_13 : checkChunkWide 1 106496 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_14 : checkChunkWide 1 114688 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_15 : checkChunkWide 1 122880 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_16 : checkChunkWide 1 131072 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_17 : checkChunkWide 1 139264 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_18 : checkChunkWide 1 147456 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_19 : checkChunkWide 1 155648 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_20 : checkChunkWide 1 163840 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_21 : checkChunkWide 1 172032 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_22 : checkChunkWide 1 180224 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_23 : checkChunkWide 1 188416 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_24 : checkChunkWide 1 196608 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_25 : checkChunkWide 1 204800 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_26 : checkChunkWide 1 212992 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_27 : checkChunkWide 1 221184 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_28 : checkChunkWide 1 229376 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_29 : checkChunkWide 1 237568 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_30 : checkChunkWide 1 245760 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_31 : checkChunkWide 1 253952 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_32 : checkChunkWide 1 262144 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_33 : checkChunkWide 1 270336 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_34 : checkChunkWide 1 278528 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_35 : checkChunkWide 1 286720 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_36 : checkChunkWide 1 294912 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_37 : checkChunkWide 1 303104 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_38 : checkChunkWide 1 311296 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_39 : checkChunkWide 1 319488 8192 wm512.1 words1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk1_40 : checkChunkWide 1 327680 4417 wm512.1 words1 = true := by decide +kernel

theorem psi_bound_k1 :
    ∀ a n : ℕ, a < 8 → a.Coprime 8 → 1000000000000 ≤ n → n < xCutK 1 →
      |∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 8 = a % 8),
          ArithmeticFunction.vonMangoldt m - (n : ℝ) / ((8 : ℕ).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hp0 : ∀ t ≤ 1, PairSoundAt 1 0 t (p0_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Ap2PowK1EndT0.p00_sound
    · exact Ap2PowK1EndT1.p01_sound
  have hp1 : ∀ t ≤ 1, PairSoundAt 1 1 t (p1_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Ap2PowK1EndT0.p10_sound
    · exact Ap2PowK1EndT1.p11_sound
  have hsupp := atom_logBin_supp 1 (by decide)
  have hb := scalar_bounds_all 1 (by decide)
  have hw0 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 0) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_0)
  have hw1 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 8192) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_1)
  have hw2 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 16384) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_2)
  have hw3 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 24576) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_3)
  have hw4 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 32768) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_4)
  have hw5 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 40960) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_5)
  have hw6 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 49152) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_6)
  have hw7 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 57344) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_7)
  have hw8 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 65536) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_8)
  have hw9 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 73728) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_9)
  have hw10 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 81920) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_10)
  have hw11 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 90112) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_11)
  have hw12 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 98304) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_12)
  have hw13 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 106496) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_13)
  have hw14 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 114688) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_14)
  have hw15 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 122880) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_15)
  have hw16 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 131072) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_16)
  have hw17 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 139264) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_17)
  have hw18 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 147456) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_18)
  have hw19 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 155648) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_19)
  have hw20 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 163840) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_20)
  have hw21 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 172032) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_21)
  have hw22 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 180224) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_22)
  have hw23 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 188416) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_23)
  have hw24 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 196608) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_24)
  have hw25 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 204800) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_25)
  have hw26 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 212992) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_26)
  have hw27 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 221184) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_27)
  have hw28 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 229376) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_28)
  have hw29 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 237568) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_29)
  have hw30 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 245760) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_30)
  have hw31 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 253952) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_31)
  have hw32 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 262144) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_32)
  have hw33 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 270336) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_33)
  have hw34 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 278528) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_34)
  have hw35 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 286720) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_35)
  have hw36 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 294912) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_36)
  have hw37 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 303104) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_37)
  have hw38 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 311296) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_38)
  have hw39 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 319488) (len := 8192) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_39)
  have hw40 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 1) (i0 := 327680) (len := 4417) (by decide) hsupp hb Ap2PowK1EndT0.s8_0_1_eq hp0 hp1 (by rw [← words1_eq]; exact chk1_40)
  have h1 := walk_stitch hw0 hw1
  have h2 := walk_stitch h1 hw2
  have h3 := walk_stitch h2 hw3
  have h4 := walk_stitch h3 hw4
  have h5 := walk_stitch h4 hw5
  have h6 := walk_stitch h5 hw6
  have h7 := walk_stitch h6 hw7
  have h8 := walk_stitch h7 hw8
  have h9 := walk_stitch h8 hw9
  have h10 := walk_stitch h9 hw10
  have h11 := walk_stitch h10 hw11
  have h12 := walk_stitch h11 hw12
  have h13 := walk_stitch h12 hw13
  have h14 := walk_stitch h13 hw14
  have h15 := walk_stitch h14 hw15
  have h16 := walk_stitch h15 hw16
  have h17 := walk_stitch h16 hw17
  have h18 := walk_stitch h17 hw18
  have h19 := walk_stitch h18 hw19
  have h20 := walk_stitch h19 hw20
  have h21 := walk_stitch h20 hw21
  have h22 := walk_stitch h21 hw22
  have h23 := walk_stitch h22 hw23
  have h24 := walk_stitch h23 hw24
  have h25 := walk_stitch h24 hw25
  have h26 := walk_stitch h25 hw26
  have h27 := walk_stitch h26 hw27
  have h28 := walk_stitch h27 hw28
  have h29 := walk_stitch h28 hw29
  have h30 := walk_stitch h29 hw30
  have h31 := walk_stitch h30 hw31
  have h32 := walk_stitch h31 hw32
  have h33 := walk_stitch h32 hw33
  have h34 := walk_stitch h33 hw34
  have h35 := walk_stitch h34 hw35
  have h36 := walk_stitch h35 hw36
  have h37 := walk_stitch h36 hw37
  have h38 := walk_stitch h37 hw38
  have h39 := walk_stitch h38 hw39
  have h40 := walk_stitch h39 hw40
  refine walk_of_full_range (k := 1) (by decide) ep_k1 ?_
  rw [show 0 + (Ap2PowScalarChain.NGrid 1 - 1) = 327680 + 4417 by decide]
  exact h40

private noncomputable def p0_0 : List (List (ℕ × ℕ)) :=
  [Ap2PowK0Ends0.p00_val]

private noncomputable def p1_0 : List (List (ℕ × ℕ)) :=
  [Ap2PowK0Ends1.p10_val]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def words0_raw :
    {w : List (ℕ × ℕ) // w = cond words1.isEmpty [] (reconstructFromPairs 0 p0_0 p1_0 Ap2PowK0Ends0.s8_0_0)} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def words0 : List (ℕ × ℕ) := words0_raw.1

private theorem words0_eq : words0 = reconstructFromPairs 0 p0_0 p1_0 Ap2PowK0Ends0.s8_0_0 := by refine words0_raw.2.trans ?_; rw [words1_emp, cond_false_eq]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ep_k0 : checkEndpointsFast 0 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_0 : checkChunkWide 0 0 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_1 : checkChunkWide 0 8192 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_2 : checkChunkWide 0 16384 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_3 : checkChunkWide 0 24576 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_4 : checkChunkWide 0 32768 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_5 : checkChunkWide 0 40960 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_6 : checkChunkWide 0 49152 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_7 : checkChunkWide 0 57344 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_8 : checkChunkWide 0 65536 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_9 : checkChunkWide 0 73728 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_10 : checkChunkWide 0 81920 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_11 : checkChunkWide 0 90112 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_12 : checkChunkWide 0 98304 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_13 : checkChunkWide 0 106496 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_14 : checkChunkWide 0 114688 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_15 : checkChunkWide 0 122880 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_16 : checkChunkWide 0 131072 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_17 : checkChunkWide 0 139264 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_18 : checkChunkWide 0 147456 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_19 : checkChunkWide 0 155648 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_20 : checkChunkWide 0 163840 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_21 : checkChunkWide 0 172032 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_22 : checkChunkWide 0 180224 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_23 : checkChunkWide 0 188416 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_24 : checkChunkWide 0 196608 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_25 : checkChunkWide 0 204800 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_26 : checkChunkWide 0 212992 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_27 : checkChunkWide 0 221184 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_28 : checkChunkWide 0 229376 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_29 : checkChunkWide 0 237568 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_30 : checkChunkWide 0 245760 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_31 : checkChunkWide 0 253952 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_32 : checkChunkWide 0 262144 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_33 : checkChunkWide 0 270336 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_34 : checkChunkWide 0 278528 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_35 : checkChunkWide 0 286720 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_36 : checkChunkWide 0 294912 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_37 : checkChunkWide 0 303104 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_38 : checkChunkWide 0 311296 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_39 : checkChunkWide 0 319488 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_40 : checkChunkWide 0 327680 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_41 : checkChunkWide 0 335872 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_42 : checkChunkWide 0 344064 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_43 : checkChunkWide 0 352256 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_44 : checkChunkWide 0 360448 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_45 : checkChunkWide 0 368640 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_46 : checkChunkWide 0 376832 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_47 : checkChunkWide 0 385024 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_48 : checkChunkWide 0 393216 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_49 : checkChunkWide 0 401408 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_50 : checkChunkWide 0 409600 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_51 : checkChunkWide 0 417792 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_52 : checkChunkWide 0 425984 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_53 : checkChunkWide 0 434176 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_54 : checkChunkWide 0 442368 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_55 : checkChunkWide 0 450560 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_56 : checkChunkWide 0 458752 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_57 : checkChunkWide 0 466944 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_58 : checkChunkWide 0 475136 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_59 : checkChunkWide 0 483328 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_60 : checkChunkWide 0 491520 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_61 : checkChunkWide 0 499712 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_62 : checkChunkWide 0 507904 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_63 : checkChunkWide 0 516096 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_64 : checkChunkWide 0 524288 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_65 : checkChunkWide 0 532480 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_66 : checkChunkWide 0 540672 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_67 : checkChunkWide 0 548864 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_68 : checkChunkWide 0 557056 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_69 : checkChunkWide 0 565248 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_70 : checkChunkWide 0 573440 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_71 : checkChunkWide 0 581632 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_72 : checkChunkWide 0 589824 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_73 : checkChunkWide 0 598016 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_74 : checkChunkWide 0 606208 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_75 : checkChunkWide 0 614400 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_76 : checkChunkWide 0 622592 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_77 : checkChunkWide 0 630784 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_78 : checkChunkWide 0 638976 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_79 : checkChunkWide 0 647168 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_80 : checkChunkWide 0 655360 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_81 : checkChunkWide 0 663552 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_82 : checkChunkWide 0 671744 8192 wm512.1 words0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk0_83 : checkChunkWide 0 679936 4279 wm512.1 words0 = true := by decide +kernel

theorem psi_bound_k0 :
    ∀ a n : ℕ, a < 4 → a.Coprime 4 → 1000000000000 ≤ n → n < xCutK 0 →
      |∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 4 = a % 4),
          ArithmeticFunction.vonMangoldt m - (n : ℝ) / ((4 : ℕ).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hp0 : ∀ t ≤ 0, PairSoundAt 0 0 t (p0_0.getD t []) := by
    intro t ht
    have h0 : t = 0 := by omega
    subst h0
    exact Ap2PowK0Ends0.p00_sound
  have hp1 : ∀ t ≤ 0, PairSoundAt 0 1 t (p1_0.getD t []) := by
    intro t ht
    have h0 : t = 0 := by omega
    subst h0
    exact Ap2PowK0Ends1.p10_sound
  have hsupp := atom_logBin_supp 0 (by decide)
  have hb := scalar_bounds_all 0 (by decide)
  have hw0 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 0) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_0)
  have hw1 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 8192) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_1)
  have hw2 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 16384) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_2)
  have hw3 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 24576) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_3)
  have hw4 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 32768) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_4)
  have hw5 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 40960) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_5)
  have hw6 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 49152) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_6)
  have hw7 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 57344) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_7)
  have hw8 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 65536) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_8)
  have hw9 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 73728) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_9)
  have hw10 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 81920) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_10)
  have hw11 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 90112) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_11)
  have hw12 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 98304) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_12)
  have hw13 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 106496) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_13)
  have hw14 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 114688) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_14)
  have hw15 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 122880) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_15)
  have hw16 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 131072) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_16)
  have hw17 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 139264) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_17)
  have hw18 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 147456) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_18)
  have hw19 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 155648) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_19)
  have hw20 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 163840) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_20)
  have hw21 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 172032) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_21)
  have hw22 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 180224) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_22)
  have hw23 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 188416) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_23)
  have hw24 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 196608) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_24)
  have hw25 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 204800) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_25)
  have hw26 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 212992) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_26)
  have hw27 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 221184) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_27)
  have hw28 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 229376) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_28)
  have hw29 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 237568) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_29)
  have hw30 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 245760) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_30)
  have hw31 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 253952) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_31)
  have hw32 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 262144) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_32)
  have hw33 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 270336) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_33)
  have hw34 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 278528) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_34)
  have hw35 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 286720) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_35)
  have hw36 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 294912) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_36)
  have hw37 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 303104) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_37)
  have hw38 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 311296) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_38)
  have hw39 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 319488) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_39)
  have hw40 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 327680) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_40)
  have hw41 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 335872) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_41)
  have hw42 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 344064) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_42)
  have hw43 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 352256) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_43)
  have hw44 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 360448) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_44)
  have hw45 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 368640) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_45)
  have hw46 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 376832) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_46)
  have hw47 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 385024) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_47)
  have hw48 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 393216) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_48)
  have hw49 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 401408) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_49)
  have hw50 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 409600) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_50)
  have hw51 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 417792) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_51)
  have hw52 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 425984) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_52)
  have hw53 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 434176) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_53)
  have hw54 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 442368) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_54)
  have hw55 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 450560) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_55)
  have hw56 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 458752) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_56)
  have hw57 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 466944) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_57)
  have hw58 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 475136) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_58)
  have hw59 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 483328) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_59)
  have hw60 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 491520) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_60)
  have hw61 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 499712) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_61)
  have hw62 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 507904) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_62)
  have hw63 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 516096) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_63)
  have hw64 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 524288) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_64)
  have hw65 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 532480) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_65)
  have hw66 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 540672) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_66)
  have hw67 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 548864) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_67)
  have hw68 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 557056) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_68)
  have hw69 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 565248) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_69)
  have hw70 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 573440) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_70)
  have hw71 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 581632) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_71)
  have hw72 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 589824) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_72)
  have hw73 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 598016) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_73)
  have hw74 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 606208) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_74)
  have hw75 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 614400) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_75)
  have hw76 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 622592) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_76)
  have hw77 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 630784) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_77)
  have hw78 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 638976) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_78)
  have hw79 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 647168) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_79)
  have hw80 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 655360) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_80)
  have hw81 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 663552) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_81)
  have hw82 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 671744) (len := 8192) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_82)
  have hw83 := walk_chunk_sound_wide 512 (by decide) (by decide) wm512.2 (k := 0) (i0 := 679936) (len := 4279) (by decide) hsupp hb Ap2PowK0Ends0.s8_0_0_eq hp0 hp1 (by rw [← words0_eq]; exact chk0_83)
  have h1 := walk_stitch hw0 hw1
  have h2 := walk_stitch h1 hw2
  have h3 := walk_stitch h2 hw3
  have h4 := walk_stitch h3 hw4
  have h5 := walk_stitch h4 hw5
  have h6 := walk_stitch h5 hw6
  have h7 := walk_stitch h6 hw7
  have h8 := walk_stitch h7 hw8
  have h9 := walk_stitch h8 hw9
  have h10 := walk_stitch h9 hw10
  have h11 := walk_stitch h10 hw11
  have h12 := walk_stitch h11 hw12
  have h13 := walk_stitch h12 hw13
  have h14 := walk_stitch h13 hw14
  have h15 := walk_stitch h14 hw15
  have h16 := walk_stitch h15 hw16
  have h17 := walk_stitch h16 hw17
  have h18 := walk_stitch h17 hw18
  have h19 := walk_stitch h18 hw19
  have h20 := walk_stitch h19 hw20
  have h21 := walk_stitch h20 hw21
  have h22 := walk_stitch h21 hw22
  have h23 := walk_stitch h22 hw23
  have h24 := walk_stitch h23 hw24
  have h25 := walk_stitch h24 hw25
  have h26 := walk_stitch h25 hw26
  have h27 := walk_stitch h26 hw27
  have h28 := walk_stitch h27 hw28
  have h29 := walk_stitch h28 hw29
  have h30 := walk_stitch h29 hw30
  have h31 := walk_stitch h30 hw31
  have h32 := walk_stitch h31 hw32
  have h33 := walk_stitch h32 hw33
  have h34 := walk_stitch h33 hw34
  have h35 := walk_stitch h34 hw35
  have h36 := walk_stitch h35 hw36
  have h37 := walk_stitch h36 hw37
  have h38 := walk_stitch h37 hw38
  have h39 := walk_stitch h38 hw39
  have h40 := walk_stitch h39 hw40
  have h41 := walk_stitch h40 hw41
  have h42 := walk_stitch h41 hw42
  have h43 := walk_stitch h42 hw43
  have h44 := walk_stitch h43 hw44
  have h45 := walk_stitch h44 hw45
  have h46 := walk_stitch h45 hw46
  have h47 := walk_stitch h46 hw47
  have h48 := walk_stitch h47 hw48
  have h49 := walk_stitch h48 hw49
  have h50 := walk_stitch h49 hw50
  have h51 := walk_stitch h50 hw51
  have h52 := walk_stitch h51 hw52
  have h53 := walk_stitch h52 hw53
  have h54 := walk_stitch h53 hw54
  have h55 := walk_stitch h54 hw55
  have h56 := walk_stitch h55 hw56
  have h57 := walk_stitch h56 hw57
  have h58 := walk_stitch h57 hw58
  have h59 := walk_stitch h58 hw59
  have h60 := walk_stitch h59 hw60
  have h61 := walk_stitch h60 hw61
  have h62 := walk_stitch h61 hw62
  have h63 := walk_stitch h62 hw63
  have h64 := walk_stitch h63 hw64
  have h65 := walk_stitch h64 hw65
  have h66 := walk_stitch h65 hw66
  have h67 := walk_stitch h66 hw67
  have h68 := walk_stitch h67 hw68
  have h69 := walk_stitch h68 hw69
  have h70 := walk_stitch h69 hw70
  have h71 := walk_stitch h70 hw71
  have h72 := walk_stitch h71 hw72
  have h73 := walk_stitch h72 hw73
  have h74 := walk_stitch h73 hw74
  have h75 := walk_stitch h74 hw75
  have h76 := walk_stitch h75 hw76
  have h77 := walk_stitch h76 hw77
  have h78 := walk_stitch h77 hw78
  have h79 := walk_stitch h78 hw79
  have h80 := walk_stitch h79 hw80
  have h81 := walk_stitch h80 hw81
  have h82 := walk_stitch h81 hw82
  have h83 := walk_stitch h82 hw83
  refine walk_of_full_range (k := 0) (by decide) ep_k0 ?_
  rw [show 0 + (Ap2PowScalarChain.NGrid 0 - 1) = 679936 + 4279 by decide]
  exact h83

end Ap2PowK012Walk
end
