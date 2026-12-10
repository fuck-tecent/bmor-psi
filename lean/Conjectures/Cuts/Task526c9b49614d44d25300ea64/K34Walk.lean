import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Scalar4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T01
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T2
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T3End
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4Ends0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K4T4Ends1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T1
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T2End
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3Ends0
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K3T3Ends1

noncomputable section
namespace Ap2PowK34Walk
open Finset Ap2PowWords Ap2PowMomentEngine Ap2PowBanksAll Ap2PowScalar4 Ap2PowWalk

private theorem isEmpty_false_of_len_pos {α : Type*} {xs : List α} (h : 0 < xs.length) :
    xs.isEmpty = false := by
  cases xs with
  | nil => simp at h
  | cons _ _ => rfl

private theorem cond_false_eq {α : Type*} (a b : α) : cond false a b = b := rfl

private noncomputable def p0_4 : List (List (ℕ × ℕ)) :=
  [Ap2PowK4T01.p00_val, Ap2PowK4T01.p01_val, Ap2PowK4T2.p02_val, Ap2PowK4T3End.p03_val, Ap2PowK4T4Ends0.p04_val]

private noncomputable def p1_4 : List (List (ℕ × ℕ)) :=
  [Ap2PowK4T01.p10_val, Ap2PowK4T01.p11_val, Ap2PowK4T2.p12_val, Ap2PowK4T3End.p13_val, Ap2PowK4T4Ends1.p14_val]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def words4_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 4 p0_4 p1_4 s8_0_4} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def words4 : List (ℕ × ℕ) := words4_raw.1

private theorem words4_eq : words4 = reconstructFromPairs 4 p0_4 p1_4 s8_0_4 := words4_raw.2

private theorem words4_emp : words4.isEmpty = false := by
  have hp0 : ∀ t ≤ 4, PairSoundAt 4 0 t (p0_4.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Ap2PowK4T01.p00_sound
    · exact Ap2PowK4T01.p01_sound
    · exact Ap2PowK4T2.p02_sound
    · exact Ap2PowK4T3End.p03_sound
    · exact Ap2PowK4T4Ends0.p04_sound
  have hp1 : ∀ t ≤ 4, PairSoundAt 4 1 t (p1_4.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Ap2PowK4T01.p10_sound
    · exact Ap2PowK4T01.p11_sound
    · exact Ap2PowK4T2.p12_sound
    · exact Ap2PowK4T3End.p13_sound
    · exact Ap2PowK4T4Ends1.p14_sound
  have hr := (reconstructFromPairs_eq (by decide) (atom_logBin_supp 4 (by decide)) (scalar_bounds_all 4 (by decide))
    s8_0_4_eq hp0 hp1).1
  refine isEmpty_false_of_len_pos ?_
  rw [words4_eq, hr]; decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ep_k4 : checkEndpointsFast 4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_0 : checkChunkWide 4 0 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_1 : checkChunkWide 4 4096 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_2 : checkChunkWide 4 8192 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_3 : checkChunkWide 4 12288 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_4 : checkChunkWide 4 16384 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_5 : checkChunkWide 4 20480 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_6 : checkChunkWide 4 24576 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_7 : checkChunkWide 4 28672 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_8 : checkChunkWide 4 32768 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_9 : checkChunkWide 4 36864 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_10 : checkChunkWide 4 40960 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_11 : checkChunkWide 4 45056 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_12 : checkChunkWide 4 49152 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_13 : checkChunkWide 4 53248 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_14 : checkChunkWide 4 57344 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_15 : checkChunkWide 4 61440 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_16 : checkChunkWide 4 65536 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_17 : checkChunkWide 4 69632 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_18 : checkChunkWide 4 73728 4096 wm128.1 words4 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk4_19 : checkChunkWide 4 77824 3328 wm128.1 words4 = true := by decide +kernel

theorem psi_bound_k4 :
    ∀ a n : ℕ, a < 64 → a.Coprime 64 → 1000000000000 ≤ n → n < xCutK 4 →
      |∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 64 = a % 64),
          ArithmeticFunction.vonMangoldt m - (n : ℝ) / ((64 : ℕ).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hp0 : ∀ t ≤ 4, PairSoundAt 4 0 t (p0_4.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Ap2PowK4T01.p00_sound
    · exact Ap2PowK4T01.p01_sound
    · exact Ap2PowK4T2.p02_sound
    · exact Ap2PowK4T3End.p03_sound
    · exact Ap2PowK4T4Ends0.p04_sound
  have hp1 : ∀ t ≤ 4, PairSoundAt 4 1 t (p1_4.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Ap2PowK4T01.p10_sound
    · exact Ap2PowK4T01.p11_sound
    · exact Ap2PowK4T2.p12_sound
    · exact Ap2PowK4T3End.p13_sound
    · exact Ap2PowK4T4Ends1.p14_sound
  have hsupp := atom_logBin_supp 4 (by decide)
  have hb := scalar_bounds_all 4 (by decide)
  have hw0 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 0) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_0)
  have hw1 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 4096) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_1)
  have hw2 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 8192) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_2)
  have hw3 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 12288) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_3)
  have hw4 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 16384) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_4)
  have hw5 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 20480) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_5)
  have hw6 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 24576) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_6)
  have hw7 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 28672) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_7)
  have hw8 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 32768) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_8)
  have hw9 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 36864) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_9)
  have hw10 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 40960) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_10)
  have hw11 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 45056) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_11)
  have hw12 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 49152) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_12)
  have hw13 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 53248) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_13)
  have hw14 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 57344) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_14)
  have hw15 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 61440) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_15)
  have hw16 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 65536) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_16)
  have hw17 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 69632) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_17)
  have hw18 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 73728) (len := 4096) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_18)
  have hw19 := walk_chunk_sound_wide 128 (by decide) (by decide) wm128.2 (k := 4) (i0 := 77824) (len := 3328) (by decide) hsupp hb s8_0_4_eq hp0 hp1 (by rw [← words4_eq]; exact chk4_19)
  have h01 := walk_stitch hw0 hw1
  have h02 := walk_stitch h01 hw2
  have h03 := walk_stitch h02 hw3
  have h04 := walk_stitch h03 hw4
  have h05 := walk_stitch h04 hw5
  have h06 := walk_stitch h05 hw6
  have h07 := walk_stitch h06 hw7
  have h08 := walk_stitch h07 hw8
  have h09 := walk_stitch h08 hw9
  have h10 := walk_stitch h09 hw10
  have h11 := walk_stitch h10 hw11
  have h12 := walk_stitch h11 hw12
  have h13 := walk_stitch h12 hw13
  have h14 := walk_stitch h13 hw14
  have h15 := walk_stitch h14 hw15
  have h16 := walk_stitch h15 hw16
  have h17 := walk_stitch h16 hw17
  have h18 := walk_stitch h17 hw18
  have h19 := walk_stitch h18 hw19
  refine walk_of_full_range (k := 4) (by decide) ep_k4 ?_
  rw [show 0 + (Ap2PowScalarChain.NGrid 4 - 1) = 77824 + 3328 by decide]
  exact h19

private noncomputable def p0_3 : List (List (ℕ × ℕ)) :=
  [Ap2PowK3T0.p00_val, Ap2PowK3T1.p01_val, Ap2PowK3T2End.p02_val, Ap2PowK3T3Ends0.p03_val]

private noncomputable def p1_3 : List (List (ℕ × ℕ)) :=
  [Ap2PowK3T0.p10_val, Ap2PowK3T1.p11_val, Ap2PowK3T2End.p12_val, Ap2PowK3T3Ends1.p13_val]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def words3_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 3 p0_3 p1_3 Ap2PowK3T0.s8_0_3} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private noncomputable def words3 : List (ℕ × ℕ) := words3_raw.1

private theorem words3_eq : words3 = reconstructFromPairs 3 p0_3 p1_3 Ap2PowK3T0.s8_0_3 := words3_raw.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem ep_k3 : checkEndpointsFast 3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_0 : checkChunkWide 3 0 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_1 : checkChunkWide 3 8192 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_2 : checkChunkWide 3 16384 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_3 : checkChunkWide 3 24576 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_4 : checkChunkWide 3 32768 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_5 : checkChunkWide 3 40960 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_6 : checkChunkWide 3 49152 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_7 : checkChunkWide 3 57344 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_8 : checkChunkWide 3 65536 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_9 : checkChunkWide 3 73728 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_10 : checkChunkWide 3 81920 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_11 : checkChunkWide 3 90112 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_12 : checkChunkWide 3 98304 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_13 : checkChunkWide 3 106496 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_14 : checkChunkWide 3 114688 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_15 : checkChunkWide 3 122880 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_16 : checkChunkWide 3 131072 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_17 : checkChunkWide 3 139264 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_18 : checkChunkWide 3 147456 8192 wm256.1 words3 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk3_19 : checkChunkWide 3 155648 7748 wm256.1 words3 = true := by decide +kernel

theorem psi_bound_k3 :
    ∀ a n : ℕ, a < 32 → a.Coprime 32 → 1000000000000 ≤ n → n < xCutK 3 →
      |∑ m ∈ (Finset.range (n + 1)).filter (fun m => m % 32 = a % 32),
          ArithmeticFunction.vonMangoldt m - (n : ℝ) / ((32 : ℕ).totient : ℝ)| ≤
        (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
          ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
           1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
           1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
           2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
           2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hp0 : ∀ t ≤ 3, PairSoundAt 3 0 t (p0_3.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Ap2PowK3T0.p00_sound
    · exact Ap2PowK3T1.p01_sound
    · exact Ap2PowK3T2End.p02_sound
    · exact Ap2PowK3T3Ends0.p03_sound
  have hp1 : ∀ t ≤ 3, PairSoundAt 3 1 t (p1_3.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Ap2PowK3T0.p10_sound
    · exact Ap2PowK3T1.p11_sound
    · exact Ap2PowK3T2End.p12_sound
    · exact Ap2PowK3T3Ends1.p13_sound
  have hsupp := atom_logBin_supp 3 (by decide)
  have hb := scalar_bounds_all 3 (by decide)
  have hw0 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 0) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_0)
  have hw1 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 8192) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_1)
  have hw2 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 16384) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_2)
  have hw3 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 24576) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_3)
  have hw4 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 32768) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_4)
  have hw5 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 40960) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_5)
  have hw6 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 49152) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_6)
  have hw7 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 57344) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_7)
  have hw8 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 65536) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_8)
  have hw9 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 73728) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_9)
  have hw10 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 81920) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_10)
  have hw11 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 90112) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_11)
  have hw12 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 98304) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_12)
  have hw13 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 106496) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_13)
  have hw14 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 114688) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_14)
  have hw15 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 122880) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_15)
  have hw16 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 131072) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_16)
  have hw17 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 139264) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_17)
  have hw18 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 147456) (len := 8192) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_18)
  have hw19 := walk_chunk_sound_wide 256 (by decide) (by decide) wm256.2 (k := 3) (i0 := 155648) (len := 7748) (by decide) hsupp hb Ap2PowK3T0.s8_0_3_eq hp0 hp1 (by rw [← words3_eq]; exact chk3_19)
  have h01 := walk_stitch hw0 hw1
  have h02 := walk_stitch h01 hw2
  have h03 := walk_stitch h02 hw3
  have h04 := walk_stitch h03 hw4
  have h05 := walk_stitch h04 hw5
  have h06 := walk_stitch h05 hw6
  have h07 := walk_stitch h06 hw7
  have h08 := walk_stitch h07 hw8
  have h09 := walk_stitch h08 hw9
  have h10 := walk_stitch h09 hw10
  have h11 := walk_stitch h10 hw11
  have h12 := walk_stitch h11 hw12
  have h13 := walk_stitch h12 hw13
  have h14 := walk_stitch h13 hw14
  have h15 := walk_stitch h14 hw15
  have h16 := walk_stitch h15 hw16
  have h17 := walk_stitch h16 hw17
  have h18 := walk_stitch h17 hw18
  have h19 := walk_stitch h18 hw19
  refine walk_of_full_range (k := 3) (by decide) ep_k3 ?_
  rw [show 0 + (Ap2PowScalarChain.NGrid 3 - 1) = 155648 + 7748 by decide]
  exact h19

end Ap2PowK34Walk
end
