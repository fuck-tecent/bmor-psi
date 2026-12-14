import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power30
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power31
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power320
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power321
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power330
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power331

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

namespace QuadAP.Power

private noncomputable def side0_3_0 : List (List (ℕ × ℕ)) :=
  [Block300.pairs0, Block310.pairs0, Block320.pairs0, Block330.pairs0]

private noncomputable def side1_3_0 : List (List (ℕ × ℕ)) :=
  [Block301.pairs0, Block311.pairs0, Block321.pairs0, Block331.pairs0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words3_0_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 0 3 side0_3_0 side1_3_0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words3_0 : List (ℕ × ℕ) := words3_0_raw.1

theorem spec3_0 : WordsOK 3 0 words3_0 := by
  have hp0 : ∀ t ≤ 3, PairSoundAt 0 3 0 t (side0_3_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Block300.sound0
    · exact Block310.sound0
    · exact Block320.sound0
    · exact Block330.sound0
  have hp1 : ∀ t ≤ 3, PairSoundAt 0 3 1 t (side1_3_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Block301.sound0
    · exact Block311.sound0
    · exact Block321.sound0
    · exact Block331.sound0
  intro u hu m hm
  unfold words3_0
  rw [words3_0_raw.2]
  exact reconstructFromPairs_lane_eq 0 (by decide) (Ap2PowBanksAll.atom_logBin_supp 3 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 3 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_0 : checkChunk 3 0 0 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_1 : checkChunk 3 0 8192 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_2 : checkChunk 3 0 16384 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_3 : checkChunk 3 0 24576 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_4 : checkChunk 3 0 32768 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_5 : checkChunk 3 0 40960 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_6 : checkChunk 3 0 49152 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_7 : checkChunk 3 0 57344 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_8 : checkChunk 3 0 65536 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_9 : checkChunk 3 0 73728 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_10 : checkChunk 3 0 81920 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_11 : checkChunk 3 0 90112 8192 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_12 : checkChunk 3 0 98304 4096 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_13 : checkChunk 3 0 102400 2048 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_14 : checkChunk 3 0 104448 512 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_15 : checkChunk 3 0 104960 256 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_16 : checkChunk 3 0 105216 128 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_17 : checkChunk 3 0 105344 64 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_18 : checkChunk 3 0 105408 32 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_19 : checkChunk 3 0 105440 8 256 words3_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_0_20 : checkChunk 3 0 105448 4 256 words3_0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span3_0 : WalkSpan 3 0 0 105452 :=
  (@QuadAP.Power.join 3 0 0 81920 105452
    (@QuadAP.Power.join 3 0 0 40960 81920
      (@QuadAP.Power.join 3 0 0 16384 40960
        (@QuadAP.Power.join 3 0 0 8192 16384
          (@QuadAP.Power.chunk_sound 3 0 0 8192 256 words3_0 spec3_0 c3_0_0)
          (@QuadAP.Power.chunk_sound 3 0 8192 8192 256 words3_0 spec3_0 c3_0_1))
        (@QuadAP.Power.join 3 0 16384 24576 40960
          (@QuadAP.Power.chunk_sound 3 0 16384 8192 256 words3_0 spec3_0 c3_0_2)
          (@QuadAP.Power.join 3 0 24576 32768 40960
            (@QuadAP.Power.chunk_sound 3 0 24576 8192 256 words3_0 spec3_0 c3_0_3)
            (@QuadAP.Power.chunk_sound 3 0 32768 8192 256 words3_0 spec3_0 c3_0_4))))
      (@QuadAP.Power.join 3 0 40960 57344 81920
        (@QuadAP.Power.join 3 0 40960 49152 57344
          (@QuadAP.Power.chunk_sound 3 0 40960 8192 256 words3_0 spec3_0 c3_0_5)
          (@QuadAP.Power.chunk_sound 3 0 49152 8192 256 words3_0 spec3_0 c3_0_6))
        (@QuadAP.Power.join 3 0 57344 65536 81920
          (@QuadAP.Power.chunk_sound 3 0 57344 8192 256 words3_0 spec3_0 c3_0_7)
          (@QuadAP.Power.join 3 0 65536 73728 81920
            (@QuadAP.Power.chunk_sound 3 0 65536 8192 256 words3_0 spec3_0 c3_0_8)
            (@QuadAP.Power.chunk_sound 3 0 73728 8192 256 words3_0 spec3_0 c3_0_9)))))
    (@QuadAP.Power.join 3 0 81920 104960 105452
      (@QuadAP.Power.join 3 0 81920 98304 104960
        (@QuadAP.Power.join 3 0 81920 90112 98304
          (@QuadAP.Power.chunk_sound 3 0 81920 8192 256 words3_0 spec3_0 c3_0_10)
          (@QuadAP.Power.chunk_sound 3 0 90112 8192 256 words3_0 spec3_0 c3_0_11))
        (@QuadAP.Power.join 3 0 98304 102400 104960
          (@QuadAP.Power.chunk_sound 3 0 98304 4096 256 words3_0 spec3_0 c3_0_12)
          (@QuadAP.Power.join 3 0 102400 104448 104960
            (@QuadAP.Power.chunk_sound 3 0 102400 2048 256 words3_0 spec3_0 c3_0_13)
            (@QuadAP.Power.chunk_sound 3 0 104448 512 256 words3_0 spec3_0 c3_0_14))))
      (@QuadAP.Power.join 3 0 104960 105408 105452
        (@QuadAP.Power.join 3 0 104960 105216 105408
          (@QuadAP.Power.chunk_sound 3 0 104960 256 256 words3_0 spec3_0 c3_0_15)
          (@QuadAP.Power.join 3 0 105216 105344 105408
            (@QuadAP.Power.chunk_sound 3 0 105216 128 256 words3_0 spec3_0 c3_0_16)
            (@QuadAP.Power.chunk_sound 3 0 105344 64 256 words3_0 spec3_0 c3_0_17)))
        (@QuadAP.Power.join 3 0 105408 105440 105452
          (@QuadAP.Power.chunk_sound 3 0 105408 32 256 words3_0 spec3_0 c3_0_18)
          (@QuadAP.Power.join 3 0 105440 105448 105452
            (@QuadAP.Power.chunk_sound 3 0 105440 8 256 words3_0 spec3_0 c3_0_19)
            (@QuadAP.Power.chunk_sound 3 0 105448 4 256 words3_0 spec3_0 c3_0_20))))))

end QuadAP.Power

namespace QuadAP.Power

private noncomputable def side0_3_1 : List (List (ℕ × ℕ)) :=
  [Block300.pairs1, Block310.pairs1, Block320.pairs1, Block330.pairs1]

private noncomputable def side1_3_1 : List (List (ℕ × ℕ)) :=
  [Block301.pairs1, Block311.pairs1, Block321.pairs1, Block331.pairs1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words3_1_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 1 3 side0_3_1 side1_3_1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words3_1 : List (ℕ × ℕ) := words3_1_raw.1

theorem spec3_1 : WordsOK 3 1 words3_1 := by
  have hp0 : ∀ t ≤ 3, PairSoundAt 1 3 0 t (side0_3_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Block300.sound1
    · exact Block310.sound1
    · exact Block320.sound1
    · exact Block330.sound1
  have hp1 : ∀ t ≤ 3, PairSoundAt 1 3 1 t (side1_3_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Block301.sound1
    · exact Block311.sound1
    · exact Block321.sound1
    · exact Block331.sound1
  intro u hu m hm
  unfold words3_1
  rw [words3_1_raw.2]
  exact reconstructFromPairs_lane_eq 1 (by decide) (Ap2PowBanksAll.atom_logBin_supp 3 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 3 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_0 : checkChunk 3 1 0 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_1 : checkChunk 3 1 8192 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_2 : checkChunk 3 1 16384 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_3 : checkChunk 3 1 24576 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_4 : checkChunk 3 1 32768 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_5 : checkChunk 3 1 40960 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_6 : checkChunk 3 1 49152 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_7 : checkChunk 3 1 57344 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_8 : checkChunk 3 1 65536 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_9 : checkChunk 3 1 73728 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_10 : checkChunk 3 1 81920 8192 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_11 : checkChunk 3 1 90112 512 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_12 : checkChunk 3 1 90624 256 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_13 : checkChunk 3 1 90880 16 512 words3_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c3_1_14 : checkChunk 3 1 90896 8 512 words3_1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span3_1 : WalkSpan 3 1 0 90904 :=
  (@QuadAP.Power.join 3 1 0 57344 90904
    (@QuadAP.Power.join 3 1 0 24576 57344
      (@QuadAP.Power.join 3 1 0 8192 24576
        (@QuadAP.Power.chunk_sound 3 1 0 8192 512 words3_1 spec3_1 c3_1_0)
        (@QuadAP.Power.join 3 1 8192 16384 24576
          (@QuadAP.Power.chunk_sound 3 1 8192 8192 512 words3_1 spec3_1 c3_1_1)
          (@QuadAP.Power.chunk_sound 3 1 16384 8192 512 words3_1 spec3_1 c3_1_2)))
      (@QuadAP.Power.join 3 1 24576 40960 57344
        (@QuadAP.Power.join 3 1 24576 32768 40960
          (@QuadAP.Power.chunk_sound 3 1 24576 8192 512 words3_1 spec3_1 c3_1_3)
          (@QuadAP.Power.chunk_sound 3 1 32768 8192 512 words3_1 spec3_1 c3_1_4))
        (@QuadAP.Power.join 3 1 40960 49152 57344
          (@QuadAP.Power.chunk_sound 3 1 40960 8192 512 words3_1 spec3_1 c3_1_5)
          (@QuadAP.Power.chunk_sound 3 1 49152 8192 512 words3_1 spec3_1 c3_1_6))))
    (@QuadAP.Power.join 3 1 57344 90112 90904
      (@QuadAP.Power.join 3 1 57344 73728 90112
        (@QuadAP.Power.join 3 1 57344 65536 73728
          (@QuadAP.Power.chunk_sound 3 1 57344 8192 512 words3_1 spec3_1 c3_1_7)
          (@QuadAP.Power.chunk_sound 3 1 65536 8192 512 words3_1 spec3_1 c3_1_8))
        (@QuadAP.Power.join 3 1 73728 81920 90112
          (@QuadAP.Power.chunk_sound 3 1 73728 8192 512 words3_1 spec3_1 c3_1_9)
          (@QuadAP.Power.chunk_sound 3 1 81920 8192 512 words3_1 spec3_1 c3_1_10)))
      (@QuadAP.Power.join 3 1 90112 90880 90904
        (@QuadAP.Power.join 3 1 90112 90624 90880
          (@QuadAP.Power.chunk_sound 3 1 90112 512 512 words3_1 spec3_1 c3_1_11)
          (@QuadAP.Power.chunk_sound 3 1 90624 256 512 words3_1 spec3_1 c3_1_12))
        (@QuadAP.Power.join 3 1 90880 90896 90904
          (@QuadAP.Power.chunk_sound 3 1 90880 16 512 words3_1 spec3_1 c3_1_13)
          (@QuadAP.Power.chunk_sound 3 1 90896 8 512 words3_1 spec3_1 c3_1_14)))))

end QuadAP.Power

namespace QuadAP.Power

theorem result3 : PowResult 32 :=
  full (k := 3) (by decide) span3_0 span3_1

end QuadAP.Power
