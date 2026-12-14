import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power42
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power430
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power431
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power440
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power441
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power4Small

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

namespace QuadAP.Power

private noncomputable def side0_4_0 : List (List (ℕ × ℕ)) :=
  [Block400.pairs0, Block410.pairs0, Block420.pairs0, Block430.pairs0, Block440.pairs0]

private noncomputable def side1_4_0 : List (List (ℕ × ℕ)) :=
  [Block401.pairs0, Block411.pairs0, Block421.pairs0, Block431.pairs0, Block441.pairs0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words4_0_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 0 4 side0_4_0 side1_4_0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words4_0 : List (ℕ × ℕ) := words4_0_raw.1

theorem spec4_0 : WordsOK 4 0 words4_0 := by
  have hp0 : ∀ t ≤ 4, PairSoundAt 0 4 0 t (side0_4_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Block400.sound0
    · exact Block410.sound0
    · exact Block420.sound0
    · exact Block430.sound0
    · exact Block440.sound0
  have hp1 : ∀ t ≤ 4, PairSoundAt 0 4 1 t (side1_4_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Block401.sound0
    · exact Block411.sound0
    · exact Block421.sound0
    · exact Block431.sound0
    · exact Block441.sound0
  intro u hu m hm
  unfold words4_0
  rw [words4_0_raw.2]
  exact reconstructFromPairs_lane_eq 0 (by decide) (Ap2PowBanksAll.atom_logBin_supp 4 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 4 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_0 : checkChunk 4 0 0 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_1 : checkChunk 4 0 4096 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_2 : checkChunk 4 0 8192 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_3 : checkChunk 4 0 12288 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_4 : checkChunk 4 0 16384 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_5 : checkChunk 4 0 20480 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_6 : checkChunk 4 0 24576 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_7 : checkChunk 4 0 28672 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_8 : checkChunk 4 0 32768 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_9 : checkChunk 4 0 36864 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_10 : checkChunk 4 0 40960 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_11 : checkChunk 4 0 45056 4096 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_12 : checkChunk 4 0 49152 2048 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_13 : checkChunk 4 0 51200 1024 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_14 : checkChunk 4 0 52224 256 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_15 : checkChunk 4 0 52480 128 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_16 : checkChunk 4 0 52608 64 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_17 : checkChunk 4 0 52672 32 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_18 : checkChunk 4 0 52704 16 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_19 : checkChunk 4 0 52720 4 128 words4_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_0_20 : checkChunk 4 0 52724 2 128 words4_0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span4_0 : WalkSpan 4 0 0 52726 :=
  (@QuadAP.Power.join 4 0 0 40960 52726
    (@QuadAP.Power.join 4 0 0 20480 40960
      (@QuadAP.Power.join 4 0 0 8192 20480
        (@QuadAP.Power.join 4 0 0 4096 8192
          (@QuadAP.Power.chunk_sound 4 0 0 4096 128 words4_0 spec4_0 c4_0_0)
          (@QuadAP.Power.chunk_sound 4 0 4096 4096 128 words4_0 spec4_0 c4_0_1))
        (@QuadAP.Power.join 4 0 8192 12288 20480
          (@QuadAP.Power.chunk_sound 4 0 8192 4096 128 words4_0 spec4_0 c4_0_2)
          (@QuadAP.Power.join 4 0 12288 16384 20480
            (@QuadAP.Power.chunk_sound 4 0 12288 4096 128 words4_0 spec4_0 c4_0_3)
            (@QuadAP.Power.chunk_sound 4 0 16384 4096 128 words4_0 spec4_0 c4_0_4))))
      (@QuadAP.Power.join 4 0 20480 28672 40960
        (@QuadAP.Power.join 4 0 20480 24576 28672
          (@QuadAP.Power.chunk_sound 4 0 20480 4096 128 words4_0 spec4_0 c4_0_5)
          (@QuadAP.Power.chunk_sound 4 0 24576 4096 128 words4_0 spec4_0 c4_0_6))
        (@QuadAP.Power.join 4 0 28672 32768 40960
          (@QuadAP.Power.chunk_sound 4 0 28672 4096 128 words4_0 spec4_0 c4_0_7)
          (@QuadAP.Power.join 4 0 32768 36864 40960
            (@QuadAP.Power.chunk_sound 4 0 32768 4096 128 words4_0 spec4_0 c4_0_8)
            (@QuadAP.Power.chunk_sound 4 0 36864 4096 128 words4_0 spec4_0 c4_0_9)))))
    (@QuadAP.Power.join 4 0 40960 52480 52726
      (@QuadAP.Power.join 4 0 40960 49152 52480
        (@QuadAP.Power.join 4 0 40960 45056 49152
          (@QuadAP.Power.chunk_sound 4 0 40960 4096 128 words4_0 spec4_0 c4_0_10)
          (@QuadAP.Power.chunk_sound 4 0 45056 4096 128 words4_0 spec4_0 c4_0_11))
        (@QuadAP.Power.join 4 0 49152 51200 52480
          (@QuadAP.Power.chunk_sound 4 0 49152 2048 128 words4_0 spec4_0 c4_0_12)
          (@QuadAP.Power.join 4 0 51200 52224 52480
            (@QuadAP.Power.chunk_sound 4 0 51200 1024 128 words4_0 spec4_0 c4_0_13)
            (@QuadAP.Power.chunk_sound 4 0 52224 256 128 words4_0 spec4_0 c4_0_14))))
      (@QuadAP.Power.join 4 0 52480 52704 52726
        (@QuadAP.Power.join 4 0 52480 52608 52704
          (@QuadAP.Power.chunk_sound 4 0 52480 128 128 words4_0 spec4_0 c4_0_15)
          (@QuadAP.Power.join 4 0 52608 52672 52704
            (@QuadAP.Power.chunk_sound 4 0 52608 64 128 words4_0 spec4_0 c4_0_16)
            (@QuadAP.Power.chunk_sound 4 0 52672 32 128 words4_0 spec4_0 c4_0_17)))
        (@QuadAP.Power.join 4 0 52704 52720 52726
          (@QuadAP.Power.chunk_sound 4 0 52704 16 128 words4_0 spec4_0 c4_0_18)
          (@QuadAP.Power.join 4 0 52720 52724 52726
            (@QuadAP.Power.chunk_sound 4 0 52720 4 128 words4_0 spec4_0 c4_0_19)
            (@QuadAP.Power.chunk_sound 4 0 52724 2 128 words4_0 spec4_0 c4_0_20))))))

end QuadAP.Power

namespace QuadAP.Power

private noncomputable def side0_4_1 : List (List (ℕ × ℕ)) :=
  [Block400.pairs1, Block410.pairs1, Block420.pairs1, Block430.pairs1, Block440.pairs1]

private noncomputable def side1_4_1 : List (List (ℕ × ℕ)) :=
  [Block401.pairs1, Block411.pairs1, Block421.pairs1, Block431.pairs1, Block441.pairs1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words4_1_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 1 4 side0_4_1 side1_4_1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words4_1 : List (ℕ × ℕ) := words4_1_raw.1

theorem spec4_1 : WordsOK 4 1 words4_1 := by
  have hp0 : ∀ t ≤ 4, PairSoundAt 1 4 0 t (side0_4_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Block400.sound1
    · exact Block410.sound1
    · exact Block420.sound1
    · exact Block430.sound1
    · exact Block440.sound1
  have hp1 : ∀ t ≤ 4, PairSoundAt 1 4 1 t (side1_4_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact Block401.sound1
    · exact Block411.sound1
    · exact Block421.sound1
    · exact Block431.sound1
    · exact Block441.sound1
  intro u hu m hm
  unfold words4_1
  rw [words4_1_raw.2]
  exact reconstructFromPairs_lane_eq 1 (by decide) (Ap2PowBanksAll.atom_logBin_supp 4 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 4 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_0 : checkChunk 4 1 0 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_1 : checkChunk 4 1 4096 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_2 : checkChunk 4 1 8192 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_3 : checkChunk 4 1 12288 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_4 : checkChunk 4 1 16384 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_5 : checkChunk 4 1 20480 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_6 : checkChunk 4 1 24576 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_7 : checkChunk 4 1 28672 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_8 : checkChunk 4 1 32768 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_9 : checkChunk 4 1 36864 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_10 : checkChunk 4 1 40960 4096 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_11 : checkChunk 4 1 45056 256 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_12 : checkChunk 4 1 45312 128 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_13 : checkChunk 4 1 45440 8 256 words4_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c4_1_14 : checkChunk 4 1 45448 4 256 words4_1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span4_1 : WalkSpan 4 1 0 45452 :=
  (@QuadAP.Power.join 4 1 0 28672 45452
    (@QuadAP.Power.join 4 1 0 12288 28672
      (@QuadAP.Power.join 4 1 0 4096 12288
        (@QuadAP.Power.chunk_sound 4 1 0 4096 256 words4_1 spec4_1 c4_1_0)
        (@QuadAP.Power.join 4 1 4096 8192 12288
          (@QuadAP.Power.chunk_sound 4 1 4096 4096 256 words4_1 spec4_1 c4_1_1)
          (@QuadAP.Power.chunk_sound 4 1 8192 4096 256 words4_1 spec4_1 c4_1_2)))
      (@QuadAP.Power.join 4 1 12288 20480 28672
        (@QuadAP.Power.join 4 1 12288 16384 20480
          (@QuadAP.Power.chunk_sound 4 1 12288 4096 256 words4_1 spec4_1 c4_1_3)
          (@QuadAP.Power.chunk_sound 4 1 16384 4096 256 words4_1 spec4_1 c4_1_4))
        (@QuadAP.Power.join 4 1 20480 24576 28672
          (@QuadAP.Power.chunk_sound 4 1 20480 4096 256 words4_1 spec4_1 c4_1_5)
          (@QuadAP.Power.chunk_sound 4 1 24576 4096 256 words4_1 spec4_1 c4_1_6))))
    (@QuadAP.Power.join 4 1 28672 45056 45452
      (@QuadAP.Power.join 4 1 28672 36864 45056
        (@QuadAP.Power.join 4 1 28672 32768 36864
          (@QuadAP.Power.chunk_sound 4 1 28672 4096 256 words4_1 spec4_1 c4_1_7)
          (@QuadAP.Power.chunk_sound 4 1 32768 4096 256 words4_1 spec4_1 c4_1_8))
        (@QuadAP.Power.join 4 1 36864 40960 45056
          (@QuadAP.Power.chunk_sound 4 1 36864 4096 256 words4_1 spec4_1 c4_1_9)
          (@QuadAP.Power.chunk_sound 4 1 40960 4096 256 words4_1 spec4_1 c4_1_10)))
      (@QuadAP.Power.join 4 1 45056 45440 45452
        (@QuadAP.Power.join 4 1 45056 45312 45440
          (@QuadAP.Power.chunk_sound 4 1 45056 256 256 words4_1 spec4_1 c4_1_11)
          (@QuadAP.Power.chunk_sound 4 1 45312 128 256 words4_1 spec4_1 c4_1_12))
        (@QuadAP.Power.join 4 1 45440 45448 45452
          (@QuadAP.Power.chunk_sound 4 1 45440 8 256 words4_1 spec4_1 c4_1_13)
          (@QuadAP.Power.chunk_sound 4 1 45448 4 256 words4_1 spec4_1 c4_1_14)))))

end QuadAP.Power

namespace QuadAP.Power

theorem result4 : PowResult 64 :=
  full (k := 4) (by decide) span4_0 span4_1

end QuadAP.Power
