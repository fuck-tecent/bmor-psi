import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power200
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power201
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power210
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power211
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power220
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power221

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

namespace QuadAP.Power

private noncomputable def side0_2_0 : List (List (ℕ × ℕ)) :=
  [Block200.pairs0, Block210.pairs0, Block220.pairs0]

private noncomputable def side1_2_0 : List (List (ℕ × ℕ)) :=
  [Block201.pairs0, Block211.pairs0, Block221.pairs0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words2_0_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 0 2 side0_2_0 side1_2_0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words2_0 : List (ℕ × ℕ) := words2_0_raw.1

theorem spec2_0 : WordsOK 2 0 words2_0 := by
  have hp0 : ∀ t ≤ 2, PairSoundAt 0 2 0 t (side0_2_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Block200.sound0
    · exact Block210.sound0
    · exact Block220.sound0
  have hp1 : ∀ t ≤ 2, PairSoundAt 0 2 1 t (side1_2_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Block201.sound0
    · exact Block211.sound0
    · exact Block221.sound0
  intro u hu m hm
  unfold words2_0
  rw [words2_0_raw.2]
  exact reconstructFromPairs_lane_eq 0 (by decide) (Ap2PowBanksAll.atom_logBin_supp 2 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 2 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_0 : checkChunk 2 0 0 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_1 : checkChunk 2 0 8192 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_2 : checkChunk 2 0 16384 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_3 : checkChunk 2 0 24576 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_4 : checkChunk 2 0 32768 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_5 : checkChunk 2 0 40960 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_6 : checkChunk 2 0 49152 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_7 : checkChunk 2 0 57344 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_8 : checkChunk 2 0 65536 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_9 : checkChunk 2 0 73728 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_10 : checkChunk 2 0 81920 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_11 : checkChunk 2 0 90112 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_12 : checkChunk 2 0 98304 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_13 : checkChunk 2 0 106496 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_14 : checkChunk 2 0 114688 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_15 : checkChunk 2 0 122880 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_16 : checkChunk 2 0 131072 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_17 : checkChunk 2 0 139264 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_18 : checkChunk 2 0 147456 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_19 : checkChunk 2 0 155648 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_20 : checkChunk 2 0 163840 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_21 : checkChunk 2 0 172032 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_22 : checkChunk 2 0 180224 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_23 : checkChunk 2 0 188416 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_24 : checkChunk 2 0 196608 8192 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_25 : checkChunk 2 0 204800 4096 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_26 : checkChunk 2 0 208896 1024 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_27 : checkChunk 2 0 209920 512 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_28 : checkChunk 2 0 210432 256 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_29 : checkChunk 2 0 210688 128 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_30 : checkChunk 2 0 210816 64 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_31 : checkChunk 2 0 210880 16 512 words2_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_0_32 : checkChunk 2 0 210896 8 512 words2_0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span2_0 : WalkSpan 2 0 0 210904 :=
  (@QuadAP.Power.join 2 0 0 131072 210904
    (@QuadAP.Power.join 2 0 0 65536 131072
      (@QuadAP.Power.join 2 0 0 32768 65536
        (@QuadAP.Power.join 2 0 0 16384 32768
          (@QuadAP.Power.join 2 0 0 8192 16384
            (@QuadAP.Power.chunk_sound 2 0 0 8192 512 words2_0 spec2_0 c2_0_0)
            (@QuadAP.Power.chunk_sound 2 0 8192 8192 512 words2_0 spec2_0 c2_0_1))
          (@QuadAP.Power.join 2 0 16384 24576 32768
            (@QuadAP.Power.chunk_sound 2 0 16384 8192 512 words2_0 spec2_0 c2_0_2)
            (@QuadAP.Power.chunk_sound 2 0 24576 8192 512 words2_0 spec2_0 c2_0_3)))
        (@QuadAP.Power.join 2 0 32768 49152 65536
          (@QuadAP.Power.join 2 0 32768 40960 49152
            (@QuadAP.Power.chunk_sound 2 0 32768 8192 512 words2_0 spec2_0 c2_0_4)
            (@QuadAP.Power.chunk_sound 2 0 40960 8192 512 words2_0 spec2_0 c2_0_5))
          (@QuadAP.Power.join 2 0 49152 57344 65536
            (@QuadAP.Power.chunk_sound 2 0 49152 8192 512 words2_0 spec2_0 c2_0_6)
            (@QuadAP.Power.chunk_sound 2 0 57344 8192 512 words2_0 spec2_0 c2_0_7))))
      (@QuadAP.Power.join 2 0 65536 98304 131072
        (@QuadAP.Power.join 2 0 65536 81920 98304
          (@QuadAP.Power.join 2 0 65536 73728 81920
            (@QuadAP.Power.chunk_sound 2 0 65536 8192 512 words2_0 spec2_0 c2_0_8)
            (@QuadAP.Power.chunk_sound 2 0 73728 8192 512 words2_0 spec2_0 c2_0_9))
          (@QuadAP.Power.join 2 0 81920 90112 98304
            (@QuadAP.Power.chunk_sound 2 0 81920 8192 512 words2_0 spec2_0 c2_0_10)
            (@QuadAP.Power.chunk_sound 2 0 90112 8192 512 words2_0 spec2_0 c2_0_11)))
        (@QuadAP.Power.join 2 0 98304 114688 131072
          (@QuadAP.Power.join 2 0 98304 106496 114688
            (@QuadAP.Power.chunk_sound 2 0 98304 8192 512 words2_0 spec2_0 c2_0_12)
            (@QuadAP.Power.chunk_sound 2 0 106496 8192 512 words2_0 spec2_0 c2_0_13))
          (@QuadAP.Power.join 2 0 114688 122880 131072
            (@QuadAP.Power.chunk_sound 2 0 114688 8192 512 words2_0 spec2_0 c2_0_14)
            (@QuadAP.Power.chunk_sound 2 0 122880 8192 512 words2_0 spec2_0 c2_0_15)))))
    (@QuadAP.Power.join 2 0 131072 196608 210904
      (@QuadAP.Power.join 2 0 131072 163840 196608
        (@QuadAP.Power.join 2 0 131072 147456 163840
          (@QuadAP.Power.join 2 0 131072 139264 147456
            (@QuadAP.Power.chunk_sound 2 0 131072 8192 512 words2_0 spec2_0 c2_0_16)
            (@QuadAP.Power.chunk_sound 2 0 139264 8192 512 words2_0 spec2_0 c2_0_17))
          (@QuadAP.Power.join 2 0 147456 155648 163840
            (@QuadAP.Power.chunk_sound 2 0 147456 8192 512 words2_0 spec2_0 c2_0_18)
            (@QuadAP.Power.chunk_sound 2 0 155648 8192 512 words2_0 spec2_0 c2_0_19)))
        (@QuadAP.Power.join 2 0 163840 180224 196608
          (@QuadAP.Power.join 2 0 163840 172032 180224
            (@QuadAP.Power.chunk_sound 2 0 163840 8192 512 words2_0 spec2_0 c2_0_20)
            (@QuadAP.Power.chunk_sound 2 0 172032 8192 512 words2_0 spec2_0 c2_0_21))
          (@QuadAP.Power.join 2 0 180224 188416 196608
            (@QuadAP.Power.chunk_sound 2 0 180224 8192 512 words2_0 spec2_0 c2_0_22)
            (@QuadAP.Power.chunk_sound 2 0 188416 8192 512 words2_0 spec2_0 c2_0_23))))
      (@QuadAP.Power.join 2 0 196608 210432 210904
        (@QuadAP.Power.join 2 0 196608 208896 210432
          (@QuadAP.Power.join 2 0 196608 204800 208896
            (@QuadAP.Power.chunk_sound 2 0 196608 8192 512 words2_0 spec2_0 c2_0_24)
            (@QuadAP.Power.chunk_sound 2 0 204800 4096 512 words2_0 spec2_0 c2_0_25))
          (@QuadAP.Power.join 2 0 208896 209920 210432
            (@QuadAP.Power.chunk_sound 2 0 208896 1024 512 words2_0 spec2_0 c2_0_26)
            (@QuadAP.Power.chunk_sound 2 0 209920 512 512 words2_0 spec2_0 c2_0_27)))
        (@QuadAP.Power.join 2 0 210432 210816 210904
          (@QuadAP.Power.join 2 0 210432 210688 210816
            (@QuadAP.Power.chunk_sound 2 0 210432 256 512 words2_0 spec2_0 c2_0_28)
            (@QuadAP.Power.chunk_sound 2 0 210688 128 512 words2_0 spec2_0 c2_0_29))
          (@QuadAP.Power.join 2 0 210816 210880 210904
            (@QuadAP.Power.chunk_sound 2 0 210816 64 512 words2_0 spec2_0 c2_0_30)
            (@QuadAP.Power.join 2 0 210880 210896 210904
              (@QuadAP.Power.chunk_sound 2 0 210880 16 512 words2_0 spec2_0 c2_0_31)
              (@QuadAP.Power.chunk_sound 2 0 210896 8 512 words2_0 spec2_0 c2_0_32)))))))

end QuadAP.Power

namespace QuadAP.Power

private noncomputable def side0_2_1 : List (List (ℕ × ℕ)) :=
  [Block200.pairs1, Block210.pairs1, Block220.pairs1]

private noncomputable def side1_2_1 : List (List (ℕ × ℕ)) :=
  [Block201.pairs1, Block211.pairs1, Block221.pairs1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words2_1_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 1 2 side0_2_1 side1_2_1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words2_1 : List (ℕ × ℕ) := words2_1_raw.1

theorem spec2_1 : WordsOK 2 1 words2_1 := by
  have hp0 : ∀ t ≤ 2, PairSoundAt 1 2 0 t (side0_2_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Block200.sound1
    · exact Block210.sound1
    · exact Block220.sound1
  have hp1 : ∀ t ≤ 2, PairSoundAt 1 2 1 t (side1_2_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · exact Block201.sound1
    · exact Block211.sound1
    · exact Block221.sound1
  intro u hu m hm
  unfold words2_1
  rw [words2_1_raw.2]
  exact reconstructFromPairs_lane_eq 1 (by decide) (Ap2PowBanksAll.atom_logBin_supp 2 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 2 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_0 : checkChunk 2 1 0 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_1 : checkChunk 2 1 8192 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_2 : checkChunk 2 1 16384 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_3 : checkChunk 2 1 24576 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_4 : checkChunk 2 1 32768 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_5 : checkChunk 2 1 40960 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_6 : checkChunk 2 1 49152 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_7 : checkChunk 2 1 57344 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_8 : checkChunk 2 1 65536 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_9 : checkChunk 2 1 73728 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_10 : checkChunk 2 1 81920 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_11 : checkChunk 2 1 90112 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_12 : checkChunk 2 1 98304 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_13 : checkChunk 2 1 106496 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_14 : checkChunk 2 1 114688 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_15 : checkChunk 2 1 122880 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_16 : checkChunk 2 1 131072 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_17 : checkChunk 2 1 139264 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_18 : checkChunk 2 1 147456 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_19 : checkChunk 2 1 155648 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_20 : checkChunk 2 1 163840 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_21 : checkChunk 2 1 172032 8192 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_22 : checkChunk 2 1 180224 1024 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_23 : checkChunk 2 1 181248 512 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_24 : checkChunk 2 1 181760 32 512 words2_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c2_1_25 : checkChunk 2 1 181792 16 512 words2_1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span2_1 : WalkSpan 2 1 0 181808 :=
  (@QuadAP.Power.join 2 1 0 106496 181808
    (@QuadAP.Power.join 2 1 0 49152 106496
      (@QuadAP.Power.join 2 1 0 24576 49152
        (@QuadAP.Power.join 2 1 0 8192 24576
          (@QuadAP.Power.chunk_sound 2 1 0 8192 512 words2_1 spec2_1 c2_1_0)
          (@QuadAP.Power.join 2 1 8192 16384 24576
            (@QuadAP.Power.chunk_sound 2 1 8192 8192 512 words2_1 spec2_1 c2_1_1)
            (@QuadAP.Power.chunk_sound 2 1 16384 8192 512 words2_1 spec2_1 c2_1_2)))
        (@QuadAP.Power.join 2 1 24576 32768 49152
          (@QuadAP.Power.chunk_sound 2 1 24576 8192 512 words2_1 spec2_1 c2_1_3)
          (@QuadAP.Power.join 2 1 32768 40960 49152
            (@QuadAP.Power.chunk_sound 2 1 32768 8192 512 words2_1 spec2_1 c2_1_4)
            (@QuadAP.Power.chunk_sound 2 1 40960 8192 512 words2_1 spec2_1 c2_1_5))))
      (@QuadAP.Power.join 2 1 49152 73728 106496
        (@QuadAP.Power.join 2 1 49152 57344 73728
          (@QuadAP.Power.chunk_sound 2 1 49152 8192 512 words2_1 spec2_1 c2_1_6)
          (@QuadAP.Power.join 2 1 57344 65536 73728
            (@QuadAP.Power.chunk_sound 2 1 57344 8192 512 words2_1 spec2_1 c2_1_7)
            (@QuadAP.Power.chunk_sound 2 1 65536 8192 512 words2_1 spec2_1 c2_1_8)))
        (@QuadAP.Power.join 2 1 73728 90112 106496
          (@QuadAP.Power.join 2 1 73728 81920 90112
            (@QuadAP.Power.chunk_sound 2 1 73728 8192 512 words2_1 spec2_1 c2_1_9)
            (@QuadAP.Power.chunk_sound 2 1 81920 8192 512 words2_1 spec2_1 c2_1_10))
          (@QuadAP.Power.join 2 1 90112 98304 106496
            (@QuadAP.Power.chunk_sound 2 1 90112 8192 512 words2_1 spec2_1 c2_1_11)
            (@QuadAP.Power.chunk_sound 2 1 98304 8192 512 words2_1 spec2_1 c2_1_12)))))
    (@QuadAP.Power.join 2 1 106496 155648 181808
      (@QuadAP.Power.join 2 1 106496 131072 155648
        (@QuadAP.Power.join 2 1 106496 114688 131072
          (@QuadAP.Power.chunk_sound 2 1 106496 8192 512 words2_1 spec2_1 c2_1_13)
          (@QuadAP.Power.join 2 1 114688 122880 131072
            (@QuadAP.Power.chunk_sound 2 1 114688 8192 512 words2_1 spec2_1 c2_1_14)
            (@QuadAP.Power.chunk_sound 2 1 122880 8192 512 words2_1 spec2_1 c2_1_15)))
        (@QuadAP.Power.join 2 1 131072 139264 155648
          (@QuadAP.Power.chunk_sound 2 1 131072 8192 512 words2_1 spec2_1 c2_1_16)
          (@QuadAP.Power.join 2 1 139264 147456 155648
            (@QuadAP.Power.chunk_sound 2 1 139264 8192 512 words2_1 spec2_1 c2_1_17)
            (@QuadAP.Power.chunk_sound 2 1 147456 8192 512 words2_1 spec2_1 c2_1_18))))
      (@QuadAP.Power.join 2 1 155648 180224 181808
        (@QuadAP.Power.join 2 1 155648 163840 180224
          (@QuadAP.Power.chunk_sound 2 1 155648 8192 512 words2_1 spec2_1 c2_1_19)
          (@QuadAP.Power.join 2 1 163840 172032 180224
            (@QuadAP.Power.chunk_sound 2 1 163840 8192 512 words2_1 spec2_1 c2_1_20)
            (@QuadAP.Power.chunk_sound 2 1 172032 8192 512 words2_1 spec2_1 c2_1_21)))
        (@QuadAP.Power.join 2 1 180224 181760 181808
          (@QuadAP.Power.join 2 1 180224 181248 181760
            (@QuadAP.Power.chunk_sound 2 1 180224 1024 512 words2_1 spec2_1 c2_1_22)
            (@QuadAP.Power.chunk_sound 2 1 181248 512 512 words2_1 spec2_1 c2_1_23))
          (@QuadAP.Power.join 2 1 181760 181792 181808
            (@QuadAP.Power.chunk_sound 2 1 181760 32 512 words2_1 spec2_1 c2_1_24)
            (@QuadAP.Power.chunk_sound 2 1 181792 16 512 words2_1 spec2_1 c2_1_25))))))

end QuadAP.Power

namespace QuadAP.Power

theorem result2 : PowResult 16 :=
  full (k := 2) (by decide) span2_0 span2_1

end QuadAP.Power
