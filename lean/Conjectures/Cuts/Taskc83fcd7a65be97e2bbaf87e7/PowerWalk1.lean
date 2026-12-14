import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power100
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power101
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power110
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power111

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

namespace QuadAP.Power

private noncomputable def side0_1_0 : List (List (ℕ × ℕ)) :=
  [Block100.pairs0, Block110.pairs0]

private noncomputable def side1_1_0 : List (List (ℕ × ℕ)) :=
  [Block101.pairs0, Block111.pairs0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words1_0_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 0 1 side0_1_0 side1_1_0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words1_0 : List (ℕ × ℕ) := words1_0_raw.1

theorem spec1_0 : WordsOK 1 0 words1_0 := by
  have hp0 : ∀ t ≤ 1, PairSoundAt 0 1 0 t (side0_1_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Block100.sound0
    · exact Block110.sound0
  have hp1 : ∀ t ≤ 1, PairSoundAt 0 1 1 t (side1_1_0.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Block101.sound0
    · exact Block111.sound0
  intro u hu m hm
  unfold words1_0
  rw [words1_0_raw.2]
  exact reconstructFromPairs_lane_eq 0 (by decide) (Ap2PowBanksAll.atom_logBin_supp 1 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 1 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_0 : checkChunk 1 0 0 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_1 : checkChunk 1 0 8192 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_2 : checkChunk 1 0 16384 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_3 : checkChunk 1 0 24576 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_4 : checkChunk 1 0 32768 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_5 : checkChunk 1 0 40960 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_6 : checkChunk 1 0 49152 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_7 : checkChunk 1 0 57344 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_8 : checkChunk 1 0 65536 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_9 : checkChunk 1 0 73728 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_10 : checkChunk 1 0 81920 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_11 : checkChunk 1 0 90112 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_12 : checkChunk 1 0 98304 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_13 : checkChunk 1 0 106496 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_14 : checkChunk 1 0 114688 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_15 : checkChunk 1 0 122880 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_16 : checkChunk 1 0 131072 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_17 : checkChunk 1 0 139264 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_18 : checkChunk 1 0 147456 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_19 : checkChunk 1 0 155648 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_20 : checkChunk 1 0 163840 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_21 : checkChunk 1 0 172032 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_22 : checkChunk 1 0 180224 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_23 : checkChunk 1 0 188416 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_24 : checkChunk 1 0 196608 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_25 : checkChunk 1 0 204800 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_26 : checkChunk 1 0 212992 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_27 : checkChunk 1 0 221184 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_28 : checkChunk 1 0 229376 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_29 : checkChunk 1 0 237568 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_30 : checkChunk 1 0 245760 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_31 : checkChunk 1 0 253952 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_32 : checkChunk 1 0 262144 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_33 : checkChunk 1 0 270336 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_34 : checkChunk 1 0 278528 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_35 : checkChunk 1 0 286720 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_36 : checkChunk 1 0 294912 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_37 : checkChunk 1 0 303104 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_38 : checkChunk 1 0 311296 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_39 : checkChunk 1 0 319488 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_40 : checkChunk 1 0 327680 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_41 : checkChunk 1 0 335872 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_42 : checkChunk 1 0 344064 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_43 : checkChunk 1 0 352256 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_44 : checkChunk 1 0 360448 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_45 : checkChunk 1 0 368640 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_46 : checkChunk 1 0 376832 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_47 : checkChunk 1 0 385024 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_48 : checkChunk 1 0 393216 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_49 : checkChunk 1 0 401408 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_50 : checkChunk 1 0 409600 8192 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_51 : checkChunk 1 0 417792 2048 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_52 : checkChunk 1 0 419840 1024 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_53 : checkChunk 1 0 420864 512 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_54 : checkChunk 1 0 421376 256 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_55 : checkChunk 1 0 421632 128 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_56 : checkChunk 1 0 421760 32 512 words1_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_0_57 : checkChunk 1 0 421792 16 512 words1_0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span1_0 : WalkSpan 1 0 0 421808 :=
  (@QuadAP.Power.join 1 0 0 237568 421808
    (@QuadAP.Power.join 1 0 0 114688 237568
      (@QuadAP.Power.join 1 0 0 57344 114688
        (@QuadAP.Power.join 1 0 0 24576 57344
          (@QuadAP.Power.join 1 0 0 8192 24576
            (@QuadAP.Power.chunk_sound 1 0 0 8192 512 words1_0 spec1_0 c1_0_0)
            (@QuadAP.Power.join 1 0 8192 16384 24576
              (@QuadAP.Power.chunk_sound 1 0 8192 8192 512 words1_0 spec1_0 c1_0_1)
              (@QuadAP.Power.chunk_sound 1 0 16384 8192 512 words1_0 spec1_0 c1_0_2)))
          (@QuadAP.Power.join 1 0 24576 40960 57344
            (@QuadAP.Power.join 1 0 24576 32768 40960
              (@QuadAP.Power.chunk_sound 1 0 24576 8192 512 words1_0 spec1_0 c1_0_3)
              (@QuadAP.Power.chunk_sound 1 0 32768 8192 512 words1_0 spec1_0 c1_0_4))
            (@QuadAP.Power.join 1 0 40960 49152 57344
              (@QuadAP.Power.chunk_sound 1 0 40960 8192 512 words1_0 spec1_0 c1_0_5)
              (@QuadAP.Power.chunk_sound 1 0 49152 8192 512 words1_0 spec1_0 c1_0_6))))
        (@QuadAP.Power.join 1 0 57344 81920 114688
          (@QuadAP.Power.join 1 0 57344 65536 81920
            (@QuadAP.Power.chunk_sound 1 0 57344 8192 512 words1_0 spec1_0 c1_0_7)
            (@QuadAP.Power.join 1 0 65536 73728 81920
              (@QuadAP.Power.chunk_sound 1 0 65536 8192 512 words1_0 spec1_0 c1_0_8)
              (@QuadAP.Power.chunk_sound 1 0 73728 8192 512 words1_0 spec1_0 c1_0_9)))
          (@QuadAP.Power.join 1 0 81920 98304 114688
            (@QuadAP.Power.join 1 0 81920 90112 98304
              (@QuadAP.Power.chunk_sound 1 0 81920 8192 512 words1_0 spec1_0 c1_0_10)
              (@QuadAP.Power.chunk_sound 1 0 90112 8192 512 words1_0 spec1_0 c1_0_11))
            (@QuadAP.Power.join 1 0 98304 106496 114688
              (@QuadAP.Power.chunk_sound 1 0 98304 8192 512 words1_0 spec1_0 c1_0_12)
              (@QuadAP.Power.chunk_sound 1 0 106496 8192 512 words1_0 spec1_0 c1_0_13)))))
      (@QuadAP.Power.join 1 0 114688 172032 237568
        (@QuadAP.Power.join 1 0 114688 139264 172032
          (@QuadAP.Power.join 1 0 114688 122880 139264
            (@QuadAP.Power.chunk_sound 1 0 114688 8192 512 words1_0 spec1_0 c1_0_14)
            (@QuadAP.Power.join 1 0 122880 131072 139264
              (@QuadAP.Power.chunk_sound 1 0 122880 8192 512 words1_0 spec1_0 c1_0_15)
              (@QuadAP.Power.chunk_sound 1 0 131072 8192 512 words1_0 spec1_0 c1_0_16)))
          (@QuadAP.Power.join 1 0 139264 155648 172032
            (@QuadAP.Power.join 1 0 139264 147456 155648
              (@QuadAP.Power.chunk_sound 1 0 139264 8192 512 words1_0 spec1_0 c1_0_17)
              (@QuadAP.Power.chunk_sound 1 0 147456 8192 512 words1_0 spec1_0 c1_0_18))
            (@QuadAP.Power.join 1 0 155648 163840 172032
              (@QuadAP.Power.chunk_sound 1 0 155648 8192 512 words1_0 spec1_0 c1_0_19)
              (@QuadAP.Power.chunk_sound 1 0 163840 8192 512 words1_0 spec1_0 c1_0_20))))
        (@QuadAP.Power.join 1 0 172032 204800 237568
          (@QuadAP.Power.join 1 0 172032 188416 204800
            (@QuadAP.Power.join 1 0 172032 180224 188416
              (@QuadAP.Power.chunk_sound 1 0 172032 8192 512 words1_0 spec1_0 c1_0_21)
              (@QuadAP.Power.chunk_sound 1 0 180224 8192 512 words1_0 spec1_0 c1_0_22))
            (@QuadAP.Power.join 1 0 188416 196608 204800
              (@QuadAP.Power.chunk_sound 1 0 188416 8192 512 words1_0 spec1_0 c1_0_23)
              (@QuadAP.Power.chunk_sound 1 0 196608 8192 512 words1_0 spec1_0 c1_0_24)))
          (@QuadAP.Power.join 1 0 204800 221184 237568
            (@QuadAP.Power.join 1 0 204800 212992 221184
              (@QuadAP.Power.chunk_sound 1 0 204800 8192 512 words1_0 spec1_0 c1_0_25)
              (@QuadAP.Power.chunk_sound 1 0 212992 8192 512 words1_0 spec1_0 c1_0_26))
            (@QuadAP.Power.join 1 0 221184 229376 237568
              (@QuadAP.Power.chunk_sound 1 0 221184 8192 512 words1_0 spec1_0 c1_0_27)
              (@QuadAP.Power.chunk_sound 1 0 229376 8192 512 words1_0 spec1_0 c1_0_28))))))
    (@QuadAP.Power.join 1 0 237568 352256 421808
      (@QuadAP.Power.join 1 0 237568 294912 352256
        (@QuadAP.Power.join 1 0 237568 262144 294912
          (@QuadAP.Power.join 1 0 237568 245760 262144
            (@QuadAP.Power.chunk_sound 1 0 237568 8192 512 words1_0 spec1_0 c1_0_29)
            (@QuadAP.Power.join 1 0 245760 253952 262144
              (@QuadAP.Power.chunk_sound 1 0 245760 8192 512 words1_0 spec1_0 c1_0_30)
              (@QuadAP.Power.chunk_sound 1 0 253952 8192 512 words1_0 spec1_0 c1_0_31)))
          (@QuadAP.Power.join 1 0 262144 278528 294912
            (@QuadAP.Power.join 1 0 262144 270336 278528
              (@QuadAP.Power.chunk_sound 1 0 262144 8192 512 words1_0 spec1_0 c1_0_32)
              (@QuadAP.Power.chunk_sound 1 0 270336 8192 512 words1_0 spec1_0 c1_0_33))
            (@QuadAP.Power.join 1 0 278528 286720 294912
              (@QuadAP.Power.chunk_sound 1 0 278528 8192 512 words1_0 spec1_0 c1_0_34)
              (@QuadAP.Power.chunk_sound 1 0 286720 8192 512 words1_0 spec1_0 c1_0_35))))
        (@QuadAP.Power.join 1 0 294912 319488 352256
          (@QuadAP.Power.join 1 0 294912 303104 319488
            (@QuadAP.Power.chunk_sound 1 0 294912 8192 512 words1_0 spec1_0 c1_0_36)
            (@QuadAP.Power.join 1 0 303104 311296 319488
              (@QuadAP.Power.chunk_sound 1 0 303104 8192 512 words1_0 spec1_0 c1_0_37)
              (@QuadAP.Power.chunk_sound 1 0 311296 8192 512 words1_0 spec1_0 c1_0_38)))
          (@QuadAP.Power.join 1 0 319488 335872 352256
            (@QuadAP.Power.join 1 0 319488 327680 335872
              (@QuadAP.Power.chunk_sound 1 0 319488 8192 512 words1_0 spec1_0 c1_0_39)
              (@QuadAP.Power.chunk_sound 1 0 327680 8192 512 words1_0 spec1_0 c1_0_40))
            (@QuadAP.Power.join 1 0 335872 344064 352256
              (@QuadAP.Power.chunk_sound 1 0 335872 8192 512 words1_0 spec1_0 c1_0_41)
              (@QuadAP.Power.chunk_sound 1 0 344064 8192 512 words1_0 spec1_0 c1_0_42)))))
      (@QuadAP.Power.join 1 0 352256 409600 421808
        (@QuadAP.Power.join 1 0 352256 376832 409600
          (@QuadAP.Power.join 1 0 352256 360448 376832
            (@QuadAP.Power.chunk_sound 1 0 352256 8192 512 words1_0 spec1_0 c1_0_43)
            (@QuadAP.Power.join 1 0 360448 368640 376832
              (@QuadAP.Power.chunk_sound 1 0 360448 8192 512 words1_0 spec1_0 c1_0_44)
              (@QuadAP.Power.chunk_sound 1 0 368640 8192 512 words1_0 spec1_0 c1_0_45)))
          (@QuadAP.Power.join 1 0 376832 393216 409600
            (@QuadAP.Power.join 1 0 376832 385024 393216
              (@QuadAP.Power.chunk_sound 1 0 376832 8192 512 words1_0 spec1_0 c1_0_46)
              (@QuadAP.Power.chunk_sound 1 0 385024 8192 512 words1_0 spec1_0 c1_0_47))
            (@QuadAP.Power.join 1 0 393216 401408 409600
              (@QuadAP.Power.chunk_sound 1 0 393216 8192 512 words1_0 spec1_0 c1_0_48)
              (@QuadAP.Power.chunk_sound 1 0 401408 8192 512 words1_0 spec1_0 c1_0_49))))
        (@QuadAP.Power.join 1 0 409600 421376 421808
          (@QuadAP.Power.join 1 0 409600 419840 421376
            (@QuadAP.Power.join 1 0 409600 417792 419840
              (@QuadAP.Power.chunk_sound 1 0 409600 8192 512 words1_0 spec1_0 c1_0_50)
              (@QuadAP.Power.chunk_sound 1 0 417792 2048 512 words1_0 spec1_0 c1_0_51))
            (@QuadAP.Power.join 1 0 419840 420864 421376
              (@QuadAP.Power.chunk_sound 1 0 419840 1024 512 words1_0 spec1_0 c1_0_52)
              (@QuadAP.Power.chunk_sound 1 0 420864 512 512 words1_0 spec1_0 c1_0_53)))
          (@QuadAP.Power.join 1 0 421376 421760 421808
            (@QuadAP.Power.join 1 0 421376 421632 421760
              (@QuadAP.Power.chunk_sound 1 0 421376 256 512 words1_0 spec1_0 c1_0_54)
              (@QuadAP.Power.chunk_sound 1 0 421632 128 512 words1_0 spec1_0 c1_0_55))
            (@QuadAP.Power.join 1 0 421760 421792 421808
              (@QuadAP.Power.chunk_sound 1 0 421760 32 512 words1_0 spec1_0 c1_0_56)
              (@QuadAP.Power.chunk_sound 1 0 421792 16 512 words1_0 spec1_0 c1_0_57)))))))

end QuadAP.Power

namespace QuadAP.Power

private noncomputable def side0_1_1 : List (List (ℕ × ℕ)) :=
  [Block100.pairs1, Block110.pairs1]

private noncomputable def side1_1_1 : List (List (ℕ × ℕ)) :=
  [Block101.pairs1, Block111.pairs1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words1_1_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 1 1 side0_1_1 side1_1_1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words1_1 : List (ℕ × ℕ) := words1_1_raw.1

theorem spec1_1 : WordsOK 1 1 words1_1 := by
  have hp0 : ∀ t ≤ 1, PairSoundAt 1 1 0 t (side0_1_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Block100.sound1
    · exact Block110.sound1
  have hp1 : ∀ t ≤ 1, PairSoundAt 1 1 1 t (side1_1_1.getD t []) := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact Block101.sound1
    · exact Block111.sound1
  intro u hu m hm
  unfold words1_1
  rw [words1_1_raw.2]
  exact reconstructFromPairs_lane_eq 1 (by decide) (Ap2PowBanksAll.atom_logBin_supp 1 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 1 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_0 : checkChunk 1 1 0 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_1 : checkChunk 1 1 8192 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_2 : checkChunk 1 1 16384 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_3 : checkChunk 1 1 24576 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_4 : checkChunk 1 1 32768 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_5 : checkChunk 1 1 40960 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_6 : checkChunk 1 1 49152 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_7 : checkChunk 1 1 57344 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_8 : checkChunk 1 1 65536 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_9 : checkChunk 1 1 73728 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_10 : checkChunk 1 1 81920 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_11 : checkChunk 1 1 90112 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_12 : checkChunk 1 1 98304 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_13 : checkChunk 1 1 106496 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_14 : checkChunk 1 1 114688 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_15 : checkChunk 1 1 122880 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_16 : checkChunk 1 1 131072 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_17 : checkChunk 1 1 139264 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_18 : checkChunk 1 1 147456 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_19 : checkChunk 1 1 155648 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_20 : checkChunk 1 1 163840 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_21 : checkChunk 1 1 172032 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_22 : checkChunk 1 1 180224 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_23 : checkChunk 1 1 188416 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_24 : checkChunk 1 1 196608 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_25 : checkChunk 1 1 204800 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_26 : checkChunk 1 1 212992 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_27 : checkChunk 1 1 221184 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_28 : checkChunk 1 1 229376 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_29 : checkChunk 1 1 237568 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_30 : checkChunk 1 1 245760 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_31 : checkChunk 1 1 253952 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_32 : checkChunk 1 1 262144 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_33 : checkChunk 1 1 270336 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_34 : checkChunk 1 1 278528 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_35 : checkChunk 1 1 286720 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_36 : checkChunk 1 1 294912 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_37 : checkChunk 1 1 303104 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_38 : checkChunk 1 1 311296 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_39 : checkChunk 1 1 319488 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_40 : checkChunk 1 1 327680 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_41 : checkChunk 1 1 335872 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_42 : checkChunk 1 1 344064 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_43 : checkChunk 1 1 352256 8192 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_44 : checkChunk 1 1 360448 2048 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_45 : checkChunk 1 1 362496 1024 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_46 : checkChunk 1 1 363520 64 512 words1_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c1_1_47 : checkChunk 1 1 363584 32 512 words1_1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span1_1 : WalkSpan 1 1 0 363616 :=
  (@QuadAP.Power.join 1 1 0 196608 363616
    (@QuadAP.Power.join 1 1 0 98304 196608
      (@QuadAP.Power.join 1 1 0 49152 98304
        (@QuadAP.Power.join 1 1 0 24576 49152
          (@QuadAP.Power.join 1 1 0 8192 24576
            (@QuadAP.Power.chunk_sound 1 1 0 8192 512 words1_1 spec1_1 c1_1_0)
            (@QuadAP.Power.join 1 1 8192 16384 24576
              (@QuadAP.Power.chunk_sound 1 1 8192 8192 512 words1_1 spec1_1 c1_1_1)
              (@QuadAP.Power.chunk_sound 1 1 16384 8192 512 words1_1 spec1_1 c1_1_2)))
          (@QuadAP.Power.join 1 1 24576 32768 49152
            (@QuadAP.Power.chunk_sound 1 1 24576 8192 512 words1_1 spec1_1 c1_1_3)
            (@QuadAP.Power.join 1 1 32768 40960 49152
              (@QuadAP.Power.chunk_sound 1 1 32768 8192 512 words1_1 spec1_1 c1_1_4)
              (@QuadAP.Power.chunk_sound 1 1 40960 8192 512 words1_1 spec1_1 c1_1_5))))
        (@QuadAP.Power.join 1 1 49152 73728 98304
          (@QuadAP.Power.join 1 1 49152 57344 73728
            (@QuadAP.Power.chunk_sound 1 1 49152 8192 512 words1_1 spec1_1 c1_1_6)
            (@QuadAP.Power.join 1 1 57344 65536 73728
              (@QuadAP.Power.chunk_sound 1 1 57344 8192 512 words1_1 spec1_1 c1_1_7)
              (@QuadAP.Power.chunk_sound 1 1 65536 8192 512 words1_1 spec1_1 c1_1_8)))
          (@QuadAP.Power.join 1 1 73728 81920 98304
            (@QuadAP.Power.chunk_sound 1 1 73728 8192 512 words1_1 spec1_1 c1_1_9)
            (@QuadAP.Power.join 1 1 81920 90112 98304
              (@QuadAP.Power.chunk_sound 1 1 81920 8192 512 words1_1 spec1_1 c1_1_10)
              (@QuadAP.Power.chunk_sound 1 1 90112 8192 512 words1_1 spec1_1 c1_1_11)))))
      (@QuadAP.Power.join 1 1 98304 147456 196608
        (@QuadAP.Power.join 1 1 98304 122880 147456
          (@QuadAP.Power.join 1 1 98304 106496 122880
            (@QuadAP.Power.chunk_sound 1 1 98304 8192 512 words1_1 spec1_1 c1_1_12)
            (@QuadAP.Power.join 1 1 106496 114688 122880
              (@QuadAP.Power.chunk_sound 1 1 106496 8192 512 words1_1 spec1_1 c1_1_13)
              (@QuadAP.Power.chunk_sound 1 1 114688 8192 512 words1_1 spec1_1 c1_1_14)))
          (@QuadAP.Power.join 1 1 122880 131072 147456
            (@QuadAP.Power.chunk_sound 1 1 122880 8192 512 words1_1 spec1_1 c1_1_15)
            (@QuadAP.Power.join 1 1 131072 139264 147456
              (@QuadAP.Power.chunk_sound 1 1 131072 8192 512 words1_1 spec1_1 c1_1_16)
              (@QuadAP.Power.chunk_sound 1 1 139264 8192 512 words1_1 spec1_1 c1_1_17))))
        (@QuadAP.Power.join 1 1 147456 172032 196608
          (@QuadAP.Power.join 1 1 147456 155648 172032
            (@QuadAP.Power.chunk_sound 1 1 147456 8192 512 words1_1 spec1_1 c1_1_18)
            (@QuadAP.Power.join 1 1 155648 163840 172032
              (@QuadAP.Power.chunk_sound 1 1 155648 8192 512 words1_1 spec1_1 c1_1_19)
              (@QuadAP.Power.chunk_sound 1 1 163840 8192 512 words1_1 spec1_1 c1_1_20)))
          (@QuadAP.Power.join 1 1 172032 180224 196608
            (@QuadAP.Power.chunk_sound 1 1 172032 8192 512 words1_1 spec1_1 c1_1_21)
            (@QuadAP.Power.join 1 1 180224 188416 196608
              (@QuadAP.Power.chunk_sound 1 1 180224 8192 512 words1_1 spec1_1 c1_1_22)
              (@QuadAP.Power.chunk_sound 1 1 188416 8192 512 words1_1 spec1_1 c1_1_23))))))
    (@QuadAP.Power.join 1 1 196608 294912 363616
      (@QuadAP.Power.join 1 1 196608 245760 294912
        (@QuadAP.Power.join 1 1 196608 221184 245760
          (@QuadAP.Power.join 1 1 196608 204800 221184
            (@QuadAP.Power.chunk_sound 1 1 196608 8192 512 words1_1 spec1_1 c1_1_24)
            (@QuadAP.Power.join 1 1 204800 212992 221184
              (@QuadAP.Power.chunk_sound 1 1 204800 8192 512 words1_1 spec1_1 c1_1_25)
              (@QuadAP.Power.chunk_sound 1 1 212992 8192 512 words1_1 spec1_1 c1_1_26)))
          (@QuadAP.Power.join 1 1 221184 229376 245760
            (@QuadAP.Power.chunk_sound 1 1 221184 8192 512 words1_1 spec1_1 c1_1_27)
            (@QuadAP.Power.join 1 1 229376 237568 245760
              (@QuadAP.Power.chunk_sound 1 1 229376 8192 512 words1_1 spec1_1 c1_1_28)
              (@QuadAP.Power.chunk_sound 1 1 237568 8192 512 words1_1 spec1_1 c1_1_29))))
        (@QuadAP.Power.join 1 1 245760 270336 294912
          (@QuadAP.Power.join 1 1 245760 253952 270336
            (@QuadAP.Power.chunk_sound 1 1 245760 8192 512 words1_1 spec1_1 c1_1_30)
            (@QuadAP.Power.join 1 1 253952 262144 270336
              (@QuadAP.Power.chunk_sound 1 1 253952 8192 512 words1_1 spec1_1 c1_1_31)
              (@QuadAP.Power.chunk_sound 1 1 262144 8192 512 words1_1 spec1_1 c1_1_32)))
          (@QuadAP.Power.join 1 1 270336 278528 294912
            (@QuadAP.Power.chunk_sound 1 1 270336 8192 512 words1_1 spec1_1 c1_1_33)
            (@QuadAP.Power.join 1 1 278528 286720 294912
              (@QuadAP.Power.chunk_sound 1 1 278528 8192 512 words1_1 spec1_1 c1_1_34)
              (@QuadAP.Power.chunk_sound 1 1 286720 8192 512 words1_1 spec1_1 c1_1_35)))))
      (@QuadAP.Power.join 1 1 294912 344064 363616
        (@QuadAP.Power.join 1 1 294912 319488 344064
          (@QuadAP.Power.join 1 1 294912 303104 319488
            (@QuadAP.Power.chunk_sound 1 1 294912 8192 512 words1_1 spec1_1 c1_1_36)
            (@QuadAP.Power.join 1 1 303104 311296 319488
              (@QuadAP.Power.chunk_sound 1 1 303104 8192 512 words1_1 spec1_1 c1_1_37)
              (@QuadAP.Power.chunk_sound 1 1 311296 8192 512 words1_1 spec1_1 c1_1_38)))
          (@QuadAP.Power.join 1 1 319488 327680 344064
            (@QuadAP.Power.chunk_sound 1 1 319488 8192 512 words1_1 spec1_1 c1_1_39)
            (@QuadAP.Power.join 1 1 327680 335872 344064
              (@QuadAP.Power.chunk_sound 1 1 327680 8192 512 words1_1 spec1_1 c1_1_40)
              (@QuadAP.Power.chunk_sound 1 1 335872 8192 512 words1_1 spec1_1 c1_1_41))))
        (@QuadAP.Power.join 1 1 344064 362496 363616
          (@QuadAP.Power.join 1 1 344064 352256 362496
            (@QuadAP.Power.chunk_sound 1 1 344064 8192 512 words1_1 spec1_1 c1_1_42)
            (@QuadAP.Power.join 1 1 352256 360448 362496
              (@QuadAP.Power.chunk_sound 1 1 352256 8192 512 words1_1 spec1_1 c1_1_43)
              (@QuadAP.Power.chunk_sound 1 1 360448 2048 512 words1_1 spec1_1 c1_1_44)))
          (@QuadAP.Power.join 1 1 362496 363520 363616
            (@QuadAP.Power.chunk_sound 1 1 362496 1024 512 words1_1 spec1_1 c1_1_45)
            (@QuadAP.Power.join 1 1 363520 363584 363616
              (@QuadAP.Power.chunk_sound 1 1 363520 64 512 words1_1 spec1_1 c1_1_46)
              (@QuadAP.Power.chunk_sound 1 1 363584 32 512 words1_1 spec1_1 c1_1_47)))))))

end QuadAP.Power

namespace QuadAP.Power

theorem result1 : PowResult 8 :=
  full (k := 1) (by decide) span1_0 span1_1

end QuadAP.Power
