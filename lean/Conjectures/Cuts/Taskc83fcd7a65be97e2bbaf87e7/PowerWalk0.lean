import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerWalk
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power000
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Power001

/- Adapted from yxydw98, Task526c9b49614d44d25300ea64.EngineB,
revision 77918ecd6 (Apache-2.0).

Each block encloses both integer endpoints of every step using the two
quadratic bounds for the exponential. If the common bounds are too wide,
the checker splits the block and checks both halves. -/

namespace QuadAP.Power

private noncomputable def side0_0_0 : List (List (ℕ × ℕ)) :=
  [Block000.pairs0]

private noncomputable def side1_0_0 : List (List (ℕ × ℕ)) :=
  [Block001.pairs0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words0_0_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 0 0 side0_0_0 side1_0_0} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words0_0 : List (ℕ × ℕ) := words0_0_raw.1

theorem spec0_0 : WordsOK 0 0 words0_0 := by
  have hp0 : ∀ t ≤ 0, PairSoundAt 0 0 0 t (side0_0_0.getD t []) := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact Block000.sound0
  have hp1 : ∀ t ≤ 0, PairSoundAt 0 0 1 t (side1_0_0.getD t []) := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact Block001.sound0
  intro u hu m hm
  unfold words0_0
  rw [words0_0_raw.2]
  exact reconstructFromPairs_lane_eq 0 (by decide) (Ap2PowBanksAll.atom_logBin_supp 0 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 0 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_0 : checkChunk 0 0 0 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_1 : checkChunk 0 0 16384 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_2 : checkChunk 0 0 32768 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_3 : checkChunk 0 0 49152 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_4 : checkChunk 0 0 65536 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_5 : checkChunk 0 0 81920 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_6 : checkChunk 0 0 98304 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_7 : checkChunk 0 0 114688 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_8 : checkChunk 0 0 131072 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_9 : checkChunk 0 0 147456 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_10 : checkChunk 0 0 163840 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_11 : checkChunk 0 0 180224 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_12 : checkChunk 0 0 196608 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_13 : checkChunk 0 0 212992 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_14 : checkChunk 0 0 229376 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_15 : checkChunk 0 0 245760 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_16 : checkChunk 0 0 262144 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_17 : checkChunk 0 0 278528 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_18 : checkChunk 0 0 294912 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_19 : checkChunk 0 0 311296 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_20 : checkChunk 0 0 327680 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_21 : checkChunk 0 0 344064 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_22 : checkChunk 0 0 360448 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_23 : checkChunk 0 0 376832 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_24 : checkChunk 0 0 393216 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_25 : checkChunk 0 0 409600 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_26 : checkChunk 0 0 425984 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_27 : checkChunk 0 0 442368 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_28 : checkChunk 0 0 458752 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_29 : checkChunk 0 0 475136 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_30 : checkChunk 0 0 491520 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_31 : checkChunk 0 0 507904 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_32 : checkChunk 0 0 524288 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_33 : checkChunk 0 0 540672 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_34 : checkChunk 0 0 557056 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_35 : checkChunk 0 0 573440 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_36 : checkChunk 0 0 589824 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_37 : checkChunk 0 0 606208 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_38 : checkChunk 0 0 622592 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_39 : checkChunk 0 0 638976 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_40 : checkChunk 0 0 655360 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_41 : checkChunk 0 0 671744 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_42 : checkChunk 0 0 688128 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_43 : checkChunk 0 0 704512 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_44 : checkChunk 0 0 720896 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_45 : checkChunk 0 0 737280 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_46 : checkChunk 0 0 753664 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_47 : checkChunk 0 0 770048 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_48 : checkChunk 0 0 786432 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_49 : checkChunk 0 0 802816 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_50 : checkChunk 0 0 819200 16384 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_51 : checkChunk 0 0 835584 4096 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_52 : checkChunk 0 0 839680 2048 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_53 : checkChunk 0 0 841728 1024 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_54 : checkChunk 0 0 842752 512 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_55 : checkChunk 0 0 843264 256 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_56 : checkChunk 0 0 843520 64 512 words0_0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_0_57 : checkChunk 0 0 843584 32 512 words0_0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span0_0 : WalkSpan 0 0 0 843616 :=
  (@QuadAP.Power.join 0 0 0 475136 843616
    (@QuadAP.Power.join 0 0 0 229376 475136
      (@QuadAP.Power.join 0 0 0 114688 229376
        (@QuadAP.Power.join 0 0 0 49152 114688
          (@QuadAP.Power.join 0 0 0 16384 49152
            (@QuadAP.Power.chunk_sound 0 0 0 16384 512 words0_0 spec0_0 c0_0_0)
            (@QuadAP.Power.join 0 0 16384 32768 49152
              (@QuadAP.Power.chunk_sound 0 0 16384 16384 512 words0_0 spec0_0 c0_0_1)
              (@QuadAP.Power.chunk_sound 0 0 32768 16384 512 words0_0 spec0_0 c0_0_2)))
          (@QuadAP.Power.join 0 0 49152 81920 114688
            (@QuadAP.Power.join 0 0 49152 65536 81920
              (@QuadAP.Power.chunk_sound 0 0 49152 16384 512 words0_0 spec0_0 c0_0_3)
              (@QuadAP.Power.chunk_sound 0 0 65536 16384 512 words0_0 spec0_0 c0_0_4))
            (@QuadAP.Power.join 0 0 81920 98304 114688
              (@QuadAP.Power.chunk_sound 0 0 81920 16384 512 words0_0 spec0_0 c0_0_5)
              (@QuadAP.Power.chunk_sound 0 0 98304 16384 512 words0_0 spec0_0 c0_0_6))))
        (@QuadAP.Power.join 0 0 114688 163840 229376
          (@QuadAP.Power.join 0 0 114688 131072 163840
            (@QuadAP.Power.chunk_sound 0 0 114688 16384 512 words0_0 spec0_0 c0_0_7)
            (@QuadAP.Power.join 0 0 131072 147456 163840
              (@QuadAP.Power.chunk_sound 0 0 131072 16384 512 words0_0 spec0_0 c0_0_8)
              (@QuadAP.Power.chunk_sound 0 0 147456 16384 512 words0_0 spec0_0 c0_0_9)))
          (@QuadAP.Power.join 0 0 163840 196608 229376
            (@QuadAP.Power.join 0 0 163840 180224 196608
              (@QuadAP.Power.chunk_sound 0 0 163840 16384 512 words0_0 spec0_0 c0_0_10)
              (@QuadAP.Power.chunk_sound 0 0 180224 16384 512 words0_0 spec0_0 c0_0_11))
            (@QuadAP.Power.join 0 0 196608 212992 229376
              (@QuadAP.Power.chunk_sound 0 0 196608 16384 512 words0_0 spec0_0 c0_0_12)
              (@QuadAP.Power.chunk_sound 0 0 212992 16384 512 words0_0 spec0_0 c0_0_13)))))
      (@QuadAP.Power.join 0 0 229376 344064 475136
        (@QuadAP.Power.join 0 0 229376 278528 344064
          (@QuadAP.Power.join 0 0 229376 245760 278528
            (@QuadAP.Power.chunk_sound 0 0 229376 16384 512 words0_0 spec0_0 c0_0_14)
            (@QuadAP.Power.join 0 0 245760 262144 278528
              (@QuadAP.Power.chunk_sound 0 0 245760 16384 512 words0_0 spec0_0 c0_0_15)
              (@QuadAP.Power.chunk_sound 0 0 262144 16384 512 words0_0 spec0_0 c0_0_16)))
          (@QuadAP.Power.join 0 0 278528 311296 344064
            (@QuadAP.Power.join 0 0 278528 294912 311296
              (@QuadAP.Power.chunk_sound 0 0 278528 16384 512 words0_0 spec0_0 c0_0_17)
              (@QuadAP.Power.chunk_sound 0 0 294912 16384 512 words0_0 spec0_0 c0_0_18))
            (@QuadAP.Power.join 0 0 311296 327680 344064
              (@QuadAP.Power.chunk_sound 0 0 311296 16384 512 words0_0 spec0_0 c0_0_19)
              (@QuadAP.Power.chunk_sound 0 0 327680 16384 512 words0_0 spec0_0 c0_0_20))))
        (@QuadAP.Power.join 0 0 344064 409600 475136
          (@QuadAP.Power.join 0 0 344064 376832 409600
            (@QuadAP.Power.join 0 0 344064 360448 376832
              (@QuadAP.Power.chunk_sound 0 0 344064 16384 512 words0_0 spec0_0 c0_0_21)
              (@QuadAP.Power.chunk_sound 0 0 360448 16384 512 words0_0 spec0_0 c0_0_22))
            (@QuadAP.Power.join 0 0 376832 393216 409600
              (@QuadAP.Power.chunk_sound 0 0 376832 16384 512 words0_0 spec0_0 c0_0_23)
              (@QuadAP.Power.chunk_sound 0 0 393216 16384 512 words0_0 spec0_0 c0_0_24)))
          (@QuadAP.Power.join 0 0 409600 442368 475136
            (@QuadAP.Power.join 0 0 409600 425984 442368
              (@QuadAP.Power.chunk_sound 0 0 409600 16384 512 words0_0 spec0_0 c0_0_25)
              (@QuadAP.Power.chunk_sound 0 0 425984 16384 512 words0_0 spec0_0 c0_0_26))
            (@QuadAP.Power.join 0 0 442368 458752 475136
              (@QuadAP.Power.chunk_sound 0 0 442368 16384 512 words0_0 spec0_0 c0_0_27)
              (@QuadAP.Power.chunk_sound 0 0 458752 16384 512 words0_0 spec0_0 c0_0_28))))))
    (@QuadAP.Power.join 0 0 475136 704512 843616
      (@QuadAP.Power.join 0 0 475136 589824 704512
        (@QuadAP.Power.join 0 0 475136 524288 589824
          (@QuadAP.Power.join 0 0 475136 491520 524288
            (@QuadAP.Power.chunk_sound 0 0 475136 16384 512 words0_0 spec0_0 c0_0_29)
            (@QuadAP.Power.join 0 0 491520 507904 524288
              (@QuadAP.Power.chunk_sound 0 0 491520 16384 512 words0_0 spec0_0 c0_0_30)
              (@QuadAP.Power.chunk_sound 0 0 507904 16384 512 words0_0 spec0_0 c0_0_31)))
          (@QuadAP.Power.join 0 0 524288 557056 589824
            (@QuadAP.Power.join 0 0 524288 540672 557056
              (@QuadAP.Power.chunk_sound 0 0 524288 16384 512 words0_0 spec0_0 c0_0_32)
              (@QuadAP.Power.chunk_sound 0 0 540672 16384 512 words0_0 spec0_0 c0_0_33))
            (@QuadAP.Power.join 0 0 557056 573440 589824
              (@QuadAP.Power.chunk_sound 0 0 557056 16384 512 words0_0 spec0_0 c0_0_34)
              (@QuadAP.Power.chunk_sound 0 0 573440 16384 512 words0_0 spec0_0 c0_0_35))))
        (@QuadAP.Power.join 0 0 589824 638976 704512
          (@QuadAP.Power.join 0 0 589824 606208 638976
            (@QuadAP.Power.chunk_sound 0 0 589824 16384 512 words0_0 spec0_0 c0_0_36)
            (@QuadAP.Power.join 0 0 606208 622592 638976
              (@QuadAP.Power.chunk_sound 0 0 606208 16384 512 words0_0 spec0_0 c0_0_37)
              (@QuadAP.Power.chunk_sound 0 0 622592 16384 512 words0_0 spec0_0 c0_0_38)))
          (@QuadAP.Power.join 0 0 638976 671744 704512
            (@QuadAP.Power.join 0 0 638976 655360 671744
              (@QuadAP.Power.chunk_sound 0 0 638976 16384 512 words0_0 spec0_0 c0_0_39)
              (@QuadAP.Power.chunk_sound 0 0 655360 16384 512 words0_0 spec0_0 c0_0_40))
            (@QuadAP.Power.join 0 0 671744 688128 704512
              (@QuadAP.Power.chunk_sound 0 0 671744 16384 512 words0_0 spec0_0 c0_0_41)
              (@QuadAP.Power.chunk_sound 0 0 688128 16384 512 words0_0 spec0_0 c0_0_42)))))
      (@QuadAP.Power.join 0 0 704512 819200 843616
        (@QuadAP.Power.join 0 0 704512 753664 819200
          (@QuadAP.Power.join 0 0 704512 720896 753664
            (@QuadAP.Power.chunk_sound 0 0 704512 16384 512 words0_0 spec0_0 c0_0_43)
            (@QuadAP.Power.join 0 0 720896 737280 753664
              (@QuadAP.Power.chunk_sound 0 0 720896 16384 512 words0_0 spec0_0 c0_0_44)
              (@QuadAP.Power.chunk_sound 0 0 737280 16384 512 words0_0 spec0_0 c0_0_45)))
          (@QuadAP.Power.join 0 0 753664 786432 819200
            (@QuadAP.Power.join 0 0 753664 770048 786432
              (@QuadAP.Power.chunk_sound 0 0 753664 16384 512 words0_0 spec0_0 c0_0_46)
              (@QuadAP.Power.chunk_sound 0 0 770048 16384 512 words0_0 spec0_0 c0_0_47))
            (@QuadAP.Power.join 0 0 786432 802816 819200
              (@QuadAP.Power.chunk_sound 0 0 786432 16384 512 words0_0 spec0_0 c0_0_48)
              (@QuadAP.Power.chunk_sound 0 0 802816 16384 512 words0_0 spec0_0 c0_0_49))))
        (@QuadAP.Power.join 0 0 819200 842752 843616
          (@QuadAP.Power.join 0 0 819200 839680 842752
            (@QuadAP.Power.join 0 0 819200 835584 839680
              (@QuadAP.Power.chunk_sound 0 0 819200 16384 512 words0_0 spec0_0 c0_0_50)
              (@QuadAP.Power.chunk_sound 0 0 835584 4096 512 words0_0 spec0_0 c0_0_51))
            (@QuadAP.Power.join 0 0 839680 841728 842752
              (@QuadAP.Power.chunk_sound 0 0 839680 2048 512 words0_0 spec0_0 c0_0_52)
              (@QuadAP.Power.chunk_sound 0 0 841728 1024 512 words0_0 spec0_0 c0_0_53)))
          (@QuadAP.Power.join 0 0 842752 843520 843616
            (@QuadAP.Power.join 0 0 842752 843264 843520
              (@QuadAP.Power.chunk_sound 0 0 842752 512 512 words0_0 spec0_0 c0_0_54)
              (@QuadAP.Power.chunk_sound 0 0 843264 256 512 words0_0 spec0_0 c0_0_55))
            (@QuadAP.Power.join 0 0 843520 843584 843616
              (@QuadAP.Power.chunk_sound 0 0 843520 64 512 words0_0 spec0_0 c0_0_56)
              (@QuadAP.Power.chunk_sound 0 0 843584 32 512 words0_0 spec0_0 c0_0_57)))))))

end QuadAP.Power

namespace QuadAP.Power

private noncomputable def side0_0_1 : List (List (ℕ × ℕ)) :=
  [Block000.pairs1]

private noncomputable def side1_0_1 : List (List (ℕ × ℕ)) :=
  [Block001.pairs1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def words0_1_raw :
    {w : List (ℕ × ℕ) // w = reconstructFromPairs 1 0 side0_0_1 side1_0_1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def words0_1 : List (ℕ × ℕ) := words0_1_raw.1

theorem spec0_1 : WordsOK 0 1 words0_1 := by
  have hp0 : ∀ t ≤ 0, PairSoundAt 1 0 0 t (side0_0_1.getD t []) := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact Block000.sound1
  have hp1 : ∀ t ≤ 0, PairSoundAt 1 0 1 t (side1_0_1.getD t []) := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact Block001.sound1
  intro u hu m hm
  unfold words0_1
  rw [words0_1_raw.2]
  exact reconstructFromPairs_lane_eq 1 (by decide) (Ap2PowBanksAll.atom_logBin_supp 0 (by decide))
    (Ap2PowScalar4.scalar_bounds_all 0 (by decide)) hp0 hp1 hu hm

end QuadAP.Power

namespace QuadAP.Power

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_0 : checkChunk 0 1 0 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_1 : checkChunk 0 1 16384 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_2 : checkChunk 0 1 32768 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_3 : checkChunk 0 1 49152 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_4 : checkChunk 0 1 65536 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_5 : checkChunk 0 1 81920 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_6 : checkChunk 0 1 98304 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_7 : checkChunk 0 1 114688 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_8 : checkChunk 0 1 131072 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_9 : checkChunk 0 1 147456 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_10 : checkChunk 0 1 163840 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_11 : checkChunk 0 1 180224 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_12 : checkChunk 0 1 196608 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_13 : checkChunk 0 1 212992 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_14 : checkChunk 0 1 229376 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_15 : checkChunk 0 1 245760 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_16 : checkChunk 0 1 262144 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_17 : checkChunk 0 1 278528 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_18 : checkChunk 0 1 294912 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_19 : checkChunk 0 1 311296 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_20 : checkChunk 0 1 327680 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_21 : checkChunk 0 1 344064 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_22 : checkChunk 0 1 360448 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_23 : checkChunk 0 1 376832 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_24 : checkChunk 0 1 393216 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_25 : checkChunk 0 1 409600 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_26 : checkChunk 0 1 425984 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_27 : checkChunk 0 1 442368 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_28 : checkChunk 0 1 458752 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_29 : checkChunk 0 1 475136 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_30 : checkChunk 0 1 491520 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_31 : checkChunk 0 1 507904 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_32 : checkChunk 0 1 524288 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_33 : checkChunk 0 1 540672 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_34 : checkChunk 0 1 557056 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_35 : checkChunk 0 1 573440 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_36 : checkChunk 0 1 589824 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_37 : checkChunk 0 1 606208 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_38 : checkChunk 0 1 622592 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_39 : checkChunk 0 1 638976 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_40 : checkChunk 0 1 655360 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_41 : checkChunk 0 1 671744 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_42 : checkChunk 0 1 688128 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_43 : checkChunk 0 1 704512 16384 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_44 : checkChunk 0 1 720896 4096 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_45 : checkChunk 0 1 724992 2048 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_46 : checkChunk 0 1 727040 128 512 words0_1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem c0_1_47 : checkChunk 0 1 727168 64 512 words0_1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem span0_1 : WalkSpan 0 1 0 727232 :=
  (@QuadAP.Power.join 0 1 0 393216 727232
    (@QuadAP.Power.join 0 1 0 196608 393216
      (@QuadAP.Power.join 0 1 0 98304 196608
        (@QuadAP.Power.join 0 1 0 49152 98304
          (@QuadAP.Power.join 0 1 0 16384 49152
            (@QuadAP.Power.chunk_sound 0 1 0 16384 512 words0_1 spec0_1 c0_1_0)
            (@QuadAP.Power.join 0 1 16384 32768 49152
              (@QuadAP.Power.chunk_sound 0 1 16384 16384 512 words0_1 spec0_1 c0_1_1)
              (@QuadAP.Power.chunk_sound 0 1 32768 16384 512 words0_1 spec0_1 c0_1_2)))
          (@QuadAP.Power.join 0 1 49152 65536 98304
            (@QuadAP.Power.chunk_sound 0 1 49152 16384 512 words0_1 spec0_1 c0_1_3)
            (@QuadAP.Power.join 0 1 65536 81920 98304
              (@QuadAP.Power.chunk_sound 0 1 65536 16384 512 words0_1 spec0_1 c0_1_4)
              (@QuadAP.Power.chunk_sound 0 1 81920 16384 512 words0_1 spec0_1 c0_1_5))))
        (@QuadAP.Power.join 0 1 98304 147456 196608
          (@QuadAP.Power.join 0 1 98304 114688 147456
            (@QuadAP.Power.chunk_sound 0 1 98304 16384 512 words0_1 spec0_1 c0_1_6)
            (@QuadAP.Power.join 0 1 114688 131072 147456
              (@QuadAP.Power.chunk_sound 0 1 114688 16384 512 words0_1 spec0_1 c0_1_7)
              (@QuadAP.Power.chunk_sound 0 1 131072 16384 512 words0_1 spec0_1 c0_1_8)))
          (@QuadAP.Power.join 0 1 147456 163840 196608
            (@QuadAP.Power.chunk_sound 0 1 147456 16384 512 words0_1 spec0_1 c0_1_9)
            (@QuadAP.Power.join 0 1 163840 180224 196608
              (@QuadAP.Power.chunk_sound 0 1 163840 16384 512 words0_1 spec0_1 c0_1_10)
              (@QuadAP.Power.chunk_sound 0 1 180224 16384 512 words0_1 spec0_1 c0_1_11)))))
      (@QuadAP.Power.join 0 1 196608 294912 393216
        (@QuadAP.Power.join 0 1 196608 245760 294912
          (@QuadAP.Power.join 0 1 196608 212992 245760
            (@QuadAP.Power.chunk_sound 0 1 196608 16384 512 words0_1 spec0_1 c0_1_12)
            (@QuadAP.Power.join 0 1 212992 229376 245760
              (@QuadAP.Power.chunk_sound 0 1 212992 16384 512 words0_1 spec0_1 c0_1_13)
              (@QuadAP.Power.chunk_sound 0 1 229376 16384 512 words0_1 spec0_1 c0_1_14)))
          (@QuadAP.Power.join 0 1 245760 262144 294912
            (@QuadAP.Power.chunk_sound 0 1 245760 16384 512 words0_1 spec0_1 c0_1_15)
            (@QuadAP.Power.join 0 1 262144 278528 294912
              (@QuadAP.Power.chunk_sound 0 1 262144 16384 512 words0_1 spec0_1 c0_1_16)
              (@QuadAP.Power.chunk_sound 0 1 278528 16384 512 words0_1 spec0_1 c0_1_17))))
        (@QuadAP.Power.join 0 1 294912 344064 393216
          (@QuadAP.Power.join 0 1 294912 311296 344064
            (@QuadAP.Power.chunk_sound 0 1 294912 16384 512 words0_1 spec0_1 c0_1_18)
            (@QuadAP.Power.join 0 1 311296 327680 344064
              (@QuadAP.Power.chunk_sound 0 1 311296 16384 512 words0_1 spec0_1 c0_1_19)
              (@QuadAP.Power.chunk_sound 0 1 327680 16384 512 words0_1 spec0_1 c0_1_20)))
          (@QuadAP.Power.join 0 1 344064 360448 393216
            (@QuadAP.Power.chunk_sound 0 1 344064 16384 512 words0_1 spec0_1 c0_1_21)
            (@QuadAP.Power.join 0 1 360448 376832 393216
              (@QuadAP.Power.chunk_sound 0 1 360448 16384 512 words0_1 spec0_1 c0_1_22)
              (@QuadAP.Power.chunk_sound 0 1 376832 16384 512 words0_1 spec0_1 c0_1_23))))))
    (@QuadAP.Power.join 0 1 393216 589824 727232
      (@QuadAP.Power.join 0 1 393216 491520 589824
        (@QuadAP.Power.join 0 1 393216 442368 491520
          (@QuadAP.Power.join 0 1 393216 409600 442368
            (@QuadAP.Power.chunk_sound 0 1 393216 16384 512 words0_1 spec0_1 c0_1_24)
            (@QuadAP.Power.join 0 1 409600 425984 442368
              (@QuadAP.Power.chunk_sound 0 1 409600 16384 512 words0_1 spec0_1 c0_1_25)
              (@QuadAP.Power.chunk_sound 0 1 425984 16384 512 words0_1 spec0_1 c0_1_26)))
          (@QuadAP.Power.join 0 1 442368 458752 491520
            (@QuadAP.Power.chunk_sound 0 1 442368 16384 512 words0_1 spec0_1 c0_1_27)
            (@QuadAP.Power.join 0 1 458752 475136 491520
              (@QuadAP.Power.chunk_sound 0 1 458752 16384 512 words0_1 spec0_1 c0_1_28)
              (@QuadAP.Power.chunk_sound 0 1 475136 16384 512 words0_1 spec0_1 c0_1_29))))
        (@QuadAP.Power.join 0 1 491520 540672 589824
          (@QuadAP.Power.join 0 1 491520 507904 540672
            (@QuadAP.Power.chunk_sound 0 1 491520 16384 512 words0_1 spec0_1 c0_1_30)
            (@QuadAP.Power.join 0 1 507904 524288 540672
              (@QuadAP.Power.chunk_sound 0 1 507904 16384 512 words0_1 spec0_1 c0_1_31)
              (@QuadAP.Power.chunk_sound 0 1 524288 16384 512 words0_1 spec0_1 c0_1_32)))
          (@QuadAP.Power.join 0 1 540672 557056 589824
            (@QuadAP.Power.chunk_sound 0 1 540672 16384 512 words0_1 spec0_1 c0_1_33)
            (@QuadAP.Power.join 0 1 557056 573440 589824
              (@QuadAP.Power.chunk_sound 0 1 557056 16384 512 words0_1 spec0_1 c0_1_34)
              (@QuadAP.Power.chunk_sound 0 1 573440 16384 512 words0_1 spec0_1 c0_1_35)))))
      (@QuadAP.Power.join 0 1 589824 688128 727232
        (@QuadAP.Power.join 0 1 589824 638976 688128
          (@QuadAP.Power.join 0 1 589824 606208 638976
            (@QuadAP.Power.chunk_sound 0 1 589824 16384 512 words0_1 spec0_1 c0_1_36)
            (@QuadAP.Power.join 0 1 606208 622592 638976
              (@QuadAP.Power.chunk_sound 0 1 606208 16384 512 words0_1 spec0_1 c0_1_37)
              (@QuadAP.Power.chunk_sound 0 1 622592 16384 512 words0_1 spec0_1 c0_1_38)))
          (@QuadAP.Power.join 0 1 638976 655360 688128
            (@QuadAP.Power.chunk_sound 0 1 638976 16384 512 words0_1 spec0_1 c0_1_39)
            (@QuadAP.Power.join 0 1 655360 671744 688128
              (@QuadAP.Power.chunk_sound 0 1 655360 16384 512 words0_1 spec0_1 c0_1_40)
              (@QuadAP.Power.chunk_sound 0 1 671744 16384 512 words0_1 spec0_1 c0_1_41))))
        (@QuadAP.Power.join 0 1 688128 724992 727232
          (@QuadAP.Power.join 0 1 688128 704512 724992
            (@QuadAP.Power.chunk_sound 0 1 688128 16384 512 words0_1 spec0_1 c0_1_42)
            (@QuadAP.Power.join 0 1 704512 720896 724992
              (@QuadAP.Power.chunk_sound 0 1 704512 16384 512 words0_1 spec0_1 c0_1_43)
              (@QuadAP.Power.chunk_sound 0 1 720896 4096 512 words0_1 spec0_1 c0_1_44)))
          (@QuadAP.Power.join 0 1 724992 727040 727232
            (@QuadAP.Power.chunk_sound 0 1 724992 2048 512 words0_1 spec0_1 c0_1_45)
            (@QuadAP.Power.join 0 1 727040 727168 727232
              (@QuadAP.Power.chunk_sound 0 1 727040 128 512 words0_1 spec0_1 c0_1_46)
              (@QuadAP.Power.chunk_sound 0 1 727168 64 512 words0_1 spec0_1 c0_1_47)))))))

end QuadAP.Power

namespace QuadAP.Power

theorem result0 : PowResult 4 :=
  full (k := 0) (by decide) span0_0 span0_1

end QuadAP.Power
