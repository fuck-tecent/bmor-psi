import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The entries store counts of sifted points at run boundaries.
Each run checks its final count and both inequalities at every 64th position.
-/

namespace QuadAP.Words

def plan96 : Plan :=
  ⟨[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3669177139200,
    21656702785791, 35, 1,
    0x3cf078c00000000000000000000000003cf07830000000003cf079300000000000000000000000003cf07900000000003cf07a800000000000000000000000003cf07790000000003cf078500000000000000000000000003cf07820000000003cf079900000000000000000000000003cf079f0000000003cf079f00000000000000000000000003cf07910000000003cf079200000000000000000000000003cf07930000000003cf078a00000000000000000000000003cf07970000000003cf079900000000000000000000000003cf079d0000000003cf078600000000000000000000000003cf078a0000000003cf077400000000000000000000000003cf07970000000003cf078300000000000000000000000003cf07910000000003cf078300000000000000000000000003cf07750000000003cf078a00000000000000000000000003cf078e0000000003cf077a00000000000000000000000003cf07870000000003cf078e00000000000000000000000003cf078100000000⟩

private def b96r0 : PLift (Batch plan96 96 0 2) := ⟨by decide +kernel⟩
private def b96r1 : PLift (Batch plan96 96 2 4) := ⟨by decide +kernel⟩
private def b96r2 : PLift (Batch plan96 96 6 2) := ⟨by decide +kernel⟩
private def b96r3 : PLift (Batch plan96 96 8 4) := ⟨by decide +kernel⟩
private def b96r4 : PLift (Batch plan96 96 12 2) := ⟨by decide +kernel⟩
private def b96r5 : PLift (Batch plan96 96 14 4) := ⟨by decide +kernel⟩
private def b96r6 : PLift (Batch plan96 96 18 2) := ⟨by decide +kernel⟩
private def b96r7 : PLift (Batch plan96 96 20 4) := ⟨by decide +kernel⟩
private def b96r8 : PLift (Batch plan96 96 24 2) := ⟨by decide +kernel⟩
private def b96r9 : PLift (Batch plan96 96 26 4) := ⟨by decide +kernel⟩
private def b96r10 : PLift (Batch plan96 96 30 2) := ⟨by decide +kernel⟩
private def b96r11 : PLift (Batch plan96 96 32 4) := ⟨by decide +kernel⟩
private def b96r12 : PLift (Batch plan96 96 36 2) := ⟨by decide +kernel⟩
private def b96r13 : PLift (Batch plan96 96 38 4) := ⟨by decide +kernel⟩
private def b96r14 : PLift (Batch plan96 96 42 2) := ⟨by decide +kernel⟩
private def b96r15 : PLift (Batch plan96 96 44 4) := ⟨by decide +kernel⟩
private def b96r16 : PLift (Batch plan96 96 48 2) := ⟨by decide +kernel⟩
private def b96r17 : PLift (Batch plan96 96 50 4) := ⟨by decide +kernel⟩
private def b96r18 : PLift (Batch plan96 96 54 2) := ⟨by decide +kernel⟩
private def b96r19 : PLift (Batch plan96 96 56 4) := ⟨by decide +kernel⟩
private def b96r20 : PLift (Batch plan96 96 60 2) := ⟨by decide +kernel⟩
private def b96r21 : PLift (Batch plan96 96 62 4) := ⟨by decide +kernel⟩
private def b96r22 : PLift (Batch plan96 96 66 2) := ⟨by decide +kernel⟩
private def b96r23 : PLift (Batch plan96 96 68 4) := ⟨by decide +kernel⟩
private def b96r24 : PLift (Batch plan96 96 72 2) := ⟨by decide +kernel⟩
private def b96r25 : PLift (Batch plan96 96 74 4) := ⟨by decide +kernel⟩
private def b96r26 : PLift (Batch plan96 96 78 2) := ⟨by decide +kernel⟩
private def b96r27 : PLift (Batch plan96 96 80 4) := ⟨by decide +kernel⟩
private def b96r28 : PLift (Batch plan96 96 84 2) := ⟨by decide +kernel⟩
private def b96r29 : PLift (Batch plan96 96 86 4) := ⟨by decide +kernel⟩
private def b96r30 : PLift (Batch plan96 96 90 2) := ⟨by decide +kernel⟩
private def b96r31 : PLift (Batch plan96 96 92 4) := ⟨by decide +kernel⟩

theorem cert96 : Batch plan96 96 0 (96*plan96.runs) := by
  have h := (join (join (join (join (join b96r0.down b96r1.down) (join b96r2.down b96r3.down))
     (join (join b96r4.down b96r5.down) (join b96r6.down b96r7.down)))
    (join (join (join b96r8.down b96r9.down) (join b96r10.down b96r11.down))
     (join (join b96r12.down b96r13.down) (join b96r14.down b96r15.down))))
   (join (join (join (join b96r16.down b96r17.down) (join b96r18.down b96r19.down))
     (join (join b96r20.down b96r21.down) (join b96r22.down b96r23.down)))
    (join (join (join b96r24.down b96r25.down) (join b96r26.down b96r27.down))
     (join (join b96r28.down b96r29.down) (join b96r30.down b96r31.down)))))
  exact h

def plan100 : Plan :=
  ⟨[3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3057647616000,
    5780755007017, 34, 1,
    0x3154f4b0000000003154f5000000000000000000000000003154f460000000003154f3a0000000003154f3b0000000003154f3f00000000000000000000000003154f320000000003154f3c0000000003154f2b0000000003154f3800000000000000000000000003154f440000000003154f4d0000000003154f500000000003154f3400000000000000000000000003154f320000000003154f460000000003154f470000000003154f3c00000000000000000000000003154f2d0000000003154f400000000003154f3a0000000003154f3c00000000000000000000000003154f4b0000000003154f480000000003154f460000000003154f4500000000000000000000000003154f440000000003154f410000000003154f3d0000000003154f4400000000000000000000000003154f420000000003154f3e0000000003154f3d0000000003154f3c00000000000000000000000003154f410000000003154f3b0000000003154f3c0000000003154f5700000000000000000000000003154f480000000003154f4200000000⟩

private def b100r0 : PLift (Batch plan100 100 0 2) := ⟨by decide +kernel⟩
private def b100r1 : PLift (Batch plan100 100 2 2) := ⟨by decide +kernel⟩
private def b100r2 : PLift (Batch plan100 100 4 4) := ⟨by decide +kernel⟩
private def b100r3 : PLift (Batch plan100 100 8 2) := ⟨by decide +kernel⟩
private def b100r4 : PLift (Batch plan100 100 10 2) := ⟨by decide +kernel⟩
private def b100r5 : PLift (Batch plan100 100 12 2) := ⟨by decide +kernel⟩
private def b100r6 : PLift (Batch plan100 100 14 4) := ⟨by decide +kernel⟩
private def b100r7 : PLift (Batch plan100 100 18 2) := ⟨by decide +kernel⟩
private def b100r8 : PLift (Batch plan100 100 20 2) := ⟨by decide +kernel⟩
private def b100r9 : PLift (Batch plan100 100 22 2) := ⟨by decide +kernel⟩
private def b100r10 : PLift (Batch plan100 100 24 4) := ⟨by decide +kernel⟩
private def b100r11 : PLift (Batch plan100 100 28 2) := ⟨by decide +kernel⟩
private def b100r12 : PLift (Batch plan100 100 30 2) := ⟨by decide +kernel⟩
private def b100r13 : PLift (Batch plan100 100 32 2) := ⟨by decide +kernel⟩
private def b100r14 : PLift (Batch plan100 100 34 4) := ⟨by decide +kernel⟩
private def b100r15 : PLift (Batch plan100 100 38 2) := ⟨by decide +kernel⟩
private def b100r16 : PLift (Batch plan100 100 40 2) := ⟨by decide +kernel⟩
private def b100r17 : PLift (Batch plan100 100 42 2) := ⟨by decide +kernel⟩
private def b100r18 : PLift (Batch plan100 100 44 4) := ⟨by decide +kernel⟩
private def b100r19 : PLift (Batch plan100 100 48 2) := ⟨by decide +kernel⟩
private def b100r20 : PLift (Batch plan100 100 50 2) := ⟨by decide +kernel⟩
private def b100r21 : PLift (Batch plan100 100 52 2) := ⟨by decide +kernel⟩
private def b100r22 : PLift (Batch plan100 100 54 4) := ⟨by decide +kernel⟩
private def b100r23 : PLift (Batch plan100 100 58 2) := ⟨by decide +kernel⟩
private def b100r24 : PLift (Batch plan100 100 60 2) := ⟨by decide +kernel⟩
private def b100r25 : PLift (Batch plan100 100 62 2) := ⟨by decide +kernel⟩
private def b100r26 : PLift (Batch plan100 100 64 4) := ⟨by decide +kernel⟩
private def b100r27 : PLift (Batch plan100 100 68 2) := ⟨by decide +kernel⟩
private def b100r28 : PLift (Batch plan100 100 70 2) := ⟨by decide +kernel⟩
private def b100r29 : PLift (Batch plan100 100 72 2) := ⟨by decide +kernel⟩
private def b100r30 : PLift (Batch plan100 100 74 4) := ⟨by decide +kernel⟩
private def b100r31 : PLift (Batch plan100 100 78 2) := ⟨by decide +kernel⟩
private def b100r32 : PLift (Batch plan100 100 80 2) := ⟨by decide +kernel⟩
private def b100r33 : PLift (Batch plan100 100 82 2) := ⟨by decide +kernel⟩
private def b100r34 : PLift (Batch plan100 100 84 4) := ⟨by decide +kernel⟩
private def b100r35 : PLift (Batch plan100 100 88 2) := ⟨by decide +kernel⟩
private def b100r36 : PLift (Batch plan100 100 90 2) := ⟨by decide +kernel⟩
private def b100r37 : PLift (Batch plan100 100 92 2) := ⟨by decide +kernel⟩
private def b100r38 : PLift (Batch plan100 100 94 4) := ⟨by decide +kernel⟩
private def b100r39 : PLift (Batch plan100 100 98 2) := ⟨by decide +kernel⟩

theorem cert100 : Batch plan100 100 0 (100*plan100.runs) := by
  have h := (join (join (join (join (join b100r0.down b100r1.down)
      (join b100r2.down (join b100r3.down b100r4.down)))
     (join (join b100r5.down b100r6.down)
      (join b100r7.down (join b100r8.down b100r9.down))))
    (join (join (join b100r10.down b100r11.down)
      (join b100r12.down (join b100r13.down b100r14.down)))
     (join (join b100r15.down b100r16.down)
      (join b100r17.down (join b100r18.down b100r19.down)))))
   (join (join (join (join b100r20.down b100r21.down)
      (join b100r22.down (join b100r23.down b100r24.down)))
     (join (join b100r25.down b100r26.down)
      (join b100r27.down (join b100r28.down b100r29.down))))
    (join (join (join b100r30.down b100r31.down)
      (join b100r32.down (join b100r33.down b100r34.down)))
     (join (join b100r35.down b100r36.down)
      (join b100r37.down (join b100r38.down b100r39.down))))))
  exact h

def plan104 : Plan :=
  ⟨[3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41], 10131543907, 203843174400,
    3488076246059, 32, 1,
    0x283d437000000000283d439000000000283d42a000000000283d42f000000000283d443000000000283d4360000000000000000000000000283d437000000000283d437000000000283d43b000000000283d434000000000283d448000000000283d43c000000000283d42f000000000283d43c000000000283d435000000000283d43d000000000283d42b000000000283d4400000000000000000000000000283d42e000000000283d447000000000283d444000000000283d445000000000283d431000000000283d438000000000283d439000000000283d436000000000283d43b000000000283d435000000000283d432000000000283d4310000000000000000000000000283d448000000000283d438000000000283d42f000000000283d444000000000283d42c000000000283d42f000000000283d444000000000283d436000000000283d442000000000283d43e000000000283d442000000000283d4350000000000000000000000000283d439000000000283d433000000000283d43d000000000283d432000000000283d444000000000283d43400000000⟩

private def b104r0 : PLift (Batch plan104 104 0 2) := ⟨by decide +kernel⟩
private def b104r1 : PLift (Batch plan104 104 2 2) := ⟨by decide +kernel⟩
private def b104r2 : PLift (Batch plan104 104 4 2) := ⟨by decide +kernel⟩
private def b104r3 : PLift (Batch plan104 104 6 2) := ⟨by decide +kernel⟩
private def b104r4 : PLift (Batch plan104 104 8 2) := ⟨by decide +kernel⟩
private def b104r5 : PLift (Batch plan104 104 10 2) := ⟨by decide +kernel⟩
private def b104r6 : PLift (Batch plan104 104 12 4) := ⟨by decide +kernel⟩
private def b104r7 : PLift (Batch plan104 104 16 2) := ⟨by decide +kernel⟩
private def b104r8 : PLift (Batch plan104 104 18 2) := ⟨by decide +kernel⟩
private def b104r9 : PLift (Batch plan104 104 20 2) := ⟨by decide +kernel⟩
private def b104r10 : PLift (Batch plan104 104 22 2) := ⟨by decide +kernel⟩
private def b104r11 : PLift (Batch plan104 104 24 2) := ⟨by decide +kernel⟩
private def b104r12 : PLift (Batch plan104 104 26 2) := ⟨by decide +kernel⟩
private def b104r13 : PLift (Batch plan104 104 28 2) := ⟨by decide +kernel⟩
private def b104r14 : PLift (Batch plan104 104 30 2) := ⟨by decide +kernel⟩
private def b104r15 : PLift (Batch plan104 104 32 2) := ⟨by decide +kernel⟩
private def b104r16 : PLift (Batch plan104 104 34 2) := ⟨by decide +kernel⟩
private def b104r17 : PLift (Batch plan104 104 36 2) := ⟨by decide +kernel⟩
private def b104r18 : PLift (Batch plan104 104 38 4) := ⟨by decide +kernel⟩
private def b104r19 : PLift (Batch plan104 104 42 2) := ⟨by decide +kernel⟩
private def b104r20 : PLift (Batch plan104 104 44 2) := ⟨by decide +kernel⟩
private def b104r21 : PLift (Batch plan104 104 46 2) := ⟨by decide +kernel⟩
private def b104r22 : PLift (Batch plan104 104 48 2) := ⟨by decide +kernel⟩
private def b104r23 : PLift (Batch plan104 104 50 2) := ⟨by decide +kernel⟩
private def b104r24 : PLift (Batch plan104 104 52 2) := ⟨by decide +kernel⟩
private def b104r25 : PLift (Batch plan104 104 54 2) := ⟨by decide +kernel⟩
private def b104r26 : PLift (Batch plan104 104 56 2) := ⟨by decide +kernel⟩
private def b104r27 : PLift (Batch plan104 104 58 2) := ⟨by decide +kernel⟩
private def b104r28 : PLift (Batch plan104 104 60 2) := ⟨by decide +kernel⟩
private def b104r29 : PLift (Batch plan104 104 62 2) := ⟨by decide +kernel⟩
private def b104r30 : PLift (Batch plan104 104 64 4) := ⟨by decide +kernel⟩
private def b104r31 : PLift (Batch plan104 104 68 2) := ⟨by decide +kernel⟩
private def b104r32 : PLift (Batch plan104 104 70 2) := ⟨by decide +kernel⟩
private def b104r33 : PLift (Batch plan104 104 72 2) := ⟨by decide +kernel⟩
private def b104r34 : PLift (Batch plan104 104 74 2) := ⟨by decide +kernel⟩
private def b104r35 : PLift (Batch plan104 104 76 2) := ⟨by decide +kernel⟩
private def b104r36 : PLift (Batch plan104 104 78 2) := ⟨by decide +kernel⟩
private def b104r37 : PLift (Batch plan104 104 80 2) := ⟨by decide +kernel⟩
private def b104r38 : PLift (Batch plan104 104 82 2) := ⟨by decide +kernel⟩
private def b104r39 : PLift (Batch plan104 104 84 2) := ⟨by decide +kernel⟩
private def b104r40 : PLift (Batch plan104 104 86 2) := ⟨by decide +kernel⟩
private def b104r41 : PLift (Batch plan104 104 88 2) := ⟨by decide +kernel⟩
private def b104r42 : PLift (Batch plan104 104 90 4) := ⟨by decide +kernel⟩
private def b104r43 : PLift (Batch plan104 104 94 2) := ⟨by decide +kernel⟩
private def b104r44 : PLift (Batch plan104 104 96 2) := ⟨by decide +kernel⟩
private def b104r45 : PLift (Batch plan104 104 98 2) := ⟨by decide +kernel⟩
private def b104r46 : PLift (Batch plan104 104 100 2) := ⟨by decide +kernel⟩
private def b104r47 : PLift (Batch plan104 104 102 2) := ⟨by decide +kernel⟩

theorem cert104 : Batch plan104 104 0 (104*plan104.runs) := by
  have h := (join (join (join (join (join b104r0.down (join b104r1.down b104r2.down))
      (join b104r3.down (join b104r4.down b104r5.down)))
     (join (join b104r6.down (join b104r7.down b104r8.down))
      (join b104r9.down (join b104r10.down b104r11.down))))
    (join (join (join b104r12.down (join b104r13.down b104r14.down))
      (join b104r15.down (join b104r16.down b104r17.down)))
     (join (join b104r18.down (join b104r19.down b104r20.down))
      (join b104r21.down (join b104r22.down b104r23.down)))))
   (join (join (join (join b104r24.down (join b104r25.down b104r26.down))
      (join b104r27.down (join b104r28.down b104r29.down)))
     (join (join b104r30.down (join b104r31.down b104r32.down))
      (join b104r33.down (join b104r34.down b104r35.down))))
    (join (join (join b104r36.down (join b104r37.down b104r38.down))
      (join b104r39.down (join b104r40.down b104r41.down)))
     (join (join b104r42.down (join b104r43.down b104r44.down))
      (join b104r45.down (join b104r46.down b104r47.down))))))
  exact h

end QuadAP.Words
