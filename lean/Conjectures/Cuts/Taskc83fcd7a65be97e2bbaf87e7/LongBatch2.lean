import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The entries store counts of sifted points at run boundaries.
Each run checks its final count and both inequalities at every 64th position.
-/

namespace QuadAP.Words

def plan28 : Plan :=
  ⟨[3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 2853804441600,
    776148631447, 40, 3,
    0xa28142506c562bc0362b1610000000000000000000000000a28142406c562b80362b15a0000000000000000000000000a28142206c562bf0362b1590000000000000000000000000000000000000000000000000000000000000000000000000a28142c06c562b90362b1560000000000000000000000000a28143006c562c60362b15e0000000000000000000000000a28141506c562c00362b15e0000000000000000000000000a28141c06c562ca0362b15e0000000000000000000000000a28142406c562c30362b1730000000000000000000000000a28141b06c562c40362b15f0000000000000000000000000000000000000000000000000000000000000000000000000a28141706c562c10362b1690000000000000000000000000a28141b06c562cc0362b1670000000000000000000000000a28142406c562c00362b160000000000000000000000000⟩

private def b28r0 : PLift (Batch plan28 28 0 4) := ⟨by decide +kernel⟩
private def b28r1 : PLift (Batch plan28 28 4 1) := ⟨by decide +kernel⟩
private def b28r2 : PLift (Batch plan28 28 5 1) := ⟨by decide +kernel⟩
private def b28r3 : PLift (Batch plan28 28 6 4) := ⟨by decide +kernel⟩
private def b28r4 : PLift (Batch plan28 28 10 1) := ⟨by decide +kernel⟩
private def b28r5 : PLift (Batch plan28 28 11 1) := ⟨by decide +kernel⟩
private def b28r6 : PLift (Batch plan28 28 12 4) := ⟨by decide +kernel⟩
private def b28r7 : PLift (Batch plan28 28 16 1) := ⟨by decide +kernel⟩
private def b28r8 : PLift (Batch plan28 28 17 1) := ⟨by decide +kernel⟩
private def b28r9 : PLift (Batch plan28 28 18 10) := ⟨by decide +kernel⟩
private def b28r10 : PLift (Batch plan28 28 28 1) := ⟨by decide +kernel⟩
private def b28r11 : PLift (Batch plan28 28 29 1) := ⟨by decide +kernel⟩
private def b28r12 : PLift (Batch plan28 28 30 4) := ⟨by decide +kernel⟩
private def b28r13 : PLift (Batch plan28 28 34 1) := ⟨by decide +kernel⟩
private def b28r14 : PLift (Batch plan28 28 35 1) := ⟨by decide +kernel⟩
private def b28r15 : PLift (Batch plan28 28 36 4) := ⟨by decide +kernel⟩
private def b28r16 : PLift (Batch plan28 28 40 1) := ⟨by decide +kernel⟩
private def b28r17 : PLift (Batch plan28 28 41 1) := ⟨by decide +kernel⟩
private def b28r18 : PLift (Batch plan28 28 42 4) := ⟨by decide +kernel⟩
private def b28r19 : PLift (Batch plan28 28 46 1) := ⟨by decide +kernel⟩
private def b28r20 : PLift (Batch plan28 28 47 1) := ⟨by decide +kernel⟩
private def b28r21 : PLift (Batch plan28 28 48 4) := ⟨by decide +kernel⟩
private def b28r22 : PLift (Batch plan28 28 52 1) := ⟨by decide +kernel⟩
private def b28r23 : PLift (Batch plan28 28 53 1) := ⟨by decide +kernel⟩
private def b28r24 : PLift (Batch plan28 28 54 4) := ⟨by decide +kernel⟩
private def b28r25 : PLift (Batch plan28 28 58 1) := ⟨by decide +kernel⟩
private def b28r26 : PLift (Batch plan28 28 59 1) := ⟨by decide +kernel⟩
private def b28r27 : PLift (Batch plan28 28 60 10) := ⟨by decide +kernel⟩
private def b28r28 : PLift (Batch plan28 28 70 1) := ⟨by decide +kernel⟩
private def b28r29 : PLift (Batch plan28 28 71 1) := ⟨by decide +kernel⟩
private def b28r30 : PLift (Batch plan28 28 72 4) := ⟨by decide +kernel⟩
private def b28r31 : PLift (Batch plan28 28 76 1) := ⟨by decide +kernel⟩
private def b28r32 : PLift (Batch plan28 28 77 1) := ⟨by decide +kernel⟩
private def b28r33 : PLift (Batch plan28 28 78 4) := ⟨by decide +kernel⟩
private def b28r34 : PLift (Batch plan28 28 82 1) := ⟨by decide +kernel⟩
private def b28r35 : PLift (Batch plan28 28 83 1) := ⟨by decide +kernel⟩

theorem cert28 : Batch plan28 28 0 (28*plan28.runs) := by
  have h := (join (join (join (join (join b28r0.down b28r1.down) (join b28r2.down b28r3.down))
     (join (join b28r4.down b28r5.down)
      (join b28r6.down (join b28r7.down b28r8.down))))
    (join (join (join b28r9.down b28r10.down) (join b28r11.down b28r12.down))
     (join (join b28r13.down b28r14.down)
      (join b28r15.down (join b28r16.down b28r17.down)))))
   (join (join (join (join b28r18.down b28r19.down) (join b28r20.down b28r21.down))
     (join (join b28r22.down b28r23.down)
      (join b28r24.down (join b28r25.down b28r26.down))))
    (join (join (join b28r27.down b28r28.down) (join b28r29.down b28r30.down))
     (join (join b28r31.down b28r32.down)
      (join b28r33.down (join b28r34.down b28r35.down))))))
  exact h

def plan36 : Plan :=
  ⟨[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3669177139200,
    7042830174241, 47, 2,
    0xa3aa693051d53550000000000000000000000000000000000000000000000000a3aa67c051d533b00000000000000000a3aa68a051d53430000000000000000000000000000000000000000000000000a3aa68d051d535300000000000000000a3aa676051d53310000000000000000000000000000000000000000000000000a3aa68d051d534800000000000000000a3aa689051d533b0000000000000000000000000000000000000000000000000a3aa693051d534b00000000000000000a3aa6a5051d53570000000000000000000000000000000000000000000000000a3aa69b051d534800000000000000000a3aa6a5051d535c0000000000000000000000000000000000000000000000000a3aa68b051d533e0000000000000000⟩

private def b36r0 : PLift (Batch plan36 36 0 3) := ⟨by decide +kernel⟩
private def b36r1 : PLift (Batch plan36 36 3 1) := ⟨by decide +kernel⟩
private def b36r2 : PLift (Batch plan36 36 4 7) := ⟨by decide +kernel⟩
private def b36r3 : PLift (Batch plan36 36 11 1) := ⟨by decide +kernel⟩
private def b36r4 : PLift (Batch plan36 36 12 3) := ⟨by decide +kernel⟩
private def b36r5 : PLift (Batch plan36 36 15 1) := ⟨by decide +kernel⟩
private def b36r6 : PLift (Batch plan36 36 16 7) := ⟨by decide +kernel⟩
private def b36r7 : PLift (Batch plan36 36 23 1) := ⟨by decide +kernel⟩
private def b36r8 : PLift (Batch plan36 36 24 3) := ⟨by decide +kernel⟩
private def b36r9 : PLift (Batch plan36 36 27 1) := ⟨by decide +kernel⟩
private def b36r10 : PLift (Batch plan36 36 28 7) := ⟨by decide +kernel⟩
private def b36r11 : PLift (Batch plan36 36 35 1) := ⟨by decide +kernel⟩
private def b36r12 : PLift (Batch plan36 36 36 3) := ⟨by decide +kernel⟩
private def b36r13 : PLift (Batch plan36 36 39 1) := ⟨by decide +kernel⟩
private def b36r14 : PLift (Batch plan36 36 40 7) := ⟨by decide +kernel⟩
private def b36r15 : PLift (Batch plan36 36 47 1) := ⟨by decide +kernel⟩
private def b36r16 : PLift (Batch plan36 36 48 3) := ⟨by decide +kernel⟩
private def b36r17 : PLift (Batch plan36 36 51 1) := ⟨by decide +kernel⟩
private def b36r18 : PLift (Batch plan36 36 52 7) := ⟨by decide +kernel⟩
private def b36r19 : PLift (Batch plan36 36 59 1) := ⟨by decide +kernel⟩
private def b36r20 : PLift (Batch plan36 36 60 3) := ⟨by decide +kernel⟩
private def b36r21 : PLift (Batch plan36 36 63 1) := ⟨by decide +kernel⟩
private def b36r22 : PLift (Batch plan36 36 64 7) := ⟨by decide +kernel⟩
private def b36r23 : PLift (Batch plan36 36 71 1) := ⟨by decide +kernel⟩

theorem cert36 : Batch plan36 36 0 (36*plan36.runs) := by
  have h := (join (join (join (join b36r0.down (join b36r1.down b36r2.down))
     (join b36r3.down (join b36r4.down b36r5.down)))
    (join (join b36r6.down (join b36r7.down b36r8.down))
     (join b36r9.down (join b36r10.down b36r11.down))))
   (join (join (join b36r12.down (join b36r13.down b36r14.down))
     (join b36r15.down (join b36r16.down b36r17.down)))
    (join (join b36r18.down (join b36r19.down b36r20.down))
     (join b36r21.down (join b36r22.down b36r23.down)))))
  exact h

def plan40 : Plan :=
  ⟨[3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3057647616000,
    29664400693903, 42, 2,
    0x79e0f2603cf07910000000000000000079e0f0803cf078c000000000000000000000000000000000000000000000000079e0f1c03cf07930000000000000000079e0f0803cf07960000000000000000079e0f1b03cf078e0000000000000000079e0f0e03cf0775000000000000000000000000000000000000000000000000079e0f1903cf07860000000000000000079e0f2203cf07910000000000000000079e0f0403cf07840000000000000000079e0f2803cf07a3000000000000000000000000000000000000000000000000079e0f1403cf07840000000000000000079e0f2b03cf07920000000000000000079e0f1f03cf07850000000000000000079e0f2403cf078f000000000000000000000000000000000000000000000000079e0f1f03cf07960000000000000000079e0f0a03cf07760000000000000000⟩

private def b40r0 : PLift (Batch plan40 40 0 3) := ⟨by decide +kernel⟩
private def b40r1 : PLift (Batch plan40 40 3 1) := ⟨by decide +kernel⟩
private def b40r2 : PLift (Batch plan40 40 4 3) := ⟨by decide +kernel⟩
private def b40r3 : PLift (Batch plan40 40 7 1) := ⟨by decide +kernel⟩
private def b40r4 : PLift (Batch plan40 40 8 7) := ⟨by decide +kernel⟩
private def b40r5 : PLift (Batch plan40 40 15 1) := ⟨by decide +kernel⟩
private def b40r6 : PLift (Batch plan40 40 16 3) := ⟨by decide +kernel⟩
private def b40r7 : PLift (Batch plan40 40 19 1) := ⟨by decide +kernel⟩
private def b40r8 : PLift (Batch plan40 40 20 3) := ⟨by decide +kernel⟩
private def b40r9 : PLift (Batch plan40 40 23 1) := ⟨by decide +kernel⟩
private def b40r10 : PLift (Batch plan40 40 24 3) := ⟨by decide +kernel⟩
private def b40r11 : PLift (Batch plan40 40 27 1) := ⟨by decide +kernel⟩
private def b40r12 : PLift (Batch plan40 40 28 7) := ⟨by decide +kernel⟩
private def b40r13 : PLift (Batch plan40 40 35 1) := ⟨by decide +kernel⟩
private def b40r14 : PLift (Batch plan40 40 36 3) := ⟨by decide +kernel⟩
private def b40r15 : PLift (Batch plan40 40 39 1) := ⟨by decide +kernel⟩
private def b40r16 : PLift (Batch plan40 40 40 3) := ⟨by decide +kernel⟩
private def b40r17 : PLift (Batch plan40 40 43 1) := ⟨by decide +kernel⟩
private def b40r18 : PLift (Batch plan40 40 44 3) := ⟨by decide +kernel⟩
private def b40r19 : PLift (Batch plan40 40 47 1) := ⟨by decide +kernel⟩
private def b40r20 : PLift (Batch plan40 40 48 7) := ⟨by decide +kernel⟩
private def b40r21 : PLift (Batch plan40 40 55 1) := ⟨by decide +kernel⟩
private def b40r22 : PLift (Batch plan40 40 56 3) := ⟨by decide +kernel⟩
private def b40r23 : PLift (Batch plan40 40 59 1) := ⟨by decide +kernel⟩
private def b40r24 : PLift (Batch plan40 40 60 3) := ⟨by decide +kernel⟩
private def b40r25 : PLift (Batch plan40 40 63 1) := ⟨by decide +kernel⟩
private def b40r26 : PLift (Batch plan40 40 64 3) := ⟨by decide +kernel⟩
private def b40r27 : PLift (Batch plan40 40 67 1) := ⟨by decide +kernel⟩
private def b40r28 : PLift (Batch plan40 40 68 7) := ⟨by decide +kernel⟩
private def b40r29 : PLift (Batch plan40 40 75 1) := ⟨by decide +kernel⟩
private def b40r30 : PLift (Batch plan40 40 76 3) := ⟨by decide +kernel⟩
private def b40r31 : PLift (Batch plan40 40 79 1) := ⟨by decide +kernel⟩

theorem cert40 : Batch plan40 40 0 (40*plan40.runs) := by
  have h := (join (join (join (join (join b40r0.down b40r1.down) (join b40r2.down b40r3.down))
     (join (join b40r4.down b40r5.down) (join b40r6.down b40r7.down)))
    (join (join (join b40r8.down b40r9.down) (join b40r10.down b40r11.down))
     (join (join b40r12.down b40r13.down) (join b40r14.down b40r15.down))))
   (join (join (join (join b40r16.down b40r17.down) (join b40r18.down b40r19.down))
     (join (join b40r20.down b40r21.down) (join b40r22.down b40r23.down)))
    (join (join (join b40r24.down b40r25.down) (join b40r26.down b40r27.down))
     (join (join b40r28.down b40r29.down) (join b40r30.down b40r31.down)))))
  exact h

def plan44 : Plan :=
  ⟨[3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 2690729902080,
    6600470593049, 38, 2,
    0x6109e4e03084f24000000000000000006109e3503084f14000000000000000006109e5503084f25000000000000000006109e4e03084f2b000000000000000006109e5503084f2e00000000000000000000000000000000000000000000000006109e4503084f20000000000000000006109e5803084f2f000000000000000006109e4803084f2b000000000000000006109e5303084f2d000000000000000006109e4503084f1d000000000000000006109e5303084f34000000000000000006109e4d03084f2b000000000000000006109e4603084f1c000000000000000006109e5003084f25000000000000000006109e4a03084f2a00000000000000000000000000000000000000000000000006109e5403084f34000000000000000006109e5303084f28000000000000000006109e4b03084f1b000000000000000006109e5203084f37000000000000000006109e4c03084f280000000000000000⟩

private def b44r0 : PLift (Batch plan44 44 0 3) := ⟨by decide +kernel⟩
private def b44r1 : PLift (Batch plan44 44 3 1) := ⟨by decide +kernel⟩
private def b44r2 : PLift (Batch plan44 44 4 3) := ⟨by decide +kernel⟩
private def b44r3 : PLift (Batch plan44 44 7 1) := ⟨by decide +kernel⟩
private def b44r4 : PLift (Batch plan44 44 8 3) := ⟨by decide +kernel⟩
private def b44r5 : PLift (Batch plan44 44 11 1) := ⟨by decide +kernel⟩
private def b44r6 : PLift (Batch plan44 44 12 3) := ⟨by decide +kernel⟩
private def b44r7 : PLift (Batch plan44 44 15 1) := ⟨by decide +kernel⟩
private def b44r8 : PLift (Batch plan44 44 16 3) := ⟨by decide +kernel⟩
private def b44r9 : PLift (Batch plan44 44 19 1) := ⟨by decide +kernel⟩
private def b44r10 : PLift (Batch plan44 44 20 7) := ⟨by decide +kernel⟩
private def b44r11 : PLift (Batch plan44 44 27 1) := ⟨by decide +kernel⟩
private def b44r12 : PLift (Batch plan44 44 28 3) := ⟨by decide +kernel⟩
private def b44r13 : PLift (Batch plan44 44 31 1) := ⟨by decide +kernel⟩
private def b44r14 : PLift (Batch plan44 44 32 3) := ⟨by decide +kernel⟩
private def b44r15 : PLift (Batch plan44 44 35 1) := ⟨by decide +kernel⟩
private def b44r16 : PLift (Batch plan44 44 36 3) := ⟨by decide +kernel⟩
private def b44r17 : PLift (Batch plan44 44 39 1) := ⟨by decide +kernel⟩
private def b44r18 : PLift (Batch plan44 44 40 3) := ⟨by decide +kernel⟩
private def b44r19 : PLift (Batch plan44 44 43 1) := ⟨by decide +kernel⟩
private def b44r20 : PLift (Batch plan44 44 44 3) := ⟨by decide +kernel⟩
private def b44r21 : PLift (Batch plan44 44 47 1) := ⟨by decide +kernel⟩
private def b44r22 : PLift (Batch plan44 44 48 3) := ⟨by decide +kernel⟩
private def b44r23 : PLift (Batch plan44 44 51 1) := ⟨by decide +kernel⟩
private def b44r24 : PLift (Batch plan44 44 52 3) := ⟨by decide +kernel⟩
private def b44r25 : PLift (Batch plan44 44 55 1) := ⟨by decide +kernel⟩
private def b44r26 : PLift (Batch plan44 44 56 3) := ⟨by decide +kernel⟩
private def b44r27 : PLift (Batch plan44 44 59 1) := ⟨by decide +kernel⟩
private def b44r28 : PLift (Batch plan44 44 60 3) := ⟨by decide +kernel⟩
private def b44r29 : PLift (Batch plan44 44 63 1) := ⟨by decide +kernel⟩
private def b44r30 : PLift (Batch plan44 44 64 7) := ⟨by decide +kernel⟩
private def b44r31 : PLift (Batch plan44 44 71 1) := ⟨by decide +kernel⟩
private def b44r32 : PLift (Batch plan44 44 72 3) := ⟨by decide +kernel⟩
private def b44r33 : PLift (Batch plan44 44 75 1) := ⟨by decide +kernel⟩
private def b44r34 : PLift (Batch plan44 44 76 3) := ⟨by decide +kernel⟩
private def b44r35 : PLift (Batch plan44 44 79 1) := ⟨by decide +kernel⟩
private def b44r36 : PLift (Batch plan44 44 80 3) := ⟨by decide +kernel⟩
private def b44r37 : PLift (Batch plan44 44 83 1) := ⟨by decide +kernel⟩
private def b44r38 : PLift (Batch plan44 44 84 3) := ⟨by decide +kernel⟩
private def b44r39 : PLift (Batch plan44 44 87 1) := ⟨by decide +kernel⟩

theorem cert44 : Batch plan44 44 0 (44*plan44.runs) := by
  have h := (join (join (join (join (join b44r0.down b44r1.down)
      (join b44r2.down (join b44r3.down b44r4.down)))
     (join (join b44r5.down b44r6.down)
      (join b44r7.down (join b44r8.down b44r9.down))))
    (join (join (join b44r10.down b44r11.down)
      (join b44r12.down (join b44r13.down b44r14.down)))
     (join (join b44r15.down b44r16.down)
      (join b44r17.down (join b44r18.down b44r19.down)))))
   (join (join (join (join b44r20.down b44r21.down)
      (join b44r22.down (join b44r23.down b44r24.down)))
     (join (join b44r25.down b44r26.down)
      (join b44r27.down (join b44r28.down b44r29.down))))
    (join (join (join b44r30.down b44r31.down)
      (join b44r32.down (join b44r33.down b44r34.down)))
     (join (join b44r35.down b44r36.down)
      (join b44r37.down (join b44r38.down b44r39.down))))))
  exact h

end QuadAP.Words
