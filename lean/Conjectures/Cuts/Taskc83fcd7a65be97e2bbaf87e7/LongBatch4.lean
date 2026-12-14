import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The entries store counts of sifted points at run boundaries.
Each run checks its final count and both inequalities at every 64th position.
-/

namespace QuadAP.Words

def plan60 : Plan :=
  ⟨[7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 4586471424000,
    6254033194726, 28, 2,
    0x79e0f0d03cf078400000000000000000000000000000000000000000000000000000000000000000000000000000000079e0f2203cf0792000000000000000000000000000000000000000000000000079e0f1303cf077e0000000000000000079e0f1c03cf077d000000000000000000000000000000000000000000000000079e0f1903cf07870000000000000000079e0f0303cf0776000000000000000000000000000000000000000000000000079e0f1a03cf079d00000000000000000000000000000000000000000000000000000000000000000000000000000000079e0f1203cf07890000000000000000079e0f2703cf079500000000000000000000000000000000000000000000000000000000000000000000000000000000079e0f1f03cf0795000000000000000000000000000000000000000000000000079e0f1d03cf07910000000000000000079e0f1603cf0792000000000000000000000000000000000000000000000000079e0f0e03cf07850000000000000000079e0f2103cf079f000000000000000000000000000000000000000000000000079e0f1603cf078700000000000000000000000000000000000000000000000000000000000000000000000000000000079e0f2903cf07910000000000000000⟩

private def b60r0 : PLift (Batch plan60 60 0 3) := ⟨by decide +kernel⟩
private def b60r1 : PLift (Batch plan60 60 3 1) := ⟨by decide +kernel⟩
private def b60r2 : PLift (Batch plan60 60 4 11) := ⟨by decide +kernel⟩
private def b60r3 : PLift (Batch plan60 60 15 1) := ⟨by decide +kernel⟩
private def b60r4 : PLift (Batch plan60 60 16 7) := ⟨by decide +kernel⟩
private def b60r5 : PLift (Batch plan60 60 23 1) := ⟨by decide +kernel⟩
private def b60r6 : PLift (Batch plan60 60 24 3) := ⟨by decide +kernel⟩
private def b60r7 : PLift (Batch plan60 60 27 1) := ⟨by decide +kernel⟩
private def b60r8 : PLift (Batch plan60 60 28 7) := ⟨by decide +kernel⟩
private def b60r9 : PLift (Batch plan60 60 35 1) := ⟨by decide +kernel⟩
private def b60r10 : PLift (Batch plan60 60 36 3) := ⟨by decide +kernel⟩
private def b60r11 : PLift (Batch plan60 60 39 1) := ⟨by decide +kernel⟩
private def b60r12 : PLift (Batch plan60 60 40 7) := ⟨by decide +kernel⟩
private def b60r13 : PLift (Batch plan60 60 47 1) := ⟨by decide +kernel⟩
private def b60r14 : PLift (Batch plan60 60 48 11) := ⟨by decide +kernel⟩
private def b60r15 : PLift (Batch plan60 60 59 1) := ⟨by decide +kernel⟩
private def b60r16 : PLift (Batch plan60 60 60 3) := ⟨by decide +kernel⟩
private def b60r17 : PLift (Batch plan60 60 63 1) := ⟨by decide +kernel⟩
private def b60r18 : PLift (Batch plan60 60 64 11) := ⟨by decide +kernel⟩
private def b60r19 : PLift (Batch plan60 60 75 1) := ⟨by decide +kernel⟩
private def b60r20 : PLift (Batch plan60 60 76 7) := ⟨by decide +kernel⟩
private def b60r21 : PLift (Batch plan60 60 83 1) := ⟨by decide +kernel⟩
private def b60r22 : PLift (Batch plan60 60 84 3) := ⟨by decide +kernel⟩
private def b60r23 : PLift (Batch plan60 60 87 1) := ⟨by decide +kernel⟩
private def b60r24 : PLift (Batch plan60 60 88 7) := ⟨by decide +kernel⟩
private def b60r25 : PLift (Batch plan60 60 95 1) := ⟨by decide +kernel⟩
private def b60r26 : PLift (Batch plan60 60 96 3) := ⟨by decide +kernel⟩
private def b60r27 : PLift (Batch plan60 60 99 1) := ⟨by decide +kernel⟩
private def b60r28 : PLift (Batch plan60 60 100 7) := ⟨by decide +kernel⟩
private def b60r29 : PLift (Batch plan60 60 107 1) := ⟨by decide +kernel⟩
private def b60r30 : PLift (Batch plan60 60 108 11) := ⟨by decide +kernel⟩
private def b60r31 : PLift (Batch plan60 60 119 1) := ⟨by decide +kernel⟩

theorem cert60 : Batch plan60 60 0 (60*plan60.runs) := by
  have h := (join (join (join (join (join b60r0.down b60r1.down) (join b60r2.down b60r3.down))
     (join (join b60r4.down b60r5.down) (join b60r6.down b60r7.down)))
    (join (join (join b60r8.down b60r9.down) (join b60r10.down b60r11.down))
     (join (join b60r12.down b60r13.down) (join b60r14.down b60r15.down))))
   (join (join (join (join b60r16.down b60r17.down) (join b60r18.down b60r19.down))
     (join (join b60r20.down b60r21.down) (join b60r22.down b60r23.down)))
    (join (join (join b60r24.down b60r25.down) (join b60r26.down b60r27.down))
     (join (join b60r28.down b60r29.down) (join b60r30.down b60r31.down)))))
  exact h

def plan68 : Plan :=
  ⟨[3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41], 7747651223, 152882380800,
    8290556488847, 49, 1,
    0x3c6e7820000000003c6e77c0000000003c6e7910000000003c6e7840000000003c6e7710000000003c6e7820000000003c6e77f0000000003c6e77b00000000000000000000000003c6e7850000000003c6e77d0000000003c6e7850000000003c6e7790000000003c6e77b0000000003c6e7870000000003c6e77f0000000003c6e77a0000000003c6e76b0000000003c6e7740000000003c6e77b0000000003c6e77c0000000003c6e7780000000003c6e7750000000003c6e7740000000003c6e77f00000000000000000000000003c6e7700000000003c6e7820000000003c6e7740000000003c6e7840000000003c6e7800000000003c6e7720000000003c6e7840000000003c6e77300000000⟩

private def b68r0 : PLift (Batch plan68 68 0 2) := ⟨by decide +kernel⟩
private def b68r1 : PLift (Batch plan68 68 2 2) := ⟨by decide +kernel⟩
private def b68r2 : PLift (Batch plan68 68 4 2) := ⟨by decide +kernel⟩
private def b68r3 : PLift (Batch plan68 68 6 2) := ⟨by decide +kernel⟩
private def b68r4 : PLift (Batch plan68 68 8 2) := ⟨by decide +kernel⟩
private def b68r5 : PLift (Batch plan68 68 10 2) := ⟨by decide +kernel⟩
private def b68r6 : PLift (Batch plan68 68 12 2) := ⟨by decide +kernel⟩
private def b68r7 : PLift (Batch plan68 68 14 2) := ⟨by decide +kernel⟩
private def b68r8 : PLift (Batch plan68 68 16 4) := ⟨by decide +kernel⟩
private def b68r9 : PLift (Batch plan68 68 20 2) := ⟨by decide +kernel⟩
private def b68r10 : PLift (Batch plan68 68 22 2) := ⟨by decide +kernel⟩
private def b68r11 : PLift (Batch plan68 68 24 2) := ⟨by decide +kernel⟩
private def b68r12 : PLift (Batch plan68 68 26 2) := ⟨by decide +kernel⟩
private def b68r13 : PLift (Batch plan68 68 28 2) := ⟨by decide +kernel⟩
private def b68r14 : PLift (Batch plan68 68 30 2) := ⟨by decide +kernel⟩
private def b68r15 : PLift (Batch plan68 68 32 2) := ⟨by decide +kernel⟩
private def b68r16 : PLift (Batch plan68 68 34 2) := ⟨by decide +kernel⟩
private def b68r17 : PLift (Batch plan68 68 36 2) := ⟨by decide +kernel⟩
private def b68r18 : PLift (Batch plan68 68 38 2) := ⟨by decide +kernel⟩
private def b68r19 : PLift (Batch plan68 68 40 2) := ⟨by decide +kernel⟩
private def b68r20 : PLift (Batch plan68 68 42 2) := ⟨by decide +kernel⟩
private def b68r21 : PLift (Batch plan68 68 44 2) := ⟨by decide +kernel⟩
private def b68r22 : PLift (Batch plan68 68 46 2) := ⟨by decide +kernel⟩
private def b68r23 : PLift (Batch plan68 68 48 2) := ⟨by decide +kernel⟩
private def b68r24 : PLift (Batch plan68 68 50 4) := ⟨by decide +kernel⟩
private def b68r25 : PLift (Batch plan68 68 54 2) := ⟨by decide +kernel⟩
private def b68r26 : PLift (Batch plan68 68 56 2) := ⟨by decide +kernel⟩
private def b68r27 : PLift (Batch plan68 68 58 2) := ⟨by decide +kernel⟩
private def b68r28 : PLift (Batch plan68 68 60 2) := ⟨by decide +kernel⟩
private def b68r29 : PLift (Batch plan68 68 62 2) := ⟨by decide +kernel⟩
private def b68r30 : PLift (Batch plan68 68 64 2) := ⟨by decide +kernel⟩
private def b68r31 : PLift (Batch plan68 68 66 2) := ⟨by decide +kernel⟩

theorem cert68 : Batch plan68 68 0 (68*plan68.runs) := by
  have h := (join (join (join (join (join b68r0.down b68r1.down) (join b68r2.down b68r3.down))
     (join (join b68r4.down b68r5.down) (join b68r6.down b68r7.down)))
    (join (join (join b68r8.down b68r9.down) (join b68r10.down b68r11.down))
     (join (join b68r12.down b68r13.down) (join b68r14.down b68r15.down))))
   (join (join (join (join b68r16.down b68r17.down) (join b68r18.down b68r19.down))
     (join (join b68r20.down b68r21.down) (join b68r22.down b68r23.down)))
    (join (join (join b68r24.down b68r25.down) (join b68r26.down b68r27.down))
     (join (join b68r28.down b68r29.down) (join b68r30.down b68r31.down)))))
  exact h

def plan72 : Plan :=
  ⟨[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3669177139200,
    28875603714388, 47, 1,
    0x51d5352000000000000000000000000051d534900000000051d5352000000000000000000000000051d534800000000051d5343000000000000000000000000051d533e00000000051d5347000000000000000000000000051d535b00000000051d535f000000000000000000000000051d534300000000051d5353000000000000000000000000051d535e00000000051d5341000000000000000000000000051d533300000000051d5338000000000000000000000000051d534500000000051d5333000000000000000000000000051d534f00000000051d5342000000000000000000000000051d533800000000051d5346000000000000000000000000051d535800000000051d5352000000000000000000000000051d532d00000000⟩

private def b72r0 : PLift (Batch plan72 72 0 2) := ⟨by decide +kernel⟩
private def b72r1 : PLift (Batch plan72 72 2 4) := ⟨by decide +kernel⟩
private def b72r2 : PLift (Batch plan72 72 6 2) := ⟨by decide +kernel⟩
private def b72r3 : PLift (Batch plan72 72 8 4) := ⟨by decide +kernel⟩
private def b72r4 : PLift (Batch plan72 72 12 2) := ⟨by decide +kernel⟩
private def b72r5 : PLift (Batch plan72 72 14 4) := ⟨by decide +kernel⟩
private def b72r6 : PLift (Batch plan72 72 18 2) := ⟨by decide +kernel⟩
private def b72r7 : PLift (Batch plan72 72 20 4) := ⟨by decide +kernel⟩
private def b72r8 : PLift (Batch plan72 72 24 2) := ⟨by decide +kernel⟩
private def b72r9 : PLift (Batch plan72 72 26 4) := ⟨by decide +kernel⟩
private def b72r10 : PLift (Batch plan72 72 30 2) := ⟨by decide +kernel⟩
private def b72r11 : PLift (Batch plan72 72 32 4) := ⟨by decide +kernel⟩
private def b72r12 : PLift (Batch plan72 72 36 2) := ⟨by decide +kernel⟩
private def b72r13 : PLift (Batch plan72 72 38 4) := ⟨by decide +kernel⟩
private def b72r14 : PLift (Batch plan72 72 42 2) := ⟨by decide +kernel⟩
private def b72r15 : PLift (Batch plan72 72 44 4) := ⟨by decide +kernel⟩
private def b72r16 : PLift (Batch plan72 72 48 2) := ⟨by decide +kernel⟩
private def b72r17 : PLift (Batch plan72 72 50 4) := ⟨by decide +kernel⟩
private def b72r18 : PLift (Batch plan72 72 54 2) := ⟨by decide +kernel⟩
private def b72r19 : PLift (Batch plan72 72 56 4) := ⟨by decide +kernel⟩
private def b72r20 : PLift (Batch plan72 72 60 2) := ⟨by decide +kernel⟩
private def b72r21 : PLift (Batch plan72 72 62 4) := ⟨by decide +kernel⟩
private def b72r22 : PLift (Batch plan72 72 66 2) := ⟨by decide +kernel⟩
private def b72r23 : PLift (Batch plan72 72 68 4) := ⟨by decide +kernel⟩

theorem cert72 : Batch plan72 72 0 (72*plan72.runs) := by
  have h := (join (join (join (join b72r0.down (join b72r1.down b72r2.down))
     (join b72r3.down (join b72r4.down b72r5.down)))
    (join (join b72r6.down (join b72r7.down b72r8.down))
     (join b72r9.down (join b72r10.down b72r11.down))))
   (join (join (join b72r12.down (join b72r13.down b72r14.down))
     (join b72r15.down (join b72r16.down b72r17.down)))
    (join (join b72r18.down (join b72r19.down b72r20.down))
     (join b72r21.down (join b72r22.down b72r23.down)))))
  exact h

def plan76 : Plan :=
  ⟨[3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41], 6932108989, 135895449600,
    3055144612981, 44, 1,
    0x35e90d400000000035e90e000000000035e90d000000000035e90cf00000000035e90d000000000035e90d600000000035e90db00000000035e90c800000000035e90e3000000000000000000000000035e90df00000000035e90c700000000035e90dc00000000035e90db00000000035e90e500000000035e90cb00000000035e90d800000000035e90dd00000000035e90d300000000035e90e500000000035e90cf00000000035e90d000000000035e90d000000000035e90e600000000035e90d300000000035e90d500000000035e90d400000000035e90d1000000000000000000000000035e90d800000000035e90d400000000035e90d600000000035e90d000000000035e90d200000000035e90d800000000035e90d000000000035e90cd00000000035e90d400000000⟩

private def b76r0 : PLift (Batch plan76 76 0 2) := ⟨by decide +kernel⟩
private def b76r1 : PLift (Batch plan76 76 2 2) := ⟨by decide +kernel⟩
private def b76r2 : PLift (Batch plan76 76 4 2) := ⟨by decide +kernel⟩
private def b76r3 : PLift (Batch plan76 76 6 2) := ⟨by decide +kernel⟩
private def b76r4 : PLift (Batch plan76 76 8 2) := ⟨by decide +kernel⟩
private def b76r5 : PLift (Batch plan76 76 10 2) := ⟨by decide +kernel⟩
private def b76r6 : PLift (Batch plan76 76 12 2) := ⟨by decide +kernel⟩
private def b76r7 : PLift (Batch plan76 76 14 2) := ⟨by decide +kernel⟩
private def b76r8 : PLift (Batch plan76 76 16 2) := ⟨by decide +kernel⟩
private def b76r9 : PLift (Batch plan76 76 18 4) := ⟨by decide +kernel⟩
private def b76r10 : PLift (Batch plan76 76 22 2) := ⟨by decide +kernel⟩
private def b76r11 : PLift (Batch plan76 76 24 2) := ⟨by decide +kernel⟩
private def b76r12 : PLift (Batch plan76 76 26 2) := ⟨by decide +kernel⟩
private def b76r13 : PLift (Batch plan76 76 28 2) := ⟨by decide +kernel⟩
private def b76r14 : PLift (Batch plan76 76 30 2) := ⟨by decide +kernel⟩
private def b76r15 : PLift (Batch plan76 76 32 2) := ⟨by decide +kernel⟩
private def b76r16 : PLift (Batch plan76 76 34 2) := ⟨by decide +kernel⟩
private def b76r17 : PLift (Batch plan76 76 36 2) := ⟨by decide +kernel⟩
private def b76r18 : PLift (Batch plan76 76 38 2) := ⟨by decide +kernel⟩
private def b76r19 : PLift (Batch plan76 76 40 2) := ⟨by decide +kernel⟩
private def b76r20 : PLift (Batch plan76 76 42 2) := ⟨by decide +kernel⟩
private def b76r21 : PLift (Batch plan76 76 44 2) := ⟨by decide +kernel⟩
private def b76r22 : PLift (Batch plan76 76 46 2) := ⟨by decide +kernel⟩
private def b76r23 : PLift (Batch plan76 76 48 2) := ⟨by decide +kernel⟩
private def b76r24 : PLift (Batch plan76 76 50 2) := ⟨by decide +kernel⟩
private def b76r25 : PLift (Batch plan76 76 52 2) := ⟨by decide +kernel⟩
private def b76r26 : PLift (Batch plan76 76 54 2) := ⟨by decide +kernel⟩
private def b76r27 : PLift (Batch plan76 76 56 4) := ⟨by decide +kernel⟩
private def b76r28 : PLift (Batch plan76 76 60 2) := ⟨by decide +kernel⟩
private def b76r29 : PLift (Batch plan76 76 62 2) := ⟨by decide +kernel⟩
private def b76r30 : PLift (Batch plan76 76 64 2) := ⟨by decide +kernel⟩
private def b76r31 : PLift (Batch plan76 76 66 2) := ⟨by decide +kernel⟩
private def b76r32 : PLift (Batch plan76 76 68 2) := ⟨by decide +kernel⟩
private def b76r33 : PLift (Batch plan76 76 70 2) := ⟨by decide +kernel⟩
private def b76r34 : PLift (Batch plan76 76 72 2) := ⟨by decide +kernel⟩
private def b76r35 : PLift (Batch plan76 76 74 2) := ⟨by decide +kernel⟩

theorem cert76 : Batch plan76 76 0 (76*plan76.runs) := by
  have h := (join (join (join (join (join b76r0.down b76r1.down) (join b76r2.down b76r3.down))
     (join (join b76r4.down b76r5.down)
      (join b76r6.down (join b76r7.down b76r8.down))))
    (join (join (join b76r9.down b76r10.down) (join b76r11.down b76r12.down))
     (join (join b76r13.down b76r14.down)
      (join b76r15.down (join b76r16.down b76r17.down)))))
   (join (join (join (join b76r18.down b76r19.down) (join b76r20.down b76r21.down))
     (join (join b76r22.down b76r23.down)
      (join b76r24.down (join b76r25.down b76r26.down))))
    (join (join (join b76r27.down b76r28.down) (join b76r29.down b76r30.down))
     (join (join b76r31.down b76r32.down)
      (join b76r33.down (join b76r34.down b76r35.down))))))
  exact h

end QuadAP.Words
