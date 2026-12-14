import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The entries store counts of sifted points at run boundaries.
Each run checks its final count and both inequalities at every 64th position.
-/

namespace QuadAP.Words

def plan80 : Plan :=
  ⟨[3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3057647616000,
    30044713523312, 42, 1,
    0x3cf07910000000003cf078200000000000000000000000003cf07870000000003cf077a0000000003cf07860000000003cf079300000000000000000000000003cf078e0000000003cf078d0000000003cf07890000000003cf078c00000000000000000000000003cf07910000000003cf078b0000000003cf07910000000003cf078800000000000000000000000003cf07880000000003cf078b0000000003cf07950000000003cf078600000000000000000000000003cf07950000000003cf078e0000000003cf07950000000003cf077b00000000000000000000000003cf078b0000000003cf07950000000003cf077b0000000003cf079c00000000000000000000000003cf07830000000003cf07a00000000003cf078e0000000003cf079c00000000000000000000000003cf07970000000003cf077f00000000⟩

private def b80r0 : PLift (Batch plan80 80 0 2) := ⟨by decide +kernel⟩
private def b80r1 : PLift (Batch plan80 80 2 2) := ⟨by decide +kernel⟩
private def b80r2 : PLift (Batch plan80 80 4 4) := ⟨by decide +kernel⟩
private def b80r3 : PLift (Batch plan80 80 8 2) := ⟨by decide +kernel⟩
private def b80r4 : PLift (Batch plan80 80 10 2) := ⟨by decide +kernel⟩
private def b80r5 : PLift (Batch plan80 80 12 2) := ⟨by decide +kernel⟩
private def b80r6 : PLift (Batch plan80 80 14 4) := ⟨by decide +kernel⟩
private def b80r7 : PLift (Batch plan80 80 18 2) := ⟨by decide +kernel⟩
private def b80r8 : PLift (Batch plan80 80 20 2) := ⟨by decide +kernel⟩
private def b80r9 : PLift (Batch plan80 80 22 2) := ⟨by decide +kernel⟩
private def b80r10 : PLift (Batch plan80 80 24 4) := ⟨by decide +kernel⟩
private def b80r11 : PLift (Batch plan80 80 28 2) := ⟨by decide +kernel⟩
private def b80r12 : PLift (Batch plan80 80 30 2) := ⟨by decide +kernel⟩
private def b80r13 : PLift (Batch plan80 80 32 2) := ⟨by decide +kernel⟩
private def b80r14 : PLift (Batch plan80 80 34 4) := ⟨by decide +kernel⟩
private def b80r15 : PLift (Batch plan80 80 38 2) := ⟨by decide +kernel⟩
private def b80r16 : PLift (Batch plan80 80 40 2) := ⟨by decide +kernel⟩
private def b80r17 : PLift (Batch plan80 80 42 2) := ⟨by decide +kernel⟩
private def b80r18 : PLift (Batch plan80 80 44 4) := ⟨by decide +kernel⟩
private def b80r19 : PLift (Batch plan80 80 48 2) := ⟨by decide +kernel⟩
private def b80r20 : PLift (Batch plan80 80 50 2) := ⟨by decide +kernel⟩
private def b80r21 : PLift (Batch plan80 80 52 2) := ⟨by decide +kernel⟩
private def b80r22 : PLift (Batch plan80 80 54 4) := ⟨by decide +kernel⟩
private def b80r23 : PLift (Batch plan80 80 58 2) := ⟨by decide +kernel⟩
private def b80r24 : PLift (Batch plan80 80 60 2) := ⟨by decide +kernel⟩
private def b80r25 : PLift (Batch plan80 80 62 2) := ⟨by decide +kernel⟩
private def b80r26 : PLift (Batch plan80 80 64 4) := ⟨by decide +kernel⟩
private def b80r27 : PLift (Batch plan80 80 68 2) := ⟨by decide +kernel⟩
private def b80r28 : PLift (Batch plan80 80 70 2) := ⟨by decide +kernel⟩
private def b80r29 : PLift (Batch plan80 80 72 2) := ⟨by decide +kernel⟩
private def b80r30 : PLift (Batch plan80 80 74 4) := ⟨by decide +kernel⟩
private def b80r31 : PLift (Batch plan80 80 78 2) := ⟨by decide +kernel⟩

theorem cert80 : Batch plan80 80 0 (80*plan80.runs) := by
  have h := (join (join (join (join (join b80r0.down b80r1.down) (join b80r2.down b80r3.down))
     (join (join b80r4.down b80r5.down) (join b80r6.down b80r7.down)))
    (join (join (join b80r8.down b80r9.down) (join b80r10.down b80r11.down))
     (join (join b80r12.down b80r13.down) (join b80r14.down b80r15.down))))
   (join (join (join (join b80r16.down b80r17.down) (join b80r18.down b80r19.down))
     (join (join b80r20.down b80r21.down) (join b80r22.down b80r23.down)))
    (join (join (join b80r24.down b80r25.down) (join b80r26.down b80r27.down))
     (join (join b80r28.down b80r29.down) (join b80r30.down b80r31.down)))))
  exact h

def plan84 : Plan :=
  ⟨[5, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 4280706662400,
    5088085472819, 40, 1,
    0x5140a0700000000000000000000000005140a20000000000000000000000000000000000000000005140a1f0000000005140a1200000000000000000000000005140a0d0000000005140a1d00000000000000000000000005140a1b0000000005140a1500000000000000000000000005140a1e0000000005140a0d000000000000000000000000000000000000000005140a2200000000000000000000000005140a030000000005140a22000000000000000000000000051409fe000000000000000000000000000000000000000005140a060000000005140a0900000000000000000000000005140a170000000005140a0200000000000000000000000005140a0a0000000005140a11000000000000000000000000051409fa0000000005140a170000000000000000000000000000000000000000051409fc00000000000000000000000005140a1b00000000⟩

private def b84r0 : PLift (Batch plan84 84 0 2) := ⟨by decide +kernel⟩
private def b84r1 : PLift (Batch plan84 84 2 4) := ⟨by decide +kernel⟩
private def b84r2 : PLift (Batch plan84 84 6 6) := ⟨by decide +kernel⟩
private def b84r3 : PLift (Batch plan84 84 12 2) := ⟨by decide +kernel⟩
private def b84r4 : PLift (Batch plan84 84 14 4) := ⟨by decide +kernel⟩
private def b84r5 : PLift (Batch plan84 84 18 2) := ⟨by decide +kernel⟩
private def b84r6 : PLift (Batch plan84 84 20 4) := ⟨by decide +kernel⟩
private def b84r7 : PLift (Batch plan84 84 24 2) := ⟨by decide +kernel⟩
private def b84r8 : PLift (Batch plan84 84 26 4) := ⟨by decide +kernel⟩
private def b84r9 : PLift (Batch plan84 84 30 2) := ⟨by decide +kernel⟩
private def b84r10 : PLift (Batch plan84 84 32 6) := ⟨by decide +kernel⟩
private def b84r11 : PLift (Batch plan84 84 38 4) := ⟨by decide +kernel⟩
private def b84r12 : PLift (Batch plan84 84 42 2) := ⟨by decide +kernel⟩
private def b84r13 : PLift (Batch plan84 84 44 4) := ⟨by decide +kernel⟩
private def b84r14 : PLift (Batch plan84 84 48 6) := ⟨by decide +kernel⟩
private def b84r15 : PLift (Batch plan84 84 54 2) := ⟨by decide +kernel⟩
private def b84r16 : PLift (Batch plan84 84 56 4) := ⟨by decide +kernel⟩
private def b84r17 : PLift (Batch plan84 84 60 2) := ⟨by decide +kernel⟩
private def b84r18 : PLift (Batch plan84 84 62 4) := ⟨by decide +kernel⟩
private def b84r19 : PLift (Batch plan84 84 66 2) := ⟨by decide +kernel⟩
private def b84r20 : PLift (Batch plan84 84 68 4) := ⟨by decide +kernel⟩
private def b84r21 : PLift (Batch plan84 84 72 2) := ⟨by decide +kernel⟩
private def b84r22 : PLift (Batch plan84 84 74 6) := ⟨by decide +kernel⟩
private def b84r23 : PLift (Batch plan84 84 80 4) := ⟨by decide +kernel⟩

theorem cert84 : Batch plan84 84 0 (84*plan84.runs) := by
  have h := (join (join (join (join b84r0.down (join b84r1.down b84r2.down))
     (join b84r3.down (join b84r4.down b84r5.down)))
    (join (join b84r6.down (join b84r7.down b84r8.down))
     (join b84r9.down (join b84r10.down b84r11.down))))
   (join (join (join b84r12.down (join b84r13.down b84r14.down))
     (join b84r15.down (join b84r16.down b84r17.down)))
    (join (join b84r18.down (join b84r19.down b84r20.down))
     (join b84r21.down (join b84r22.down b84r23.down)))))
  exact h

def plan88 : Plan :=
  ⟨[3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 2690729902080,
    10215014013052, 38, 1,
    0x3084f280000000003084f140000000003084f2c0000000003084f2f0000000003084f2a00000000000000000000000003084f230000000003084f300000000003084f1d0000000003084f3e0000000003084f300000000003084f2b0000000003084f290000000003084f2e0000000003084f1c0000000003084f3600000000000000000000000003084f260000000003084f240000000003084f1f0000000003084f250000000003084f290000000003084f260000000003084f210000000003084f290000000003084f1f0000000003084f2b00000000000000000000000003084f220000000003084f280000000003084f2b0000000003084f150000000003084f150000000003084f280000000003084f240000000003084f180000000003084f340000000003084f1400000000000000000000000003084f2e0000000003084f2f0000000003084f2c0000000003084f2d0000000003084f2300000000⟩

private def b88r0 : PLift (Batch plan88 88 0 2) := ⟨by decide +kernel⟩
private def b88r1 : PLift (Batch plan88 88 2 2) := ⟨by decide +kernel⟩
private def b88r2 : PLift (Batch plan88 88 4 2) := ⟨by decide +kernel⟩
private def b88r3 : PLift (Batch plan88 88 6 2) := ⟨by decide +kernel⟩
private def b88r4 : PLift (Batch plan88 88 8 2) := ⟨by decide +kernel⟩
private def b88r5 : PLift (Batch plan88 88 10 4) := ⟨by decide +kernel⟩
private def b88r6 : PLift (Batch plan88 88 14 2) := ⟨by decide +kernel⟩
private def b88r7 : PLift (Batch plan88 88 16 2) := ⟨by decide +kernel⟩
private def b88r8 : PLift (Batch plan88 88 18 2) := ⟨by decide +kernel⟩
private def b88r9 : PLift (Batch plan88 88 20 2) := ⟨by decide +kernel⟩
private def b88r10 : PLift (Batch plan88 88 22 2) := ⟨by decide +kernel⟩
private def b88r11 : PLift (Batch plan88 88 24 2) := ⟨by decide +kernel⟩
private def b88r12 : PLift (Batch plan88 88 26 2) := ⟨by decide +kernel⟩
private def b88r13 : PLift (Batch plan88 88 28 2) := ⟨by decide +kernel⟩
private def b88r14 : PLift (Batch plan88 88 30 2) := ⟨by decide +kernel⟩
private def b88r15 : PLift (Batch plan88 88 32 4) := ⟨by decide +kernel⟩
private def b88r16 : PLift (Batch plan88 88 36 2) := ⟨by decide +kernel⟩
private def b88r17 : PLift (Batch plan88 88 38 2) := ⟨by decide +kernel⟩
private def b88r18 : PLift (Batch plan88 88 40 2) := ⟨by decide +kernel⟩
private def b88r19 : PLift (Batch plan88 88 42 2) := ⟨by decide +kernel⟩
private def b88r20 : PLift (Batch plan88 88 44 2) := ⟨by decide +kernel⟩
private def b88r21 : PLift (Batch plan88 88 46 2) := ⟨by decide +kernel⟩
private def b88r22 : PLift (Batch plan88 88 48 2) := ⟨by decide +kernel⟩
private def b88r23 : PLift (Batch plan88 88 50 2) := ⟨by decide +kernel⟩
private def b88r24 : PLift (Batch plan88 88 52 2) := ⟨by decide +kernel⟩
private def b88r25 : PLift (Batch plan88 88 54 4) := ⟨by decide +kernel⟩
private def b88r26 : PLift (Batch plan88 88 58 2) := ⟨by decide +kernel⟩
private def b88r27 : PLift (Batch plan88 88 60 2) := ⟨by decide +kernel⟩
private def b88r28 : PLift (Batch plan88 88 62 2) := ⟨by decide +kernel⟩
private def b88r29 : PLift (Batch plan88 88 64 2) := ⟨by decide +kernel⟩
private def b88r30 : PLift (Batch plan88 88 66 2) := ⟨by decide +kernel⟩
private def b88r31 : PLift (Batch plan88 88 68 2) := ⟨by decide +kernel⟩
private def b88r32 : PLift (Batch plan88 88 70 2) := ⟨by decide +kernel⟩
private def b88r33 : PLift (Batch plan88 88 72 2) := ⟨by decide +kernel⟩
private def b88r34 : PLift (Batch plan88 88 74 2) := ⟨by decide +kernel⟩
private def b88r35 : PLift (Batch plan88 88 76 4) := ⟨by decide +kernel⟩
private def b88r36 : PLift (Batch plan88 88 80 2) := ⟨by decide +kernel⟩
private def b88r37 : PLift (Batch plan88 88 82 2) := ⟨by decide +kernel⟩
private def b88r38 : PLift (Batch plan88 88 84 2) := ⟨by decide +kernel⟩
private def b88r39 : PLift (Batch plan88 88 86 2) := ⟨by decide +kernel⟩

theorem cert88 : Batch plan88 88 0 (88*plan88.runs) := by
  have h := (join (join (join (join (join b88r0.down b88r1.down)
      (join b88r2.down (join b88r3.down b88r4.down)))
     (join (join b88r5.down b88r6.down)
      (join b88r7.down (join b88r8.down b88r9.down))))
    (join (join (join b88r10.down b88r11.down)
      (join b88r12.down (join b88r13.down b88r14.down)))
     (join (join b88r15.down b88r16.down)
      (join b88r17.down (join b88r18.down b88r19.down)))))
   (join (join (join (join b88r20.down b88r21.down)
      (join b88r22.down (join b88r23.down b88r24.down)))
     (join (join b88r25.down b88r26.down)
      (join b88r27.down (join b88r28.down b88r29.down))))
    (join (join (join b88r30.down b88r31.down)
      (join b88r32.down (join b88r33.down b88r34.down)))
     (join (join b88r35.down b88r36.down)
      (join b88r37.down (join b88r38.down b88r39.down))))))
  exact h

def plan92 : Plan :=
  ⟨[3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41], 62991772987, 1223059046400,
    6398457810473, 37, 1,
    0x2ce66030000000002ce65f60000000002ce65e50000000002ce66090000000002ce65fe0000000002ce66090000000002ce65ee0000000002ce65f80000000002ce66010000000002ce65f80000000002ce65f800000000000000000000000002ce65fb0000000002ce65f90000000002ce66060000000002ce65f80000000002ce65f20000000002ce66030000000002ce66020000000002ce65fd0000000002ce65f60000000002ce660d0000000002ce660c0000000002ce65f20000000002ce65f80000000002ce66020000000002ce65f80000000002ce65e60000000002ce65fb0000000002ce66000000000002ce65f20000000002ce66010000000002ce65fd0000000002ce660800000000000000000000000002ce65ea0000000002ce65f70000000002ce65f10000000002ce65fe0000000002ce65f40000000002ce65f50000000002ce66030000000002ce65fa0000000002ce65ef0000000002ce65f60000000002ce65e300000000⟩

private def b92r0 : PLift (Batch plan92 92 0 2) := ⟨by decide +kernel⟩
private def b92r1 : PLift (Batch plan92 92 2 2) := ⟨by decide +kernel⟩
private def b92r2 : PLift (Batch plan92 92 4 2) := ⟨by decide +kernel⟩
private def b92r3 : PLift (Batch plan92 92 6 2) := ⟨by decide +kernel⟩
private def b92r4 : PLift (Batch plan92 92 8 2) := ⟨by decide +kernel⟩
private def b92r5 : PLift (Batch plan92 92 10 2) := ⟨by decide +kernel⟩
private def b92r6 : PLift (Batch plan92 92 12 2) := ⟨by decide +kernel⟩
private def b92r7 : PLift (Batch plan92 92 14 2) := ⟨by decide +kernel⟩
private def b92r8 : PLift (Batch plan92 92 16 2) := ⟨by decide +kernel⟩
private def b92r9 : PLift (Batch plan92 92 18 2) := ⟨by decide +kernel⟩
private def b92r10 : PLift (Batch plan92 92 20 2) := ⟨by decide +kernel⟩
private def b92r11 : PLift (Batch plan92 92 22 4) := ⟨by decide +kernel⟩
private def b92r12 : PLift (Batch plan92 92 26 2) := ⟨by decide +kernel⟩
private def b92r13 : PLift (Batch plan92 92 28 2) := ⟨by decide +kernel⟩
private def b92r14 : PLift (Batch plan92 92 30 2) := ⟨by decide +kernel⟩
private def b92r15 : PLift (Batch plan92 92 32 2) := ⟨by decide +kernel⟩
private def b92r16 : PLift (Batch plan92 92 34 2) := ⟨by decide +kernel⟩
private def b92r17 : PLift (Batch plan92 92 36 2) := ⟨by decide +kernel⟩
private def b92r18 : PLift (Batch plan92 92 38 2) := ⟨by decide +kernel⟩
private def b92r19 : PLift (Batch plan92 92 40 2) := ⟨by decide +kernel⟩
private def b92r20 : PLift (Batch plan92 92 42 2) := ⟨by decide +kernel⟩
private def b92r21 : PLift (Batch plan92 92 44 2) := ⟨by decide +kernel⟩
private def b92r22 : PLift (Batch plan92 92 46 2) := ⟨by decide +kernel⟩
private def b92r23 : PLift (Batch plan92 92 48 2) := ⟨by decide +kernel⟩
private def b92r24 : PLift (Batch plan92 92 50 2) := ⟨by decide +kernel⟩
private def b92r25 : PLift (Batch plan92 92 52 2) := ⟨by decide +kernel⟩
private def b92r26 : PLift (Batch plan92 92 54 2) := ⟨by decide +kernel⟩
private def b92r27 : PLift (Batch plan92 92 56 2) := ⟨by decide +kernel⟩
private def b92r28 : PLift (Batch plan92 92 58 2) := ⟨by decide +kernel⟩
private def b92r29 : PLift (Batch plan92 92 60 2) := ⟨by decide +kernel⟩
private def b92r30 : PLift (Batch plan92 92 62 2) := ⟨by decide +kernel⟩
private def b92r31 : PLift (Batch plan92 92 64 2) := ⟨by decide +kernel⟩
private def b92r32 : PLift (Batch plan92 92 66 2) := ⟨by decide +kernel⟩
private def b92r33 : PLift (Batch plan92 92 68 4) := ⟨by decide +kernel⟩
private def b92r34 : PLift (Batch plan92 92 72 2) := ⟨by decide +kernel⟩
private def b92r35 : PLift (Batch plan92 92 74 2) := ⟨by decide +kernel⟩
private def b92r36 : PLift (Batch plan92 92 76 2) := ⟨by decide +kernel⟩
private def b92r37 : PLift (Batch plan92 92 78 2) := ⟨by decide +kernel⟩
private def b92r38 : PLift (Batch plan92 92 80 2) := ⟨by decide +kernel⟩
private def b92r39 : PLift (Batch plan92 92 82 2) := ⟨by decide +kernel⟩
private def b92r40 : PLift (Batch plan92 92 84 2) := ⟨by decide +kernel⟩
private def b92r41 : PLift (Batch plan92 92 86 2) := ⟨by decide +kernel⟩
private def b92r42 : PLift (Batch plan92 92 88 2) := ⟨by decide +kernel⟩
private def b92r43 : PLift (Batch plan92 92 90 2) := ⟨by decide +kernel⟩

theorem cert92 : Batch plan92 92 0 (92*plan92.runs) := by
  have h := (join (join (join (join (join b92r0.down b92r1.down)
      (join b92r2.down (join b92r3.down b92r4.down)))
     (join (join b92r5.down (join b92r6.down b92r7.down))
      (join b92r8.down (join b92r9.down b92r10.down))))
    (join (join (join b92r11.down b92r12.down)
      (join b92r13.down (join b92r14.down b92r15.down)))
     (join (join b92r16.down (join b92r17.down b92r18.down))
      (join b92r19.down (join b92r20.down b92r21.down)))))
   (join (join (join (join b92r22.down b92r23.down)
      (join b92r24.down (join b92r25.down b92r26.down)))
     (join (join b92r27.down (join b92r28.down b92r29.down))
      (join b92r30.down (join b92r31.down b92r32.down))))
    (join (join (join b92r33.down b92r34.down)
      (join b92r35.down (join b92r36.down b92r37.down)))
     (join (join b92r38.down (join b92r39.down b92r40.down))
      (join b92r41.down (join b92r42.down b92r43.down))))))
  exact h

end QuadAP.Words
