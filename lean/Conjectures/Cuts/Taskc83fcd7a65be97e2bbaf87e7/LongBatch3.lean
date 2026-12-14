import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The entries store counts of sifted points at run boundaries.
Each run checks its final count and both inequalities at every 64th position.
-/

namespace QuadAP.Words

def plan48 : Plan :=
  ⟨[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3669177139200,
    43313405571582, 37, 3,
    0xc143c8b080d7dad0406bed60000000000000000000000000000000000000000000000000000000000000000000000000c143c8c080d7db70406bedd0000000000000000000000000c143c80080d7da90406bede0000000000000000000000000000000000000000000000000000000000000000000000000c143c87080d7db00406bedb0000000000000000000000000c143c80080d7db80406bedc0000000000000000000000000000000000000000000000000000000000000000000000000c143c82080d7da50406bed40000000000000000000000000c143c87080d7da50406bed60000000000000000000000000000000000000000000000000000000000000000000000000c143c7e080d7da90406bed80000000000000000000000000c143c8d080d7db60406bee10000000000000000000000000000000000000000000000000000000000000000000000000c143c78080d7da30406becd0000000000000000000000000c143c84080d7db40406beda0000000000000000000000000000000000000000000000000000000000000000000000000c143c7a080d7da30406bed30000000000000000000000000c143c69080d7d950406bec40000000000000000000000000000000000000000000000000000000000000000000000000c143c82080d7daa0406beca0000000000000000000000000c143c79080d7dab0406bed60000000000000000000000000000000000000000000000000000000000000000000000000c143c7e080d7dad0406bedb000000000000000000000000⟩

private def b48r0 : PLift (Batch plan48 48 0 4) := ⟨by decide +kernel⟩
private def b48r1 : PLift (Batch plan48 48 4 1) := ⟨by decide +kernel⟩
private def b48r2 : PLift (Batch plan48 48 5 1) := ⟨by decide +kernel⟩
private def b48r3 : PLift (Batch plan48 48 6 10) := ⟨by decide +kernel⟩
private def b48r4 : PLift (Batch plan48 48 16 1) := ⟨by decide +kernel⟩
private def b48r5 : PLift (Batch plan48 48 17 1) := ⟨by decide +kernel⟩
private def b48r6 : PLift (Batch plan48 48 18 4) := ⟨by decide +kernel⟩
private def b48r7 : PLift (Batch plan48 48 22 1) := ⟨by decide +kernel⟩
private def b48r8 : PLift (Batch plan48 48 23 1) := ⟨by decide +kernel⟩
private def b48r9 : PLift (Batch plan48 48 24 10) := ⟨by decide +kernel⟩
private def b48r10 : PLift (Batch plan48 48 34 1) := ⟨by decide +kernel⟩
private def b48r11 : PLift (Batch plan48 48 35 1) := ⟨by decide +kernel⟩
private def b48r12 : PLift (Batch plan48 48 36 4) := ⟨by decide +kernel⟩
private def b48r13 : PLift (Batch plan48 48 40 1) := ⟨by decide +kernel⟩
private def b48r14 : PLift (Batch plan48 48 41 1) := ⟨by decide +kernel⟩
private def b48r15 : PLift (Batch plan48 48 42 10) := ⟨by decide +kernel⟩
private def b48r16 : PLift (Batch plan48 48 52 1) := ⟨by decide +kernel⟩
private def b48r17 : PLift (Batch plan48 48 53 1) := ⟨by decide +kernel⟩
private def b48r18 : PLift (Batch plan48 48 54 4) := ⟨by decide +kernel⟩
private def b48r19 : PLift (Batch plan48 48 58 1) := ⟨by decide +kernel⟩
private def b48r20 : PLift (Batch plan48 48 59 1) := ⟨by decide +kernel⟩
private def b48r21 : PLift (Batch plan48 48 60 10) := ⟨by decide +kernel⟩
private def b48r22 : PLift (Batch plan48 48 70 1) := ⟨by decide +kernel⟩
private def b48r23 : PLift (Batch plan48 48 71 1) := ⟨by decide +kernel⟩
private def b48r24 : PLift (Batch plan48 48 72 4) := ⟨by decide +kernel⟩
private def b48r25 : PLift (Batch plan48 48 76 1) := ⟨by decide +kernel⟩
private def b48r26 : PLift (Batch plan48 48 77 1) := ⟨by decide +kernel⟩
private def b48r27 : PLift (Batch plan48 48 78 10) := ⟨by decide +kernel⟩
private def b48r28 : PLift (Batch plan48 48 88 1) := ⟨by decide +kernel⟩
private def b48r29 : PLift (Batch plan48 48 89 1) := ⟨by decide +kernel⟩
private def b48r30 : PLift (Batch plan48 48 90 4) := ⟨by decide +kernel⟩
private def b48r31 : PLift (Batch plan48 48 94 1) := ⟨by decide +kernel⟩
private def b48r32 : PLift (Batch plan48 48 95 1) := ⟨by decide +kernel⟩
private def b48r33 : PLift (Batch plan48 48 96 10) := ⟨by decide +kernel⟩
private def b48r34 : PLift (Batch plan48 48 106 1) := ⟨by decide +kernel⟩
private def b48r35 : PLift (Batch plan48 48 107 1) := ⟨by decide +kernel⟩
private def b48r36 : PLift (Batch plan48 48 108 4) := ⟨by decide +kernel⟩
private def b48r37 : PLift (Batch plan48 48 112 1) := ⟨by decide +kernel⟩
private def b48r38 : PLift (Batch plan48 48 113 1) := ⟨by decide +kernel⟩
private def b48r39 : PLift (Batch plan48 48 114 10) := ⟨by decide +kernel⟩
private def b48r40 : PLift (Batch plan48 48 124 1) := ⟨by decide +kernel⟩
private def b48r41 : PLift (Batch plan48 48 125 1) := ⟨by decide +kernel⟩
private def b48r42 : PLift (Batch plan48 48 126 4) := ⟨by decide +kernel⟩
private def b48r43 : PLift (Batch plan48 48 130 1) := ⟨by decide +kernel⟩
private def b48r44 : PLift (Batch plan48 48 131 1) := ⟨by decide +kernel⟩
private def b48r45 : PLift (Batch plan48 48 132 10) := ⟨by decide +kernel⟩
private def b48r46 : PLift (Batch plan48 48 142 1) := ⟨by decide +kernel⟩
private def b48r47 : PLift (Batch plan48 48 143 1) := ⟨by decide +kernel⟩

theorem cert48 : Batch plan48 48 0 (48*plan48.runs) := by
  have h := (join (join (join (join (join b48r0.down (join b48r1.down b48r2.down))
      (join b48r3.down (join b48r4.down b48r5.down)))
     (join (join b48r6.down (join b48r7.down b48r8.down))
      (join b48r9.down (join b48r10.down b48r11.down))))
    (join (join (join b48r12.down (join b48r13.down b48r14.down))
      (join b48r15.down (join b48r16.down b48r17.down)))
     (join (join b48r18.down (join b48r19.down b48r20.down))
      (join b48r21.down (join b48r22.down b48r23.down)))))
   (join (join (join (join b48r24.down (join b48r25.down b48r26.down))
      (join b48r27.down (join b48r28.down b48r29.down)))
     (join (join b48r30.down (join b48r31.down b48r32.down))
      (join b48r33.down (join b48r34.down b48r35.down))))
    (join (join (join b48r36.down (join b48r37.down b48r38.down))
      (join b48r39.down (join b48r40.down b48r41.down)))
     (join (join b48r42.down (join b48r43.down b48r44.down))
      (join b48r45.down (join b48r46.down b48r47.down))))))
  exact h

def plan52 : Plan :=
  ⟨[3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41], 10131543907, 203843174400,
    6976152492118, 32, 2,
    0x507a8700283d44000000000000000000507a86f0283d43600000000000000000507a8650283d43500000000000000000507a8640283d43500000000000000000507a8750283d44000000000000000000507a8670283d4310000000000000000000000000000000000000000000000000507a87f0283d44e00000000000000000507a86f0283d42500000000000000000507a86a0283d43000000000000000000507a8780283d44a00000000000000000507a8740283d44600000000000000000507a86b0283d43100000000000000000507a8730283d43600000000000000000507a8720283d43600000000000000000507a8770283d43a00000000000000000507a87b0283d43800000000000000000507a86d0283d44400000000000000000507a8750283d4410000000000000000000000000000000000000000000000000507a8670283d42600000000000000000507a87a0283d44d00000000000000000507a8810283d44000000000000000000507a8770283d43100000000000000000507a8750283d43400000000000000000507a86c0283d42c0000000000000000⟩

private def b52r0 : PLift (Batch plan52 52 0 3) := ⟨by decide +kernel⟩
private def b52r1 : PLift (Batch plan52 52 3 1) := ⟨by decide +kernel⟩
private def b52r2 : PLift (Batch plan52 52 4 3) := ⟨by decide +kernel⟩
private def b52r3 : PLift (Batch plan52 52 7 1) := ⟨by decide +kernel⟩
private def b52r4 : PLift (Batch plan52 52 8 3) := ⟨by decide +kernel⟩
private def b52r5 : PLift (Batch plan52 52 11 1) := ⟨by decide +kernel⟩
private def b52r6 : PLift (Batch plan52 52 12 3) := ⟨by decide +kernel⟩
private def b52r7 : PLift (Batch plan52 52 15 1) := ⟨by decide +kernel⟩
private def b52r8 : PLift (Batch plan52 52 16 3) := ⟨by decide +kernel⟩
private def b52r9 : PLift (Batch plan52 52 19 1) := ⟨by decide +kernel⟩
private def b52r10 : PLift (Batch plan52 52 20 3) := ⟨by decide +kernel⟩
private def b52r11 : PLift (Batch plan52 52 23 1) := ⟨by decide +kernel⟩
private def b52r12 : PLift (Batch plan52 52 24 7) := ⟨by decide +kernel⟩
private def b52r13 : PLift (Batch plan52 52 31 1) := ⟨by decide +kernel⟩
private def b52r14 : PLift (Batch plan52 52 32 3) := ⟨by decide +kernel⟩
private def b52r15 : PLift (Batch plan52 52 35 1) := ⟨by decide +kernel⟩
private def b52r16 : PLift (Batch plan52 52 36 3) := ⟨by decide +kernel⟩
private def b52r17 : PLift (Batch plan52 52 39 1) := ⟨by decide +kernel⟩
private def b52r18 : PLift (Batch plan52 52 40 3) := ⟨by decide +kernel⟩
private def b52r19 : PLift (Batch plan52 52 43 1) := ⟨by decide +kernel⟩
private def b52r20 : PLift (Batch plan52 52 44 3) := ⟨by decide +kernel⟩
private def b52r21 : PLift (Batch plan52 52 47 1) := ⟨by decide +kernel⟩
private def b52r22 : PLift (Batch plan52 52 48 3) := ⟨by decide +kernel⟩
private def b52r23 : PLift (Batch plan52 52 51 1) := ⟨by decide +kernel⟩
private def b52r24 : PLift (Batch plan52 52 52 3) := ⟨by decide +kernel⟩
private def b52r25 : PLift (Batch plan52 52 55 1) := ⟨by decide +kernel⟩
private def b52r26 : PLift (Batch plan52 52 56 3) := ⟨by decide +kernel⟩
private def b52r27 : PLift (Batch plan52 52 59 1) := ⟨by decide +kernel⟩
private def b52r28 : PLift (Batch plan52 52 60 3) := ⟨by decide +kernel⟩
private def b52r29 : PLift (Batch plan52 52 63 1) := ⟨by decide +kernel⟩
private def b52r30 : PLift (Batch plan52 52 64 3) := ⟨by decide +kernel⟩
private def b52r31 : PLift (Batch plan52 52 67 1) := ⟨by decide +kernel⟩
private def b52r32 : PLift (Batch plan52 52 68 3) := ⟨by decide +kernel⟩
private def b52r33 : PLift (Batch plan52 52 71 1) := ⟨by decide +kernel⟩
private def b52r34 : PLift (Batch plan52 52 72 3) := ⟨by decide +kernel⟩
private def b52r35 : PLift (Batch plan52 52 75 1) := ⟨by decide +kernel⟩
private def b52r36 : PLift (Batch plan52 52 76 7) := ⟨by decide +kernel⟩
private def b52r37 : PLift (Batch plan52 52 83 1) := ⟨by decide +kernel⟩
private def b52r38 : PLift (Batch plan52 52 84 3) := ⟨by decide +kernel⟩
private def b52r39 : PLift (Batch plan52 52 87 1) := ⟨by decide +kernel⟩
private def b52r40 : PLift (Batch plan52 52 88 3) := ⟨by decide +kernel⟩
private def b52r41 : PLift (Batch plan52 52 91 1) := ⟨by decide +kernel⟩
private def b52r42 : PLift (Batch plan52 52 92 3) := ⟨by decide +kernel⟩
private def b52r43 : PLift (Batch plan52 52 95 1) := ⟨by decide +kernel⟩
private def b52r44 : PLift (Batch plan52 52 96 3) := ⟨by decide +kernel⟩
private def b52r45 : PLift (Batch plan52 52 99 1) := ⟨by decide +kernel⟩
private def b52r46 : PLift (Batch plan52 52 100 3) := ⟨by decide +kernel⟩
private def b52r47 : PLift (Batch plan52 52 103 1) := ⟨by decide +kernel⟩

theorem cert52 : Batch plan52 52 0 (52*plan52.runs) := by
  have h := (join (join (join (join (join b52r0.down (join b52r1.down b52r2.down))
      (join b52r3.down (join b52r4.down b52r5.down)))
     (join (join b52r6.down (join b52r7.down b52r8.down))
      (join b52r9.down (join b52r10.down b52r11.down))))
    (join (join (join b52r12.down (join b52r13.down b52r14.down))
      (join b52r15.down (join b52r16.down b52r17.down)))
     (join (join b52r18.down (join b52r19.down b52r20.down))
      (join b52r21.down (join b52r22.down b52r23.down)))))
   (join (join (join (join b52r24.down (join b52r25.down b52r26.down))
      (join b52r27.down (join b52r28.down b52r29.down)))
     (join (join b52r30.down (join b52r31.down b52r32.down))
      (join b52r33.down (join b52r34.down b52r35.down))))
    (join (join (join b52r36.down (join b52r37.down b52r38.down))
      (join b52r39.down (join b52r40.down b52r41.down)))
     (join (join b52r42.down (join b52r43.down b52r44.down))
      (join b52r45.down (join b52r46.down b52r47.down))))))
  exact h

def plan56 : Plan :=
  ⟨[3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 2853804441600,
    11254155155981, 30, 2,
    0x5140a1a028a050a000000000000000005140a04028a04f9000000000000000005140a07028a050000000000000000000000000000000000000000000000000005140a0f028a0505000000000000000005140a1a028a050c000000000000000005140a12028a0500000000000000000005140a12028a0507000000000000000005140a1a028a050e000000000000000005140a0a028a050600000000000000000000000000000000000000000000000005140a08028a050d000000000000000005140a0a028a0503000000000000000005140a18028a0519000000000000000005140a0b028a0509000000000000000005140a20028a051c000000000000000005140a1b028a051600000000000000000000000000000000000000000000000005140a1d028a0504000000000000000005140a16028a0501000000000000000005140a03028a0506000000000000000005140a0a028a0505000000000000000005140a0a028a04ff000000000000000005140a11028a050100000000000000000000000000000000000000000000000005140a0f028a0506000000000000000005140a11028a0515000000000000000005140a0c028a04ff0000000000000000⟩

private def b56r0 : PLift (Batch plan56 56 0 3) := ⟨by decide +kernel⟩
private def b56r1 : PLift (Batch plan56 56 3 1) := ⟨by decide +kernel⟩
private def b56r2 : PLift (Batch plan56 56 4 3) := ⟨by decide +kernel⟩
private def b56r3 : PLift (Batch plan56 56 7 1) := ⟨by decide +kernel⟩
private def b56r4 : PLift (Batch plan56 56 8 3) := ⟨by decide +kernel⟩
private def b56r5 : PLift (Batch plan56 56 11 1) := ⟨by decide +kernel⟩
private def b56r6 : PLift (Batch plan56 56 12 7) := ⟨by decide +kernel⟩
private def b56r7 : PLift (Batch plan56 56 19 1) := ⟨by decide +kernel⟩
private def b56r8 : PLift (Batch plan56 56 20 3) := ⟨by decide +kernel⟩
private def b56r9 : PLift (Batch plan56 56 23 1) := ⟨by decide +kernel⟩
private def b56r10 : PLift (Batch plan56 56 24 3) := ⟨by decide +kernel⟩
private def b56r11 : PLift (Batch plan56 56 27 1) := ⟨by decide +kernel⟩
private def b56r12 : PLift (Batch plan56 56 28 3) := ⟨by decide +kernel⟩
private def b56r13 : PLift (Batch plan56 56 31 1) := ⟨by decide +kernel⟩
private def b56r14 : PLift (Batch plan56 56 32 3) := ⟨by decide +kernel⟩
private def b56r15 : PLift (Batch plan56 56 35 1) := ⟨by decide +kernel⟩
private def b56r16 : PLift (Batch plan56 56 36 3) := ⟨by decide +kernel⟩
private def b56r17 : PLift (Batch plan56 56 39 1) := ⟨by decide +kernel⟩
private def b56r18 : PLift (Batch plan56 56 40 7) := ⟨by decide +kernel⟩
private def b56r19 : PLift (Batch plan56 56 47 1) := ⟨by decide +kernel⟩
private def b56r20 : PLift (Batch plan56 56 48 3) := ⟨by decide +kernel⟩
private def b56r21 : PLift (Batch plan56 56 51 1) := ⟨by decide +kernel⟩
private def b56r22 : PLift (Batch plan56 56 52 3) := ⟨by decide +kernel⟩
private def b56r23 : PLift (Batch plan56 56 55 1) := ⟨by decide +kernel⟩
private def b56r24 : PLift (Batch plan56 56 56 3) := ⟨by decide +kernel⟩
private def b56r25 : PLift (Batch plan56 56 59 1) := ⟨by decide +kernel⟩
private def b56r26 : PLift (Batch plan56 56 60 3) := ⟨by decide +kernel⟩
private def b56r27 : PLift (Batch plan56 56 63 1) := ⟨by decide +kernel⟩
private def b56r28 : PLift (Batch plan56 56 64 3) := ⟨by decide +kernel⟩
private def b56r29 : PLift (Batch plan56 56 67 1) := ⟨by decide +kernel⟩
private def b56r30 : PLift (Batch plan56 56 68 7) := ⟨by decide +kernel⟩
private def b56r31 : PLift (Batch plan56 56 75 1) := ⟨by decide +kernel⟩
private def b56r32 : PLift (Batch plan56 56 76 3) := ⟨by decide +kernel⟩
private def b56r33 : PLift (Batch plan56 56 79 1) := ⟨by decide +kernel⟩
private def b56r34 : PLift (Batch plan56 56 80 3) := ⟨by decide +kernel⟩
private def b56r35 : PLift (Batch plan56 56 83 1) := ⟨by decide +kernel⟩
private def b56r36 : PLift (Batch plan56 56 84 3) := ⟨by decide +kernel⟩
private def b56r37 : PLift (Batch plan56 56 87 1) := ⟨by decide +kernel⟩
private def b56r38 : PLift (Batch plan56 56 88 3) := ⟨by decide +kernel⟩
private def b56r39 : PLift (Batch plan56 56 91 1) := ⟨by decide +kernel⟩
private def b56r40 : PLift (Batch plan56 56 92 3) := ⟨by decide +kernel⟩
private def b56r41 : PLift (Batch plan56 56 95 1) := ⟨by decide +kernel⟩
private def b56r42 : PLift (Batch plan56 56 96 7) := ⟨by decide +kernel⟩
private def b56r43 : PLift (Batch plan56 56 103 1) := ⟨by decide +kernel⟩
private def b56r44 : PLift (Batch plan56 56 104 3) := ⟨by decide +kernel⟩
private def b56r45 : PLift (Batch plan56 56 107 1) := ⟨by decide +kernel⟩
private def b56r46 : PLift (Batch plan56 56 108 3) := ⟨by decide +kernel⟩
private def b56r47 : PLift (Batch plan56 56 111 1) := ⟨by decide +kernel⟩

theorem cert56 : Batch plan56 56 0 (56*plan56.runs) := by
  have h := (join (join (join (join (join b56r0.down (join b56r1.down b56r2.down))
      (join b56r3.down (join b56r4.down b56r5.down)))
     (join (join b56r6.down (join b56r7.down b56r8.down))
      (join b56r9.down (join b56r10.down b56r11.down))))
    (join (join (join b56r12.down (join b56r13.down b56r14.down))
      (join b56r15.down (join b56r16.down b56r17.down)))
     (join (join b56r18.down (join b56r19.down b56r20.down))
      (join b56r21.down (join b56r22.down b56r23.down)))))
   (join (join (join (join b56r24.down (join b56r25.down b56r26.down))
      (join b56r27.down (join b56r28.down b56r29.down)))
     (join (join b56r30.down (join b56r31.down b56r32.down))
      (join b56r33.down (join b56r34.down b56r35.down))))
    (join (join (join b56r36.down (join b56r37.down b56r38.down))
      (join b56r39.down (join b56r40.down b56r41.down)))
     (join (join b56r42.down (join b56r43.down b56r44.down))
      (join b56r45.down (join b56r46.down b56r47.down))))))
  exact h

end QuadAP.Words
