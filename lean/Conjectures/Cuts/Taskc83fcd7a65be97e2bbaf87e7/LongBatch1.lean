import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The entries store counts of sifted points at run boundaries.
Each run checks its final count and both inequalities at every 64th position.
-/

namespace QuadAP.Words

def plan12 : Plan :=
  ⟨[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3669177139200,
    21128490522723, 47, 6,
    0x1eaff3ae1992a06a14754d200f57f9dd0a3aa691051d53440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eaff3a41992a05c14754d220f57f9cb0a3aa691051d53420000000000000000000000000000000000000000000000001eaff3b81992a06914754d260f57f9da0a3aa696051d534c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eaff3ab1992a06314754d220f57f9dc0a3aa68a051d5349000000000000000000000000000000000000000000000000⟩

private def b12r0 : PLift (Batch plan12 12 0 7) := ⟨by decide +kernel⟩
private def b12r1 : PLift (Batch plan12 12 7 1) := ⟨by decide +kernel⟩
private def b12r2 : PLift (Batch plan12 12 8 1) := ⟨by decide +kernel⟩
private def b12r3 : PLift (Batch plan12 12 9 1) := ⟨by decide +kernel⟩
private def b12r4 : PLift (Batch plan12 12 10 1) := ⟨by decide +kernel⟩
private def b12r5 : PLift (Batch plan12 12 11 1) := ⟨by decide +kernel⟩
private def b12r6 : PLift (Batch plan12 12 12 19) := ⟨by decide +kernel⟩
private def b12r7 : PLift (Batch plan12 12 31 1) := ⟨by decide +kernel⟩
private def b12r8 : PLift (Batch plan12 12 32 1) := ⟨by decide +kernel⟩
private def b12r9 : PLift (Batch plan12 12 33 1) := ⟨by decide +kernel⟩
private def b12r10 : PLift (Batch plan12 12 34 1) := ⟨by decide +kernel⟩
private def b12r11 : PLift (Batch plan12 12 35 1) := ⟨by decide +kernel⟩
private def b12r12 : PLift (Batch plan12 12 36 7) := ⟨by decide +kernel⟩
private def b12r13 : PLift (Batch plan12 12 43 1) := ⟨by decide +kernel⟩
private def b12r14 : PLift (Batch plan12 12 44 1) := ⟨by decide +kernel⟩
private def b12r15 : PLift (Batch plan12 12 45 1) := ⟨by decide +kernel⟩
private def b12r16 : PLift (Batch plan12 12 46 1) := ⟨by decide +kernel⟩
private def b12r17 : PLift (Batch plan12 12 47 1) := ⟨by decide +kernel⟩
private def b12r18 : PLift (Batch plan12 12 48 19) := ⟨by decide +kernel⟩
private def b12r19 : PLift (Batch plan12 12 67 1) := ⟨by decide +kernel⟩
private def b12r20 : PLift (Batch plan12 12 68 1) := ⟨by decide +kernel⟩
private def b12r21 : PLift (Batch plan12 12 69 1) := ⟨by decide +kernel⟩
private def b12r22 : PLift (Batch plan12 12 70 1) := ⟨by decide +kernel⟩
private def b12r23 : PLift (Batch plan12 12 71 1) := ⟨by decide +kernel⟩

theorem cert12 : Batch plan12 12 0 (12*plan12.runs) := by
  have h := (join (join (join (join b12r0.down (join b12r1.down b12r2.down))
     (join b12r3.down (join b12r4.down b12r5.down)))
    (join (join b12r6.down (join b12r7.down b12r8.down))
     (join b12r9.down (join b12r10.down b12r11.down))))
   (join (join (join b12r12.down (join b12r13.down b12r14.down))
     (join b12r15.down (join b12r16.down b12r17.down)))
    (join (join b12r18.down (join b12r19.down b12r20.down))
     (join b12r21.down (join b12r22.down b12r23.down)))))
  exact h

def plan20 : Plan :=
  ⟨[3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3057647616000,
    28903775035085, 42, 4,
    0xf3c1e2a0b6d169b079e0f1503cf0789000000000000000000000000000000000f3c1e300b6d16a3079e0f2f03cf079c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3c1e300b6d16ac079e0f1703cf078c000000000000000000000000000000000f3c1e330b6d16b8079e0f2803cf07a0000000000000000000000000000000000f3c1e3a0b6d16aa079e0f1303cf078a000000000000000000000000000000000f3c1e320b6d16a5079e0f0403cf07850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3c1e380b6d16a5079e0f1c03cf0788000000000000000000000000000000000f3c1e2c0b6d169a079e0f0703cf078500000000000000000000000000000000⟩

private def b20r0 : PLift (Batch plan20 20 0 5) := ⟨by decide +kernel⟩
private def b20r1 : PLift (Batch plan20 20 5 1) := ⟨by decide +kernel⟩
private def b20r2 : PLift (Batch plan20 20 6 1) := ⟨by decide +kernel⟩
private def b20r3 : PLift (Batch plan20 20 7 1) := ⟨by decide +kernel⟩
private def b20r4 : PLift (Batch plan20 20 8 5) := ⟨by decide +kernel⟩
private def b20r5 : PLift (Batch plan20 20 13 1) := ⟨by decide +kernel⟩
private def b20r6 : PLift (Batch plan20 20 14 1) := ⟨by decide +kernel⟩
private def b20r7 : PLift (Batch plan20 20 15 1) := ⟨by decide +kernel⟩
private def b20r8 : PLift (Batch plan20 20 16 13) := ⟨by decide +kernel⟩
private def b20r9 : PLift (Batch plan20 20 29 1) := ⟨by decide +kernel⟩
private def b20r10 : PLift (Batch plan20 20 30 1) := ⟨by decide +kernel⟩
private def b20r11 : PLift (Batch plan20 20 31 1) := ⟨by decide +kernel⟩
private def b20r12 : PLift (Batch plan20 20 32 5) := ⟨by decide +kernel⟩
private def b20r13 : PLift (Batch plan20 20 37 1) := ⟨by decide +kernel⟩
private def b20r14 : PLift (Batch plan20 20 38 1) := ⟨by decide +kernel⟩
private def b20r15 : PLift (Batch plan20 20 39 1) := ⟨by decide +kernel⟩
private def b20r16 : PLift (Batch plan20 20 40 5) := ⟨by decide +kernel⟩
private def b20r17 : PLift (Batch plan20 20 45 1) := ⟨by decide +kernel⟩
private def b20r18 : PLift (Batch plan20 20 46 1) := ⟨by decide +kernel⟩
private def b20r19 : PLift (Batch plan20 20 47 1) := ⟨by decide +kernel⟩
private def b20r20 : PLift (Batch plan20 20 48 5) := ⟨by decide +kernel⟩
private def b20r21 : PLift (Batch plan20 20 53 1) := ⟨by decide +kernel⟩
private def b20r22 : PLift (Batch plan20 20 54 1) := ⟨by decide +kernel⟩
private def b20r23 : PLift (Batch plan20 20 55 1) := ⟨by decide +kernel⟩
private def b20r24 : PLift (Batch plan20 20 56 13) := ⟨by decide +kernel⟩
private def b20r25 : PLift (Batch plan20 20 69 1) := ⟨by decide +kernel⟩
private def b20r26 : PLift (Batch plan20 20 70 1) := ⟨by decide +kernel⟩
private def b20r27 : PLift (Batch plan20 20 71 1) := ⟨by decide +kernel⟩
private def b20r28 : PLift (Batch plan20 20 72 5) := ⟨by decide +kernel⟩
private def b20r29 : PLift (Batch plan20 20 77 1) := ⟨by decide +kernel⟩
private def b20r30 : PLift (Batch plan20 20 78 1) := ⟨by decide +kernel⟩
private def b20r31 : PLift (Batch plan20 20 79 1) := ⟨by decide +kernel⟩

theorem cert20 : Batch plan20 20 0 (20*plan20.runs) := by
  have h := (join (join (join (join (join b20r0.down b20r1.down) (join b20r2.down b20r3.down))
     (join (join b20r4.down b20r5.down) (join b20r6.down b20r7.down)))
    (join (join (join b20r8.down b20r9.down) (join b20r10.down b20r11.down))
     (join (join b20r12.down b20r13.down) (join b20r14.down b20r15.down))))
   (join (join (join (join b20r16.down b20r17.down) (join b20r18.down b20r19.down))
     (join (join b20r20.down b20r21.down) (join b20r22.down b20r23.down)))
    (join (join (join b20r24.down b20r25.down) (join b20r26.down b20r27.down))
     (join (join b20r28.down b20r29.down) (join b20r30.down b20r31.down)))))
  exact h

def plan24 : Plan :=
  ⟨[5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41], 131710070791, 3669177139200,
    35918433888629, 45, 5,
    0x187c0c02139670050eb0d40109cb381104e59c17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187c0bf5139670040eb0d40d09cb380c04e59bfc0000000000000000000000000000000000000000187c0bf713966ff20eb0d3fc09cb37ff04e59c01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187c0bec13966ff10eb0d3e409cb380104e59bf60000000000000000000000000000000000000000187c0bd113966fe60eb0d3e909cb37de04e59bf6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187c0be713966fed0eb0d3e909cb37e904e59bf70000000000000000000000000000000000000000187c0bf213966ff40eb0d3fc09cb37f304e59bfb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187c0bf513966fed0eb0d40209cb37fd04e59c0b0000000000000000000000000000000000000000⟩

private def b24r0 : PLift (Batch plan24 24 0 6) := ⟨by decide +kernel⟩
private def b24r1 : PLift (Batch plan24 24 6 1) := ⟨by decide +kernel⟩
private def b24r2 : PLift (Batch plan24 24 7 1) := ⟨by decide +kernel⟩
private def b24r3 : PLift (Batch plan24 24 8 1) := ⟨by decide +kernel⟩
private def b24r4 : PLift (Batch plan24 24 9 1) := ⟨by decide +kernel⟩
private def b24r5 : PLift (Batch plan24 24 10 16) := ⟨by decide +kernel⟩
private def b24r6 : PLift (Batch plan24 24 26 1) := ⟨by decide +kernel⟩
private def b24r7 : PLift (Batch plan24 24 27 1) := ⟨by decide +kernel⟩
private def b24r8 : PLift (Batch plan24 24 28 1) := ⟨by decide +kernel⟩
private def b24r9 : PLift (Batch plan24 24 29 1) := ⟨by decide +kernel⟩
private def b24r10 : PLift (Batch plan24 24 30 6) := ⟨by decide +kernel⟩
private def b24r11 : PLift (Batch plan24 24 36 1) := ⟨by decide +kernel⟩
private def b24r12 : PLift (Batch plan24 24 37 1) := ⟨by decide +kernel⟩
private def b24r13 : PLift (Batch plan24 24 38 1) := ⟨by decide +kernel⟩
private def b24r14 : PLift (Batch plan24 24 39 1) := ⟨by decide +kernel⟩
private def b24r15 : PLift (Batch plan24 24 40 16) := ⟨by decide +kernel⟩
private def b24r16 : PLift (Batch plan24 24 56 1) := ⟨by decide +kernel⟩
private def b24r17 : PLift (Batch plan24 24 57 1) := ⟨by decide +kernel⟩
private def b24r18 : PLift (Batch plan24 24 58 1) := ⟨by decide +kernel⟩
private def b24r19 : PLift (Batch plan24 24 59 1) := ⟨by decide +kernel⟩
private def b24r20 : PLift (Batch plan24 24 60 6) := ⟨by decide +kernel⟩
private def b24r21 : PLift (Batch plan24 24 66 1) := ⟨by decide +kernel⟩
private def b24r22 : PLift (Batch plan24 24 67 1) := ⟨by decide +kernel⟩
private def b24r23 : PLift (Batch plan24 24 68 1) := ⟨by decide +kernel⟩
private def b24r24 : PLift (Batch plan24 24 69 1) := ⟨by decide +kernel⟩
private def b24r25 : PLift (Batch plan24 24 70 16) := ⟨by decide +kernel⟩
private def b24r26 : PLift (Batch plan24 24 86 1) := ⟨by decide +kernel⟩
private def b24r27 : PLift (Batch plan24 24 87 1) := ⟨by decide +kernel⟩
private def b24r28 : PLift (Batch plan24 24 88 1) := ⟨by decide +kernel⟩
private def b24r29 : PLift (Batch plan24 24 89 1) := ⟨by decide +kernel⟩
private def b24r30 : PLift (Batch plan24 24 90 6) := ⟨by decide +kernel⟩
private def b24r31 : PLift (Batch plan24 24 96 1) := ⟨by decide +kernel⟩
private def b24r32 : PLift (Batch plan24 24 97 1) := ⟨by decide +kernel⟩
private def b24r33 : PLift (Batch plan24 24 98 1) := ⟨by decide +kernel⟩
private def b24r34 : PLift (Batch plan24 24 99 1) := ⟨by decide +kernel⟩
private def b24r35 : PLift (Batch plan24 24 100 16) := ⟨by decide +kernel⟩
private def b24r36 : PLift (Batch plan24 24 116 1) := ⟨by decide +kernel⟩
private def b24r37 : PLift (Batch plan24 24 117 1) := ⟨by decide +kernel⟩
private def b24r38 : PLift (Batch plan24 24 118 1) := ⟨by decide +kernel⟩
private def b24r39 : PLift (Batch plan24 24 119 1) := ⟨by decide +kernel⟩

theorem cert24 : Batch plan24 24 0 (24*plan24.runs) := by
  have h := (join (join (join (join (join b24r0.down b24r1.down)
      (join b24r2.down (join b24r3.down b24r4.down)))
     (join (join b24r5.down b24r6.down)
      (join b24r7.down (join b24r8.down b24r9.down))))
    (join (join (join b24r10.down b24r11.down)
      (join b24r12.down (join b24r13.down b24r14.down)))
     (join (join b24r15.down b24r16.down)
      (join b24r17.down (join b24r18.down b24r19.down)))))
   (join (join (join (join b24r20.down b24r21.down)
      (join b24r22.down (join b24r23.down b24r24.down)))
     (join (join b24r25.down b24r26.down)
      (join b24r27.down (join b24r28.down b24r29.down))))
    (join (join (join b24r30.down b24r31.down)
      (join b24r32.down (join b24r33.down b24r34.down)))
     (join (join b24r35.down b24r36.down)
      (join b24r37.down (join b24r38.down b24r39.down))))))
  exact h

end QuadAP.Words
