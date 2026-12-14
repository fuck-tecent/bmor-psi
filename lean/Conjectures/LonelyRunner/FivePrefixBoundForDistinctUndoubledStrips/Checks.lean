import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Compute

namespace Grid443

/- Each lemma checks seven consecutive blocks of the third strip, with
   one block of the second strip fixed. Splitting the checks keeps
   the memory needed for a single reduction bounded. -/
theorem startCheck (f : Nat → Bool) : every f 0 = true := rfl

theorem joinCheck {f : Nat → Bool} {n : Nat} (h : every f n = true)
    (k : f n = true) : every f (n+1) = true := by
  rw [every, h, k]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_0 : sectionOK 0 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_1 : sectionOK 0 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_2 : sectionOK 0 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_3 : sectionOK 0 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_4 : sectionOK 0 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_5 : sectionOK 0 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_6 : sectionOK 0 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c0_7 : sectionOK 0 7 = true := by decide +kernel
theorem row0 : every (sectionOK 0) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 0)) c0_0) c0_1) c0_2) c0_3) c0_4) c0_5) c0_6) c0_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_0 : sectionOK 1 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_1 : sectionOK 1 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_2 : sectionOK 1 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_3 : sectionOK 1 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_4 : sectionOK 1 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_5 : sectionOK 1 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_6 : sectionOK 1 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c1_7 : sectionOK 1 7 = true := by decide +kernel
theorem row1 : every (sectionOK 1) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 1)) c1_0) c1_1) c1_2) c1_3) c1_4) c1_5) c1_6) c1_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_0 : sectionOK 2 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_1 : sectionOK 2 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_2 : sectionOK 2 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_3 : sectionOK 2 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_4 : sectionOK 2 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_5 : sectionOK 2 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_6 : sectionOK 2 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c2_7 : sectionOK 2 7 = true := by decide +kernel
theorem row2 : every (sectionOK 2) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 2)) c2_0) c2_1) c2_2) c2_3) c2_4) c2_5) c2_6) c2_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_0 : sectionOK 3 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_1 : sectionOK 3 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_2 : sectionOK 3 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_3 : sectionOK 3 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_4 : sectionOK 3 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_5 : sectionOK 3 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_6 : sectionOK 3 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c3_7 : sectionOK 3 7 = true := by decide +kernel
theorem row3 : every (sectionOK 3) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 3)) c3_0) c3_1) c3_2) c3_3) c3_4) c3_5) c3_6) c3_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_0 : sectionOK 4 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_1 : sectionOK 4 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_2 : sectionOK 4 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_3 : sectionOK 4 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_4 : sectionOK 4 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_5 : sectionOK 4 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_6 : sectionOK 4 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c4_7 : sectionOK 4 7 = true := by decide +kernel
theorem row4 : every (sectionOK 4) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 4)) c4_0) c4_1) c4_2) c4_3) c4_4) c4_5) c4_6) c4_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_0 : sectionOK 5 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_1 : sectionOK 5 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_2 : sectionOK 5 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_3 : sectionOK 5 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_4 : sectionOK 5 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_5 : sectionOK 5 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_6 : sectionOK 5 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c5_7 : sectionOK 5 7 = true := by decide +kernel
theorem row5 : every (sectionOK 5) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 5)) c5_0) c5_1) c5_2) c5_3) c5_4) c5_5) c5_6) c5_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_0 : sectionOK 6 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_1 : sectionOK 6 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_2 : sectionOK 6 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_3 : sectionOK 6 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_4 : sectionOK 6 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_5 : sectionOK 6 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_6 : sectionOK 6 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c6_7 : sectionOK 6 7 = true := by decide +kernel
theorem row6 : every (sectionOK 6) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 6)) c6_0) c6_1) c6_2) c6_3) c6_4) c6_5) c6_6) c6_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_0 : sectionOK 7 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_1 : sectionOK 7 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_2 : sectionOK 7 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_3 : sectionOK 7 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_4 : sectionOK 7 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_5 : sectionOK 7 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_6 : sectionOK 7 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c7_7 : sectionOK 7 7 = true := by decide +kernel
theorem row7 : every (sectionOK 7) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 7)) c7_0) c7_1) c7_2) c7_3) c7_4) c7_5) c7_6) c7_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_0 : sectionOK 8 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_1 : sectionOK 8 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_2 : sectionOK 8 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_3 : sectionOK 8 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_4 : sectionOK 8 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_5 : sectionOK 8 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_6 : sectionOK 8 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c8_7 : sectionOK 8 7 = true := by decide +kernel
theorem row8 : every (sectionOK 8) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 8)) c8_0) c8_1) c8_2) c8_3) c8_4) c8_5) c8_6) c8_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_0 : sectionOK 9 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_1 : sectionOK 9 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_2 : sectionOK 9 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_3 : sectionOK 9 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_4 : sectionOK 9 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_5 : sectionOK 9 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_6 : sectionOK 9 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c9_7 : sectionOK 9 7 = true := by decide +kernel
theorem row9 : every (sectionOK 9) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 9)) c9_0) c9_1) c9_2) c9_3) c9_4) c9_5) c9_6) c9_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_0 : sectionOK 10 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_1 : sectionOK 10 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_2 : sectionOK 10 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_3 : sectionOK 10 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_4 : sectionOK 10 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_5 : sectionOK 10 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_6 : sectionOK 10 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c10_7 : sectionOK 10 7 = true := by decide +kernel
theorem row10 : every (sectionOK 10) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 10)) c10_0) c10_1) c10_2) c10_3) c10_4) c10_5) c10_6) c10_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_0 : sectionOK 11 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_1 : sectionOK 11 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_2 : sectionOK 11 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_3 : sectionOK 11 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_4 : sectionOK 11 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_5 : sectionOK 11 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_6 : sectionOK 11 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c11_7 : sectionOK 11 7 = true := by decide +kernel
theorem row11 : every (sectionOK 11) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 11)) c11_0) c11_1) c11_2) c11_3) c11_4) c11_5) c11_6) c11_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_0 : sectionOK 12 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_1 : sectionOK 12 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_2 : sectionOK 12 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_3 : sectionOK 12 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_4 : sectionOK 12 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_5 : sectionOK 12 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_6 : sectionOK 12 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c12_7 : sectionOK 12 7 = true := by decide +kernel
theorem row12 : every (sectionOK 12) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 12)) c12_0) c12_1) c12_2) c12_3) c12_4) c12_5) c12_6) c12_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_0 : sectionOK 13 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_1 : sectionOK 13 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_2 : sectionOK 13 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_3 : sectionOK 13 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_4 : sectionOK 13 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_5 : sectionOK 13 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_6 : sectionOK 13 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c13_7 : sectionOK 13 7 = true := by decide +kernel
theorem row13 : every (sectionOK 13) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 13)) c13_0) c13_1) c13_2) c13_3) c13_4) c13_5) c13_6) c13_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_0 : sectionOK 14 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_1 : sectionOK 14 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_2 : sectionOK 14 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_3 : sectionOK 14 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_4 : sectionOK 14 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_5 : sectionOK 14 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_6 : sectionOK 14 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c14_7 : sectionOK 14 7 = true := by decide +kernel
theorem row14 : every (sectionOK 14) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 14)) c14_0) c14_1) c14_2) c14_3) c14_4) c14_5) c14_6) c14_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_0 : sectionOK 15 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_1 : sectionOK 15 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_2 : sectionOK 15 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_3 : sectionOK 15 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_4 : sectionOK 15 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_5 : sectionOK 15 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_6 : sectionOK 15 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c15_7 : sectionOK 15 7 = true := by decide +kernel
theorem row15 : every (sectionOK 15) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 15)) c15_0) c15_1) c15_2) c15_3) c15_4) c15_5) c15_6) c15_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_0 : sectionOK 16 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_1 : sectionOK 16 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_2 : sectionOK 16 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_3 : sectionOK 16 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_4 : sectionOK 16 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_5 : sectionOK 16 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_6 : sectionOK 16 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c16_7 : sectionOK 16 7 = true := by decide +kernel
theorem row16 : every (sectionOK 16) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 16)) c16_0) c16_1) c16_2) c16_3) c16_4) c16_5) c16_6) c16_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_0 : sectionOK 17 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_1 : sectionOK 17 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_2 : sectionOK 17 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_3 : sectionOK 17 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_4 : sectionOK 17 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_5 : sectionOK 17 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_6 : sectionOK 17 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c17_7 : sectionOK 17 7 = true := by decide +kernel
theorem row17 : every (sectionOK 17) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 17)) c17_0) c17_1) c17_2) c17_3) c17_4) c17_5) c17_6) c17_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_0 : sectionOK 18 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_1 : sectionOK 18 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_2 : sectionOK 18 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_3 : sectionOK 18 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_4 : sectionOK 18 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_5 : sectionOK 18 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_6 : sectionOK 18 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c18_7 : sectionOK 18 7 = true := by decide +kernel
theorem row18 : every (sectionOK 18) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 18)) c18_0) c18_1) c18_2) c18_3) c18_4) c18_5) c18_6) c18_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_0 : sectionOK 19 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_1 : sectionOK 19 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_2 : sectionOK 19 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_3 : sectionOK 19 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_4 : sectionOK 19 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_5 : sectionOK 19 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_6 : sectionOK 19 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c19_7 : sectionOK 19 7 = true := by decide +kernel
theorem row19 : every (sectionOK 19) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 19)) c19_0) c19_1) c19_2) c19_3) c19_4) c19_5) c19_6) c19_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_0 : sectionOK 20 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_1 : sectionOK 20 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_2 : sectionOK 20 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_3 : sectionOK 20 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_4 : sectionOK 20 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_5 : sectionOK 20 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_6 : sectionOK 20 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c20_7 : sectionOK 20 7 = true := by decide +kernel
theorem row20 : every (sectionOK 20) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 20)) c20_0) c20_1) c20_2) c20_3) c20_4) c20_5) c20_6) c20_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_0 : sectionOK 21 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_1 : sectionOK 21 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_2 : sectionOK 21 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_3 : sectionOK 21 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_4 : sectionOK 21 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_5 : sectionOK 21 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_6 : sectionOK 21 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c21_7 : sectionOK 21 7 = true := by decide +kernel
theorem row21 : every (sectionOK 21) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 21)) c21_0) c21_1) c21_2) c21_3) c21_4) c21_5) c21_6) c21_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_0 : sectionOK 22 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_1 : sectionOK 22 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_2 : sectionOK 22 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_3 : sectionOK 22 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_4 : sectionOK 22 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_5 : sectionOK 22 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_6 : sectionOK 22 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c22_7 : sectionOK 22 7 = true := by decide +kernel
theorem row22 : every (sectionOK 22) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 22)) c22_0) c22_1) c22_2) c22_3) c22_4) c22_5) c22_6) c22_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_0 : sectionOK 23 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_1 : sectionOK 23 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_2 : sectionOK 23 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_3 : sectionOK 23 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_4 : sectionOK 23 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_5 : sectionOK 23 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_6 : sectionOK 23 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c23_7 : sectionOK 23 7 = true := by decide +kernel
theorem row23 : every (sectionOK 23) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 23)) c23_0) c23_1) c23_2) c23_3) c23_4) c23_5) c23_6) c23_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_0 : sectionOK 24 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_1 : sectionOK 24 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_2 : sectionOK 24 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_3 : sectionOK 24 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_4 : sectionOK 24 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_5 : sectionOK 24 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_6 : sectionOK 24 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c24_7 : sectionOK 24 7 = true := by decide +kernel
theorem row24 : every (sectionOK 24) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 24)) c24_0) c24_1) c24_2) c24_3) c24_4) c24_5) c24_6) c24_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_0 : sectionOK 25 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_1 : sectionOK 25 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_2 : sectionOK 25 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_3 : sectionOK 25 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_4 : sectionOK 25 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_5 : sectionOK 25 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_6 : sectionOK 25 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c25_7 : sectionOK 25 7 = true := by decide +kernel
theorem row25 : every (sectionOK 25) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 25)) c25_0) c25_1) c25_2) c25_3) c25_4) c25_5) c25_6) c25_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_0 : sectionOK 26 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_1 : sectionOK 26 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_2 : sectionOK 26 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_3 : sectionOK 26 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_4 : sectionOK 26 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_5 : sectionOK 26 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_6 : sectionOK 26 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c26_7 : sectionOK 26 7 = true := by decide +kernel
theorem row26 : every (sectionOK 26) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 26)) c26_0) c26_1) c26_2) c26_3) c26_4) c26_5) c26_6) c26_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_0 : sectionOK 27 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_1 : sectionOK 27 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_2 : sectionOK 27 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_3 : sectionOK 27 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_4 : sectionOK 27 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_5 : sectionOK 27 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_6 : sectionOK 27 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c27_7 : sectionOK 27 7 = true := by decide +kernel
theorem row27 : every (sectionOK 27) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 27)) c27_0) c27_1) c27_2) c27_3) c27_4) c27_5) c27_6) c27_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_0 : sectionOK 28 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_1 : sectionOK 28 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_2 : sectionOK 28 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_3 : sectionOK 28 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_4 : sectionOK 28 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_5 : sectionOK 28 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_6 : sectionOK 28 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c28_7 : sectionOK 28 7 = true := by decide +kernel
theorem row28 : every (sectionOK 28) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 28)) c28_0) c28_1) c28_2) c28_3) c28_4) c28_5) c28_6) c28_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_0 : sectionOK 29 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_1 : sectionOK 29 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_2 : sectionOK 29 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_3 : sectionOK 29 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_4 : sectionOK 29 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_5 : sectionOK 29 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_6 : sectionOK 29 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c29_7 : sectionOK 29 7 = true := by decide +kernel
theorem row29 : every (sectionOK 29) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 29)) c29_0) c29_1) c29_2) c29_3) c29_4) c29_5) c29_6) c29_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_0 : sectionOK 30 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_1 : sectionOK 30 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_2 : sectionOK 30 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_3 : sectionOK 30 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_4 : sectionOK 30 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_5 : sectionOK 30 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_6 : sectionOK 30 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c30_7 : sectionOK 30 7 = true := by decide +kernel
theorem row30 : every (sectionOK 30) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 30)) c30_0) c30_1) c30_2) c30_3) c30_4) c30_5) c30_6) c30_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_0 : sectionOK 31 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_1 : sectionOK 31 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_2 : sectionOK 31 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_3 : sectionOK 31 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_4 : sectionOK 31 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_5 : sectionOK 31 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_6 : sectionOK 31 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c31_7 : sectionOK 31 7 = true := by decide +kernel
theorem row31 : every (sectionOK 31) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 31)) c31_0) c31_1) c31_2) c31_3) c31_4) c31_5) c31_6) c31_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_0 : sectionOK 32 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_1 : sectionOK 32 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_2 : sectionOK 32 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_3 : sectionOK 32 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_4 : sectionOK 32 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_5 : sectionOK 32 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_6 : sectionOK 32 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c32_7 : sectionOK 32 7 = true := by decide +kernel
theorem row32 : every (sectionOK 32) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 32)) c32_0) c32_1) c32_2) c32_3) c32_4) c32_5) c32_6) c32_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_0 : sectionOK 33 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_1 : sectionOK 33 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_2 : sectionOK 33 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_3 : sectionOK 33 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_4 : sectionOK 33 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_5 : sectionOK 33 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_6 : sectionOK 33 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c33_7 : sectionOK 33 7 = true := by decide +kernel
theorem row33 : every (sectionOK 33) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 33)) c33_0) c33_1) c33_2) c33_3) c33_4) c33_5) c33_6) c33_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_0 : sectionOK 34 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_1 : sectionOK 34 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_2 : sectionOK 34 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_3 : sectionOK 34 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_4 : sectionOK 34 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_5 : sectionOK 34 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_6 : sectionOK 34 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c34_7 : sectionOK 34 7 = true := by decide +kernel
theorem row34 : every (sectionOK 34) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 34)) c34_0) c34_1) c34_2) c34_3) c34_4) c34_5) c34_6) c34_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_0 : sectionOK 35 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_1 : sectionOK 35 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_2 : sectionOK 35 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_3 : sectionOK 35 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_4 : sectionOK 35 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_5 : sectionOK 35 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_6 : sectionOK 35 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c35_7 : sectionOK 35 7 = true := by decide +kernel
theorem row35 : every (sectionOK 35) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 35)) c35_0) c35_1) c35_2) c35_3) c35_4) c35_5) c35_6) c35_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_0 : sectionOK 36 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_1 : sectionOK 36 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_2 : sectionOK 36 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_3 : sectionOK 36 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_4 : sectionOK 36 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_5 : sectionOK 36 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_6 : sectionOK 36 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c36_7 : sectionOK 36 7 = true := by decide +kernel
theorem row36 : every (sectionOK 36) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 36)) c36_0) c36_1) c36_2) c36_3) c36_4) c36_5) c36_6) c36_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_0 : sectionOK 37 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_1 : sectionOK 37 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_2 : sectionOK 37 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_3 : sectionOK 37 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_4 : sectionOK 37 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_5 : sectionOK 37 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_6 : sectionOK 37 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c37_7 : sectionOK 37 7 = true := by decide +kernel
theorem row37 : every (sectionOK 37) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 37)) c37_0) c37_1) c37_2) c37_3) c37_4) c37_5) c37_6) c37_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_0 : sectionOK 38 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_1 : sectionOK 38 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_2 : sectionOK 38 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_3 : sectionOK 38 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_4 : sectionOK 38 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_5 : sectionOK 38 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_6 : sectionOK 38 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c38_7 : sectionOK 38 7 = true := by decide +kernel
theorem row38 : every (sectionOK 38) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 38)) c38_0) c38_1) c38_2) c38_3) c38_4) c38_5) c38_6) c38_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_0 : sectionOK 39 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_1 : sectionOK 39 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_2 : sectionOK 39 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_3 : sectionOK 39 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_4 : sectionOK 39 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_5 : sectionOK 39 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_6 : sectionOK 39 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c39_7 : sectionOK 39 7 = true := by decide +kernel
theorem row39 : every (sectionOK 39) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 39)) c39_0) c39_1) c39_2) c39_3) c39_4) c39_5) c39_6) c39_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_0 : sectionOK 40 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_1 : sectionOK 40 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_2 : sectionOK 40 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_3 : sectionOK 40 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_4 : sectionOK 40 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_5 : sectionOK 40 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_6 : sectionOK 40 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c40_7 : sectionOK 40 7 = true := by decide +kernel
theorem row40 : every (sectionOK 40) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 40)) c40_0) c40_1) c40_2) c40_3) c40_4) c40_5) c40_6) c40_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_0 : sectionOK 41 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_1 : sectionOK 41 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_2 : sectionOK 41 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_3 : sectionOK 41 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_4 : sectionOK 41 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_5 : sectionOK 41 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_6 : sectionOK 41 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c41_7 : sectionOK 41 7 = true := by decide +kernel
theorem row41 : every (sectionOK 41) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 41)) c41_0) c41_1) c41_2) c41_3) c41_4) c41_5) c41_6) c41_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_0 : sectionOK 42 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_1 : sectionOK 42 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_2 : sectionOK 42 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_3 : sectionOK 42 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_4 : sectionOK 42 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_5 : sectionOK 42 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_6 : sectionOK 42 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c42_7 : sectionOK 42 7 = true := by decide +kernel
theorem row42 : every (sectionOK 42) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 42)) c42_0) c42_1) c42_2) c42_3) c42_4) c42_5) c42_6) c42_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_0 : sectionOK 43 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_1 : sectionOK 43 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_2 : sectionOK 43 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_3 : sectionOK 43 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_4 : sectionOK 43 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_5 : sectionOK 43 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_6 : sectionOK 43 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c43_7 : sectionOK 43 7 = true := by decide +kernel
theorem row43 : every (sectionOK 43) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 43)) c43_0) c43_1) c43_2) c43_3) c43_4) c43_5) c43_6) c43_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_0 : sectionOK 44 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_1 : sectionOK 44 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_2 : sectionOK 44 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_3 : sectionOK 44 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_4 : sectionOK 44 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_5 : sectionOK 44 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_6 : sectionOK 44 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c44_7 : sectionOK 44 7 = true := by decide +kernel
theorem row44 : every (sectionOK 44) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 44)) c44_0) c44_1) c44_2) c44_3) c44_4) c44_5) c44_6) c44_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_0 : sectionOK 45 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_1 : sectionOK 45 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_2 : sectionOK 45 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_3 : sectionOK 45 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_4 : sectionOK 45 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_5 : sectionOK 45 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_6 : sectionOK 45 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c45_7 : sectionOK 45 7 = true := by decide +kernel
theorem row45 : every (sectionOK 45) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 45)) c45_0) c45_1) c45_2) c45_3) c45_4) c45_5) c45_6) c45_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_0 : sectionOK 46 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_1 : sectionOK 46 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_2 : sectionOK 46 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_3 : sectionOK 46 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_4 : sectionOK 46 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_5 : sectionOK 46 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_6 : sectionOK 46 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c46_7 : sectionOK 46 7 = true := by decide +kernel
theorem row46 : every (sectionOK 46) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 46)) c46_0) c46_1) c46_2) c46_3) c46_4) c46_5) c46_6) c46_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_0 : sectionOK 47 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_1 : sectionOK 47 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_2 : sectionOK 47 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_3 : sectionOK 47 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_4 : sectionOK 47 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_5 : sectionOK 47 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_6 : sectionOK 47 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c47_7 : sectionOK 47 7 = true := by decide +kernel
theorem row47 : every (sectionOK 47) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 47)) c47_0) c47_1) c47_2) c47_3) c47_4) c47_5) c47_6) c47_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_0 : sectionOK 48 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_1 : sectionOK 48 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_2 : sectionOK 48 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_3 : sectionOK 48 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_4 : sectionOK 48 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_5 : sectionOK 48 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_6 : sectionOK 48 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c48_7 : sectionOK 48 7 = true := by decide +kernel
theorem row48 : every (sectionOK 48) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 48)) c48_0) c48_1) c48_2) c48_3) c48_4) c48_5) c48_6) c48_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_0 : sectionOK 49 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_1 : sectionOK 49 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_2 : sectionOK 49 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_3 : sectionOK 49 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_4 : sectionOK 49 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_5 : sectionOK 49 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_6 : sectionOK 49 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c49_7 : sectionOK 49 7 = true := by decide +kernel
theorem row49 : every (sectionOK 49) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 49)) c49_0) c49_1) c49_2) c49_3) c49_4) c49_5) c49_6) c49_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_0 : sectionOK 50 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_1 : sectionOK 50 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_2 : sectionOK 50 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_3 : sectionOK 50 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_4 : sectionOK 50 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_5 : sectionOK 50 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_6 : sectionOK 50 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c50_7 : sectionOK 50 7 = true := by decide +kernel
theorem row50 : every (sectionOK 50) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 50)) c50_0) c50_1) c50_2) c50_3) c50_4) c50_5) c50_6) c50_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_0 : sectionOK 51 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_1 : sectionOK 51 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_2 : sectionOK 51 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_3 : sectionOK 51 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_4 : sectionOK 51 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_5 : sectionOK 51 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_6 : sectionOK 51 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c51_7 : sectionOK 51 7 = true := by decide +kernel
theorem row51 : every (sectionOK 51) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 51)) c51_0) c51_1) c51_2) c51_3) c51_4) c51_5) c51_6) c51_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_0 : sectionOK 52 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_1 : sectionOK 52 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_2 : sectionOK 52 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_3 : sectionOK 52 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_4 : sectionOK 52 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_5 : sectionOK 52 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_6 : sectionOK 52 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c52_7 : sectionOK 52 7 = true := by decide +kernel
theorem row52 : every (sectionOK 52) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 52)) c52_0) c52_1) c52_2) c52_3) c52_4) c52_5) c52_6) c52_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_0 : sectionOK 53 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_1 : sectionOK 53 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_2 : sectionOK 53 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_3 : sectionOK 53 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_4 : sectionOK 53 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_5 : sectionOK 53 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_6 : sectionOK 53 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c53_7 : sectionOK 53 7 = true := by decide +kernel
theorem row53 : every (sectionOK 53) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 53)) c53_0) c53_1) c53_2) c53_3) c53_4) c53_5) c53_6) c53_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_0 : sectionOK 54 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_1 : sectionOK 54 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_2 : sectionOK 54 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_3 : sectionOK 54 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_4 : sectionOK 54 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_5 : sectionOK 54 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_6 : sectionOK 54 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c54_7 : sectionOK 54 7 = true := by decide +kernel
theorem row54 : every (sectionOK 54) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 54)) c54_0) c54_1) c54_2) c54_3) c54_4) c54_5) c54_6) c54_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_0 : sectionOK 55 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_1 : sectionOK 55 1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_2 : sectionOK 55 2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_3 : sectionOK 55 3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_4 : sectionOK 55 4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_5 : sectionOK 55 5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_6 : sectionOK 55 6 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem c55_7 : sectionOK 55 7 = true := by decide +kernel
theorem row55 : every (sectionOK 55) 8 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (sectionOK 55)) c55_0) c55_1) c55_2) c55_3) c55_4) c55_5) c55_6) c55_7

theorem checked : every (fun a => every (sectionOK a) 8) 56 = true :=
  joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (joinCheck (startCheck (fun a => every (sectionOK a) 8)) row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15) row16) row17) row18) row19) row20) row21) row22) row23) row24) row25) row26) row27) row28) row29) row30) row31) row32) row33) row34) row35) row36) row37) row38) row39) row40) row41) row42) row43) row44) row45) row46) row47) row48) row49) row50) row51) row52) row53) row54) row55

end Grid443
