import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Calc85B
namespace O08DMod85.Q85
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c60 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c61 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c62 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c63 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y3 : ℕ → ℕ
  | 0 => p3c0.1
  | 1 => p3c1.1
  | 2 => p3c2.1
  | 3 => p3c3.1
  | 4 => p3c4.1
  | 5 => p3c5.1
  | 6 => p3c6.1
  | 7 => p3c7.1
  | 8 => p3c8.1
  | 9 => p3c9.1
  | 10 => p3c10.1
  | 11 => p3c11.1
  | 12 => p3c12.1
  | 13 => p3c13.1
  | 14 => p3c14.1
  | 15 => p3c15.1
  | 16 => p3c16.1
  | 17 => p3c17.1
  | 18 => p3c18.1
  | 19 => p3c19.1
  | 20 => p3c20.1
  | 21 => p3c21.1
  | 22 => p3c22.1
  | 23 => p3c23.1
  | 24 => p3c24.1
  | 25 => p3c25.1
  | 26 => p3c26.1
  | 27 => p3c27.1
  | 28 => p3c28.1
  | 29 => p3c29.1
  | 30 => p3c30.1
  | 31 => p3c31.1
  | 32 => p3c32.1
  | 33 => p3c33.1
  | 34 => p3c34.1
  | 35 => p3c35.1
  | 36 => p3c36.1
  | 37 => p3c37.1
  | 38 => p3c38.1
  | 39 => p3c39.1
  | 40 => p3c40.1
  | 41 => p3c41.1
  | 42 => p3c42.1
  | 43 => p3c43.1
  | 44 => p3c44.1
  | 45 => p3c45.1
  | 46 => p3c46.1
  | 47 => p3c47.1
  | 48 => p3c48.1
  | 49 => p3c49.1
  | 50 => p3c50.1
  | 51 => p3c51.1
  | 52 => p3c52.1
  | 53 => p3c53.1
  | 54 => p3c54.1
  | 55 => p3c55.1
  | 56 => p3c56.1
  | 57 => p3c57.1
  | 58 => p3c58.1
  | 59 => p3c59.1
  | 60 => p3c60.1
  | 61 => p3c61.1
  | 62 => p3c62.1
  | 63 => p3c63.1
  | _ => 0
theorem halfGood3 : O08DHalf.Good G halfPlan 3 (lenBits 3) y3 := by
  apply O08DHalf.next halfSpec y1 y2 y3 (O08DHalf.good_le halfGood1 (by decide : lenBits 3 ≤ lenBits 2)) (O08DHalf.good_le halfGood2 (by decide : lenBits 3 ≤ lenBits 2))
  change ∀ c < 64, y3 c = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 c
  exact fun j hj => match j, hj with
  | 0, _ => p3c0.2
  | 1, _ => p3c1.2
  | 2, _ => p3c2.2
  | 3, _ => p3c3.2
  | 4, _ => p3c4.2
  | 5, _ => p3c5.2
  | 6, _ => p3c6.2
  | 7, _ => p3c7.2
  | 8, _ => p3c8.2
  | 9, _ => p3c9.2
  | 10, _ => p3c10.2
  | 11, _ => p3c11.2
  | 12, _ => p3c12.2
  | 13, _ => p3c13.2
  | 14, _ => p3c14.2
  | 15, _ => p3c15.2
  | 16, _ => p3c16.2
  | 17, _ => p3c17.2
  | 18, _ => p3c18.2
  | 19, _ => p3c19.2
  | 20, _ => p3c20.2
  | 21, _ => p3c21.2
  | 22, _ => p3c22.2
  | 23, _ => p3c23.2
  | 24, _ => p3c24.2
  | 25, _ => p3c25.2
  | 26, _ => p3c26.2
  | 27, _ => p3c27.2
  | 28, _ => p3c28.2
  | 29, _ => p3c29.2
  | 30, _ => p3c30.2
  | 31, _ => p3c31.2
  | 32, _ => p3c32.2
  | 33, _ => p3c33.2
  | 34, _ => p3c34.2
  | 35, _ => p3c35.2
  | 36, _ => p3c36.2
  | 37, _ => p3c37.2
  | 38, _ => p3c38.2
  | 39, _ => p3c39.2
  | 40, _ => p3c40.2
  | 41, _ => p3c41.2
  | 42, _ => p3c42.2
  | 43, _ => p3c43.2
  | 44, _ => p3c44.2
  | 45, _ => p3c45.2
  | 46, _ => p3c46.2
  | 47, _ => p3c47.2
  | 48, _ => p3c48.2
  | 49, _ => p3c49.2
  | 50, _ => p3c50.2
  | 51, _ => p3c51.2
  | 52, _ => p3c52.2
  | 53, _ => p3c53.2
  | 54, _ => p3c54.2
  | 55, _ => p3c55.2
  | 56, _ => p3c56.2
  | 57, _ => p3c57.2
  | 58, _ => p3c58.2
  | 59, _ => p3c59.2
  | 60, _ => p3c60.2
  | 61, _ => p3c61.2
  | 62, _ => p3c62.2
  | 63, _ => p3c63.2
  | _ + 64, h => absurd h (by omega)

noncomputable def z3 := O08DHalf.recover halfPlan (lenBits 3) y3
theorem good3 : Valid G 3 (lenBits 3) z3 := O08DHalf.recover_valid halfSpec halfGood3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c0 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c1 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c2 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c3 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c4 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c5 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c6 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c7 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c8 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c9 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c10 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c11 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c12 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c13 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c14 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c15 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c16 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c17 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c18 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c19 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c20 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c21 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c22 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c23 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c24 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c25 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c26 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c27 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c28 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c29 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c30 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c31 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c32 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c33 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c34 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c35 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c36 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c37 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c38 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c39 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c40 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c41 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c42 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c43 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c44 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c45 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c46 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c47 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c48 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c49 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c50 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c51 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c52 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c53 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c54 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c55 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c56 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c57 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c58 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c59 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 59 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c60 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c61 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c62 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p4c63 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 4) y2 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 4) y2 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y4 : ℕ → ℕ
  | 0 => p4c0.1
  | 1 => p4c1.1
  | 2 => p4c2.1
  | 3 => p4c3.1
  | 4 => p4c4.1
  | 5 => p4c5.1
  | 6 => p4c6.1
  | 7 => p4c7.1
  | 8 => p4c8.1
  | 9 => p4c9.1
  | 10 => p4c10.1
  | 11 => p4c11.1
  | 12 => p4c12.1
  | 13 => p4c13.1
  | 14 => p4c14.1
  | 15 => p4c15.1
  | 16 => p4c16.1
  | 17 => p4c17.1
  | 18 => p4c18.1
  | 19 => p4c19.1
  | 20 => p4c20.1
  | 21 => p4c21.1
  | 22 => p4c22.1
  | 23 => p4c23.1
  | 24 => p4c24.1
  | 25 => p4c25.1
  | 26 => p4c26.1
  | 27 => p4c27.1
  | 28 => p4c28.1
  | 29 => p4c29.1
  | 30 => p4c30.1
  | 31 => p4c31.1
  | 32 => p4c32.1
  | 33 => p4c33.1
  | 34 => p4c34.1
  | 35 => p4c35.1
  | 36 => p4c36.1
  | 37 => p4c37.1
  | 38 => p4c38.1
  | 39 => p4c39.1
  | 40 => p4c40.1
  | 41 => p4c41.1
  | 42 => p4c42.1
  | 43 => p4c43.1
  | 44 => p4c44.1
  | 45 => p4c45.1
  | 46 => p4c46.1
  | 47 => p4c47.1
  | 48 => p4c48.1
  | 49 => p4c49.1
  | 50 => p4c50.1
  | 51 => p4c51.1
  | 52 => p4c52.1
  | 53 => p4c53.1
  | 54 => p4c54.1
  | 55 => p4c55.1
  | 56 => p4c56.1
  | 57 => p4c57.1
  | 58 => p4c58.1
  | 59 => p4c59.1
  | 60 => p4c60.1
  | 61 => p4c61.1
  | 62 => p4c62.1
  | 63 => p4c63.1
  | _ => 0
theorem halfGood4 : O08DHalf.Good G halfPlan 4 (lenBits 4) y4 := by
  apply O08DHalf.next halfSpec y2 y2 y4 (O08DHalf.good_le halfGood2 (by decide : lenBits 4 ≤ lenBits 2)) (O08DHalf.good_le halfGood2 (by decide : lenBits 4 ≤ lenBits 2))
  intro t ht
  rw [← O08DHalf.sqAt_eq halfSpec halfTwist]
  have hh : ∀ c < 64, y4 c = O08DHalf.sqAt halfPlan (lenBits 4) y2 c := fun j hj => match j, hj with
    | 0, _ => p4c0.2
    | 1, _ => p4c1.2
    | 2, _ => p4c2.2
    | 3, _ => p4c3.2
    | 4, _ => p4c4.2
    | 5, _ => p4c5.2
    | 6, _ => p4c6.2
    | 7, _ => p4c7.2
    | 8, _ => p4c8.2
    | 9, _ => p4c9.2
    | 10, _ => p4c10.2
    | 11, _ => p4c11.2
    | 12, _ => p4c12.2
    | 13, _ => p4c13.2
    | 14, _ => p4c14.2
    | 15, _ => p4c15.2
    | 16, _ => p4c16.2
    | 17, _ => p4c17.2
    | 18, _ => p4c18.2
    | 19, _ => p4c19.2
    | 20, _ => p4c20.2
    | 21, _ => p4c21.2
    | 22, _ => p4c22.2
    | 23, _ => p4c23.2
    | 24, _ => p4c24.2
    | 25, _ => p4c25.2
    | 26, _ => p4c26.2
    | 27, _ => p4c27.2
    | 28, _ => p4c28.2
    | 29, _ => p4c29.2
    | 30, _ => p4c30.2
    | 31, _ => p4c31.2
    | 32, _ => p4c32.2
    | 33, _ => p4c33.2
    | 34, _ => p4c34.2
    | 35, _ => p4c35.2
    | 36, _ => p4c36.2
    | 37, _ => p4c37.2
    | 38, _ => p4c38.2
    | 39, _ => p4c39.2
    | 40, _ => p4c40.2
    | 41, _ => p4c41.2
    | 42, _ => p4c42.2
    | 43, _ => p4c43.2
    | 44, _ => p4c44.2
    | 45, _ => p4c45.2
    | 46, _ => p4c46.2
    | 47, _ => p4c47.2
    | 48, _ => p4c48.2
    | 49, _ => p4c49.2
    | 50, _ => p4c50.2
    | 51, _ => p4c51.2
    | 52, _ => p4c52.2
    | 53, _ => p4c53.2
    | 54, _ => p4c54.2
    | 55, _ => p4c55.2
    | 56, _ => p4c56.2
    | 57, _ => p4c57.2
    | 58, _ => p4c58.2
    | 59, _ => p4c59.2
    | 60, _ => p4c60.2
    | 61, _ => p4c61.2
    | 62, _ => p4c62.2
    | 63, _ => p4c63.2
    | _ + 64, h => absurd h (by omega)

  exact hh t ht
noncomputable def z4 := O08DHalf.recover halfPlan (lenBits 4) y4
theorem good4 : Valid G 4 (lenBits 4) z4 := O08DHalf.recover_valid halfSpec halfGood4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c0 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c1 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c2 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c3 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c4 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c5 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c6 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c7 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c8 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c9 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c10 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c11 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c12 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c13 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c14 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c15 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c16 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c17 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c18 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c19 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c20 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c21 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c22 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c23 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c24 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c25 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c26 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c27 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c28 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c29 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c30 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c31 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c32 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c33 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c34 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c35 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c36 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c37 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c38 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c39 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c40 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c41 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c42 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c43 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c44 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c45 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c46 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c47 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c48 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c49 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c50 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c51 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c52 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c53 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c54 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c55 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c56 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c57 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c58 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c59 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 59 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c60 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c61 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c62 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p5c63 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y5 : ℕ → ℕ
  | 0 => p5c0.1
  | 1 => p5c1.1
  | 2 => p5c2.1
  | 3 => p5c3.1
  | 4 => p5c4.1
  | 5 => p5c5.1
  | 6 => p5c6.1
  | 7 => p5c7.1
  | 8 => p5c8.1
  | 9 => p5c9.1
  | 10 => p5c10.1
  | 11 => p5c11.1
  | 12 => p5c12.1
  | 13 => p5c13.1
  | 14 => p5c14.1
  | 15 => p5c15.1
  | 16 => p5c16.1
  | 17 => p5c17.1
  | 18 => p5c18.1
  | 19 => p5c19.1
  | 20 => p5c20.1
  | 21 => p5c21.1
  | 22 => p5c22.1
  | 23 => p5c23.1
  | 24 => p5c24.1
  | 25 => p5c25.1
  | 26 => p5c26.1
  | 27 => p5c27.1
  | 28 => p5c28.1
  | 29 => p5c29.1
  | 30 => p5c30.1
  | 31 => p5c31.1
  | 32 => p5c32.1
  | 33 => p5c33.1
  | 34 => p5c34.1
  | 35 => p5c35.1
  | 36 => p5c36.1
  | 37 => p5c37.1
  | 38 => p5c38.1
  | 39 => p5c39.1
  | 40 => p5c40.1
  | 41 => p5c41.1
  | 42 => p5c42.1
  | 43 => p5c43.1
  | 44 => p5c44.1
  | 45 => p5c45.1
  | 46 => p5c46.1
  | 47 => p5c47.1
  | 48 => p5c48.1
  | 49 => p5c49.1
  | 50 => p5c50.1
  | 51 => p5c51.1
  | 52 => p5c52.1
  | 53 => p5c53.1
  | 54 => p5c54.1
  | 55 => p5c55.1
  | 56 => p5c56.1
  | 57 => p5c57.1
  | 58 => p5c58.1
  | 59 => p5c59.1
  | 60 => p5c60.1
  | 61 => p5c61.1
  | 62 => p5c62.1
  | 63 => p5c63.1
  | _ => 0
theorem halfGood5 : O08DHalf.Good G halfPlan 5 (lenBits 5) y5 := by
  apply O08DHalf.next halfSpec y2 y3 y5 (O08DHalf.good_le halfGood2 (by decide : lenBits 5 ≤ lenBits 2)) (O08DHalf.good_le halfGood3 (by decide : lenBits 5 ≤ lenBits 3))
  change ∀ c < 64, y5 c = O08DHalf.mulAt halfPlan (lenBits 5) y2 y3 c
  exact fun j hj => match j, hj with
  | 0, _ => p5c0.2
  | 1, _ => p5c1.2
  | 2, _ => p5c2.2
  | 3, _ => p5c3.2
  | 4, _ => p5c4.2
  | 5, _ => p5c5.2
  | 6, _ => p5c6.2
  | 7, _ => p5c7.2
  | 8, _ => p5c8.2
  | 9, _ => p5c9.2
  | 10, _ => p5c10.2
  | 11, _ => p5c11.2
  | 12, _ => p5c12.2
  | 13, _ => p5c13.2
  | 14, _ => p5c14.2
  | 15, _ => p5c15.2
  | 16, _ => p5c16.2
  | 17, _ => p5c17.2
  | 18, _ => p5c18.2
  | 19, _ => p5c19.2
  | 20, _ => p5c20.2
  | 21, _ => p5c21.2
  | 22, _ => p5c22.2
  | 23, _ => p5c23.2
  | 24, _ => p5c24.2
  | 25, _ => p5c25.2
  | 26, _ => p5c26.2
  | 27, _ => p5c27.2
  | 28, _ => p5c28.2
  | 29, _ => p5c29.2
  | 30, _ => p5c30.2
  | 31, _ => p5c31.2
  | 32, _ => p5c32.2
  | 33, _ => p5c33.2
  | 34, _ => p5c34.2
  | 35, _ => p5c35.2
  | 36, _ => p5c36.2
  | 37, _ => p5c37.2
  | 38, _ => p5c38.2
  | 39, _ => p5c39.2
  | 40, _ => p5c40.2
  | 41, _ => p5c41.2
  | 42, _ => p5c42.2
  | 43, _ => p5c43.2
  | 44, _ => p5c44.2
  | 45, _ => p5c45.2
  | 46, _ => p5c46.2
  | 47, _ => p5c47.2
  | 48, _ => p5c48.2
  | 49, _ => p5c49.2
  | 50, _ => p5c50.2
  | 51, _ => p5c51.2
  | 52, _ => p5c52.2
  | 53, _ => p5c53.2
  | 54, _ => p5c54.2
  | 55, _ => p5c55.2
  | 56, _ => p5c56.2
  | 57, _ => p5c57.2
  | 58, _ => p5c58.2
  | 59, _ => p5c59.2
  | 60, _ => p5c60.2
  | 61, _ => p5c61.2
  | 62, _ => p5c62.2
  | 63, _ => p5c63.2
  | _ + 64, h => absurd h (by omega)

noncomputable def z5 := O08DHalf.recover halfPlan (lenBits 5) y5
theorem good5 : Valid G 5 (lenBits 5) z5 := O08DHalf.recover_valid halfSpec halfGood5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c0 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c1 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c2 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c3 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c4 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c5 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c6 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c7 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c8 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c9 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c10 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c11 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c12 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c13 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c14 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c15 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c16 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c17 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c18 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c19 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c20 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c21 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c22 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c23 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c24 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c25 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c26 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c27 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c28 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c29 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c30 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c31 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c32 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c33 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c34 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c35 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c36 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c37 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c38 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c39 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c40 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c41 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c42 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c43 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c44 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c45 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c46 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c47 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c48 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c49 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c50 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c51 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c52 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c53 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c54 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c55 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c56 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c57 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c58 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c59 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 59 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c60 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c61 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c62 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p6c63 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 6) y3 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 6) y3 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y6 : ℕ → ℕ
  | 0 => p6c0.1
  | 1 => p6c1.1
  | 2 => p6c2.1
  | 3 => p6c3.1
  | 4 => p6c4.1
  | 5 => p6c5.1
  | 6 => p6c6.1
  | 7 => p6c7.1
  | 8 => p6c8.1
  | 9 => p6c9.1
  | 10 => p6c10.1
  | 11 => p6c11.1
  | 12 => p6c12.1
  | 13 => p6c13.1
  | 14 => p6c14.1
  | 15 => p6c15.1
  | 16 => p6c16.1
  | 17 => p6c17.1
  | 18 => p6c18.1
  | 19 => p6c19.1
  | 20 => p6c20.1
  | 21 => p6c21.1
  | 22 => p6c22.1
  | 23 => p6c23.1
  | 24 => p6c24.1
  | 25 => p6c25.1
  | 26 => p6c26.1
  | 27 => p6c27.1
  | 28 => p6c28.1
  | 29 => p6c29.1
  | 30 => p6c30.1
  | 31 => p6c31.1
  | 32 => p6c32.1
  | 33 => p6c33.1
  | 34 => p6c34.1
  | 35 => p6c35.1
  | 36 => p6c36.1
  | 37 => p6c37.1
  | 38 => p6c38.1
  | 39 => p6c39.1
  | 40 => p6c40.1
  | 41 => p6c41.1
  | 42 => p6c42.1
  | 43 => p6c43.1
  | 44 => p6c44.1
  | 45 => p6c45.1
  | 46 => p6c46.1
  | 47 => p6c47.1
  | 48 => p6c48.1
  | 49 => p6c49.1
  | 50 => p6c50.1
  | 51 => p6c51.1
  | 52 => p6c52.1
  | 53 => p6c53.1
  | 54 => p6c54.1
  | 55 => p6c55.1
  | 56 => p6c56.1
  | 57 => p6c57.1
  | 58 => p6c58.1
  | 59 => p6c59.1
  | 60 => p6c60.1
  | 61 => p6c61.1
  | 62 => p6c62.1
  | 63 => p6c63.1
  | _ => 0
theorem halfGood6 : O08DHalf.Good G halfPlan 6 (lenBits 6) y6 := by
  apply O08DHalf.next halfSpec y3 y3 y6 (O08DHalf.good_le halfGood3 (by decide : lenBits 6 ≤ lenBits 3)) (O08DHalf.good_le halfGood3 (by decide : lenBits 6 ≤ lenBits 3))
  intro t ht
  rw [← O08DHalf.sqAt_eq halfSpec halfTwist]
  have hh : ∀ c < 64, y6 c = O08DHalf.sqAt halfPlan (lenBits 6) y3 c := fun j hj => match j, hj with
    | 0, _ => p6c0.2
    | 1, _ => p6c1.2
    | 2, _ => p6c2.2
    | 3, _ => p6c3.2
    | 4, _ => p6c4.2
    | 5, _ => p6c5.2
    | 6, _ => p6c6.2
    | 7, _ => p6c7.2
    | 8, _ => p6c8.2
    | 9, _ => p6c9.2
    | 10, _ => p6c10.2
    | 11, _ => p6c11.2
    | 12, _ => p6c12.2
    | 13, _ => p6c13.2
    | 14, _ => p6c14.2
    | 15, _ => p6c15.2
    | 16, _ => p6c16.2
    | 17, _ => p6c17.2
    | 18, _ => p6c18.2
    | 19, _ => p6c19.2
    | 20, _ => p6c20.2
    | 21, _ => p6c21.2
    | 22, _ => p6c22.2
    | 23, _ => p6c23.2
    | 24, _ => p6c24.2
    | 25, _ => p6c25.2
    | 26, _ => p6c26.2
    | 27, _ => p6c27.2
    | 28, _ => p6c28.2
    | 29, _ => p6c29.2
    | 30, _ => p6c30.2
    | 31, _ => p6c31.2
    | 32, _ => p6c32.2
    | 33, _ => p6c33.2
    | 34, _ => p6c34.2
    | 35, _ => p6c35.2
    | 36, _ => p6c36.2
    | 37, _ => p6c37.2
    | 38, _ => p6c38.2
    | 39, _ => p6c39.2
    | 40, _ => p6c40.2
    | 41, _ => p6c41.2
    | 42, _ => p6c42.2
    | 43, _ => p6c43.2
    | 44, _ => p6c44.2
    | 45, _ => p6c45.2
    | 46, _ => p6c46.2
    | 47, _ => p6c47.2
    | 48, _ => p6c48.2
    | 49, _ => p6c49.2
    | 50, _ => p6c50.2
    | 51, _ => p6c51.2
    | 52, _ => p6c52.2
    | 53, _ => p6c53.2
    | 54, _ => p6c54.2
    | 55, _ => p6c55.2
    | 56, _ => p6c56.2
    | 57, _ => p6c57.2
    | 58, _ => p6c58.2
    | 59, _ => p6c59.2
    | 60, _ => p6c60.2
    | 61, _ => p6c61.2
    | 62, _ => p6c62.2
    | 63, _ => p6c63.2
    | _ + 64, h => absurd h (by omega)

  exact hh t ht
noncomputable def z6 := O08DHalf.recover halfPlan (lenBits 6) y6
theorem good6 : Valid G 6 (lenBits 6) z6 := O08DHalf.recover_valid halfSpec halfGood6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c0 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c1 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c2 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c3 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c4 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c5 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c6 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c7 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c8 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c9 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c10 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c11 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c12 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c13 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c14 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c15 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c16 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c17 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c18 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c19 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c20 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c21 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c22 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c23 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c24 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c25 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c26 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c27 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c28 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c29 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c30 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c31 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c32 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c33 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c34 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c35 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c36 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c37 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c38 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c39 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c40 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c41 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c42 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c43 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c44 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c45 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c46 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c47 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c48 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c49 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c50 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c51 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c52 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c53 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c54 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c55 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c56 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c57 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c58 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c59 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 59 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c60 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c61 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c62 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p7c63 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y7 : ℕ → ℕ
  | 0 => p7c0.1
  | 1 => p7c1.1
  | 2 => p7c2.1
  | 3 => p7c3.1
  | 4 => p7c4.1
  | 5 => p7c5.1
  | 6 => p7c6.1
  | 7 => p7c7.1
  | 8 => p7c8.1
  | 9 => p7c9.1
  | 10 => p7c10.1
  | 11 => p7c11.1
  | 12 => p7c12.1
  | 13 => p7c13.1
  | 14 => p7c14.1
  | 15 => p7c15.1
  | 16 => p7c16.1
  | 17 => p7c17.1
  | 18 => p7c18.1
  | 19 => p7c19.1
  | 20 => p7c20.1
  | 21 => p7c21.1
  | 22 => p7c22.1
  | 23 => p7c23.1
  | 24 => p7c24.1
  | 25 => p7c25.1
  | 26 => p7c26.1
  | 27 => p7c27.1
  | 28 => p7c28.1
  | 29 => p7c29.1
  | 30 => p7c30.1
  | 31 => p7c31.1
  | 32 => p7c32.1
  | 33 => p7c33.1
  | 34 => p7c34.1
  | 35 => p7c35.1
  | 36 => p7c36.1
  | 37 => p7c37.1
  | 38 => p7c38.1
  | 39 => p7c39.1
  | 40 => p7c40.1
  | 41 => p7c41.1
  | 42 => p7c42.1
  | 43 => p7c43.1
  | 44 => p7c44.1
  | 45 => p7c45.1
  | 46 => p7c46.1
  | 47 => p7c47.1
  | 48 => p7c48.1
  | 49 => p7c49.1
  | 50 => p7c50.1
  | 51 => p7c51.1
  | 52 => p7c52.1
  | 53 => p7c53.1
  | 54 => p7c54.1
  | 55 => p7c55.1
  | 56 => p7c56.1
  | 57 => p7c57.1
  | 58 => p7c58.1
  | 59 => p7c59.1
  | 60 => p7c60.1
  | 61 => p7c61.1
  | 62 => p7c62.1
  | 63 => p7c63.1
  | _ => 0
theorem halfGood7 : O08DHalf.Good G halfPlan 7 (lenBits 7) y7 := by
  apply O08DHalf.next halfSpec y3 y4 y7 (O08DHalf.good_le halfGood3 (by decide : lenBits 7 ≤ lenBits 3)) (O08DHalf.good_le halfGood4 (by decide : lenBits 7 ≤ lenBits 4))
  change ∀ c < 64, y7 c = O08DHalf.mulAt halfPlan (lenBits 7) y3 y4 c
  exact fun j hj => match j, hj with
  | 0, _ => p7c0.2
  | 1, _ => p7c1.2
  | 2, _ => p7c2.2
  | 3, _ => p7c3.2
  | 4, _ => p7c4.2
  | 5, _ => p7c5.2
  | 6, _ => p7c6.2
  | 7, _ => p7c7.2
  | 8, _ => p7c8.2
  | 9, _ => p7c9.2
  | 10, _ => p7c10.2
  | 11, _ => p7c11.2
  | 12, _ => p7c12.2
  | 13, _ => p7c13.2
  | 14, _ => p7c14.2
  | 15, _ => p7c15.2
  | 16, _ => p7c16.2
  | 17, _ => p7c17.2
  | 18, _ => p7c18.2
  | 19, _ => p7c19.2
  | 20, _ => p7c20.2
  | 21, _ => p7c21.2
  | 22, _ => p7c22.2
  | 23, _ => p7c23.2
  | 24, _ => p7c24.2
  | 25, _ => p7c25.2
  | 26, _ => p7c26.2
  | 27, _ => p7c27.2
  | 28, _ => p7c28.2
  | 29, _ => p7c29.2
  | 30, _ => p7c30.2
  | 31, _ => p7c31.2
  | 32, _ => p7c32.2
  | 33, _ => p7c33.2
  | 34, _ => p7c34.2
  | 35, _ => p7c35.2
  | 36, _ => p7c36.2
  | 37, _ => p7c37.2
  | 38, _ => p7c38.2
  | 39, _ => p7c39.2
  | 40, _ => p7c40.2
  | 41, _ => p7c41.2
  | 42, _ => p7c42.2
  | 43, _ => p7c43.2
  | 44, _ => p7c44.2
  | 45, _ => p7c45.2
  | 46, _ => p7c46.2
  | 47, _ => p7c47.2
  | 48, _ => p7c48.2
  | 49, _ => p7c49.2
  | 50, _ => p7c50.2
  | 51, _ => p7c51.2
  | 52, _ => p7c52.2
  | 53, _ => p7c53.2
  | 54, _ => p7c54.2
  | 55, _ => p7c55.2
  | 56, _ => p7c56.2
  | 57, _ => p7c57.2
  | 58, _ => p7c58.2
  | 59, _ => p7c59.2
  | 60, _ => p7c60.2
  | 61, _ => p7c61.2
  | 62, _ => p7c62.2
  | 63, _ => p7c63.2
  | _ + 64, h => absurd h (by omega)

noncomputable def z7 := O08DHalf.recover halfPlan (lenBits 7) y7
theorem good7 : Valid G 7 (lenBits 7) z7 := O08DHalf.recover_valid halfSpec halfGood7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v0 : { x : ℕ × ℕ // x = outputs (z1 0) (z2 0) (z3 0) (z4 0) (z5 0) (z6 0) (z7 0) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 0) (z2 0) (z3 0) (z4 0) (z5 0) (z6 0) (z7 0) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v1 : { x : ℕ × ℕ // x = outputs (z1 1) (z2 1) (z3 1) (z4 1) (z5 1) (z6 1) (z7 1) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 1) (z2 1) (z3 1) (z4 1) (z5 1) (z6 1) (z7 1) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v2 : { x : ℕ × ℕ // x = outputs (z1 2) (z2 2) (z3 2) (z4 2) (z5 2) (z6 2) (z7 2) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 2) (z2 2) (z3 2) (z4 2) (z5 2) (z6 2) (z7 2) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v3 : { x : ℕ × ℕ // x = outputs (z1 3) (z2 3) (z3 3) (z4 3) (z5 3) (z6 3) (z7 3) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 3) (z2 3) (z3 3) (z4 3) (z5 3) (z6 3) (z7 3) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v4 : { x : ℕ × ℕ // x = outputs (z1 4) (z2 4) (z3 4) (z4 4) (z5 4) (z6 4) (z7 4) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 4) (z2 4) (z3 4) (z4 4) (z5 4) (z6 4) (z7 4) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v5 : { x : ℕ × ℕ // x = outputs (z1 5) (z2 5) (z3 5) (z4 5) (z5 5) (z6 5) (z7 5) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 5) (z2 5) (z3 5) (z4 5) (z5 5) (z6 5) (z7 5) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v6 : { x : ℕ × ℕ // x = outputs (z1 6) (z2 6) (z3 6) (z4 6) (z5 6) (z6 6) (z7 6) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 6) (z2 6) (z3 6) (z4 6) (z5 6) (z6 6) (z7 6) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v7 : { x : ℕ × ℕ // x = outputs (z1 7) (z2 7) (z3 7) (z4 7) (z5 7) (z6 7) (z7 7) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 7) (z2 7) (z3 7) (z4 7) (z5 7) (z6 7) (z7 7) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v8 : { x : ℕ × ℕ // x = outputs (z1 8) (z2 8) (z3 8) (z4 8) (z5 8) (z6 8) (z7 8) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 8) (z2 8) (z3 8) (z4 8) (z5 8) (z6 8) (z7 8) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v9 : { x : ℕ × ℕ // x = outputs (z1 9) (z2 9) (z3 9) (z4 9) (z5 9) (z6 9) (z7 9) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 9) (z2 9) (z3 9) (z4 9) (z5 9) (z6 9) (z7 9) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v10 : { x : ℕ × ℕ // x = outputs (z1 10) (z2 10) (z3 10) (z4 10) (z5 10) (z6 10) (z7 10) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 10) (z2 10) (z3 10) (z4 10) (z5 10) (z6 10) (z7 10) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v11 : { x : ℕ × ℕ // x = outputs (z1 11) (z2 11) (z3 11) (z4 11) (z5 11) (z6 11) (z7 11) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 11) (z2 11) (z3 11) (z4 11) (z5 11) (z6 11) (z7 11) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v12 : { x : ℕ × ℕ // x = outputs (z1 12) (z2 12) (z3 12) (z4 12) (z5 12) (z6 12) (z7 12) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 12) (z2 12) (z3 12) (z4 12) (z5 12) (z6 12) (z7 12) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v13 : { x : ℕ × ℕ // x = outputs (z1 13) (z2 13) (z3 13) (z4 13) (z5 13) (z6 13) (z7 13) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 13) (z2 13) (z3 13) (z4 13) (z5 13) (z6 13) (z7 13) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v14 : { x : ℕ × ℕ // x = outputs (z1 14) (z2 14) (z3 14) (z4 14) (z5 14) (z6 14) (z7 14) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 14) (z2 14) (z3 14) (z4 14) (z5 14) (z6 14) (z7 14) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v15 : { x : ℕ × ℕ // x = outputs (z1 15) (z2 15) (z3 15) (z4 15) (z5 15) (z6 15) (z7 15) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 15) (z2 15) (z3 15) (z4 15) (z5 15) (z6 15) (z7 15) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v16 : { x : ℕ × ℕ // x = outputs (z1 16) (z2 16) (z3 16) (z4 16) (z5 16) (z6 16) (z7 16) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 16) (z2 16) (z3 16) (z4 16) (z5 16) (z6 16) (z7 16) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v17 : { x : ℕ × ℕ // x = outputs (z1 17) (z2 17) (z3 17) (z4 17) (z5 17) (z6 17) (z7 17) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 17) (z2 17) (z3 17) (z4 17) (z5 17) (z6 17) (z7 17) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v18 : { x : ℕ × ℕ // x = outputs (z1 18) (z2 18) (z3 18) (z4 18) (z5 18) (z6 18) (z7 18) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 18) (z2 18) (z3 18) (z4 18) (z5 18) (z6 18) (z7 18) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v19 : { x : ℕ × ℕ // x = outputs (z1 19) (z2 19) (z3 19) (z4 19) (z5 19) (z6 19) (z7 19) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 19) (z2 19) (z3 19) (z4 19) (z5 19) (z6 19) (z7 19) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v20 : { x : ℕ × ℕ // x = outputs (z1 20) (z2 20) (z3 20) (z4 20) (z5 20) (z6 20) (z7 20) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 20) (z2 20) (z3 20) (z4 20) (z5 20) (z6 20) (z7 20) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v21 : { x : ℕ × ℕ // x = outputs (z1 21) (z2 21) (z3 21) (z4 21) (z5 21) (z6 21) (z7 21) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 21) (z2 21) (z3 21) (z4 21) (z5 21) (z6 21) (z7 21) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v22 : { x : ℕ × ℕ // x = outputs (z1 22) (z2 22) (z3 22) (z4 22) (z5 22) (z6 22) (z7 22) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 22) (z2 22) (z3 22) (z4 22) (z5 22) (z6 22) (z7 22) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v23 : { x : ℕ × ℕ // x = outputs (z1 23) (z2 23) (z3 23) (z4 23) (z5 23) (z6 23) (z7 23) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 23) (z2 23) (z3 23) (z4 23) (z5 23) (z6 23) (z7 23) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v24 : { x : ℕ × ℕ // x = outputs (z1 24) (z2 24) (z3 24) (z4 24) (z5 24) (z6 24) (z7 24) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 24) (z2 24) (z3 24) (z4 24) (z5 24) (z6 24) (z7 24) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v25 : { x : ℕ × ℕ // x = outputs (z1 25) (z2 25) (z3 25) (z4 25) (z5 25) (z6 25) (z7 25) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 25) (z2 25) (z3 25) (z4 25) (z5 25) (z6 25) (z7 25) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v26 : { x : ℕ × ℕ // x = outputs (z1 26) (z2 26) (z3 26) (z4 26) (z5 26) (z6 26) (z7 26) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 26) (z2 26) (z3 26) (z4 26) (z5 26) (z6 26) (z7 26) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v27 : { x : ℕ × ℕ // x = outputs (z1 27) (z2 27) (z3 27) (z4 27) (z5 27) (z6 27) (z7 27) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 27) (z2 27) (z3 27) (z4 27) (z5 27) (z6 27) (z7 27) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v28 : { x : ℕ × ℕ // x = outputs (z1 28) (z2 28) (z3 28) (z4 28) (z5 28) (z6 28) (z7 28) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 28) (z2 28) (z3 28) (z4 28) (z5 28) (z6 28) (z7 28) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v29 : { x : ℕ × ℕ // x = outputs (z1 29) (z2 29) (z3 29) (z4 29) (z5 29) (z6 29) (z7 29) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 29) (z2 29) (z3 29) (z4 29) (z5 29) (z6 29) (z7 29) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v30 : { x : ℕ × ℕ // x = outputs (z1 30) (z2 30) (z3 30) (z4 30) (z5 30) (z6 30) (z7 30) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 30) (z2 30) (z3 30) (z4 30) (z5 30) (z6 30) (z7 30) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v31 : { x : ℕ × ℕ // x = outputs (z1 31) (z2 31) (z3 31) (z4 31) (z5 31) (z6 31) (z7 31) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 31) (z2 31) (z3 31) (z4 31) (z5 31) (z6 31) (z7 31) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v32 : { x : ℕ × ℕ // x = outputs (z1 32) (z2 32) (z3 32) (z4 32) (z5 32) (z6 32) (z7 32) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 32) (z2 32) (z3 32) (z4 32) (z5 32) (z6 32) (z7 32) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v33 : { x : ℕ × ℕ // x = outputs (z1 33) (z2 33) (z3 33) (z4 33) (z5 33) (z6 33) (z7 33) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 33) (z2 33) (z3 33) (z4 33) (z5 33) (z6 33) (z7 33) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v34 : { x : ℕ × ℕ // x = outputs (z1 34) (z2 34) (z3 34) (z4 34) (z5 34) (z6 34) (z7 34) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 34) (z2 34) (z3 34) (z4 34) (z5 34) (z6 34) (z7 34) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v35 : { x : ℕ × ℕ // x = outputs (z1 35) (z2 35) (z3 35) (z4 35) (z5 35) (z6 35) (z7 35) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 35) (z2 35) (z3 35) (z4 35) (z5 35) (z6 35) (z7 35) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v36 : { x : ℕ × ℕ // x = outputs (z1 36) (z2 36) (z3 36) (z4 36) (z5 36) (z6 36) (z7 36) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 36) (z2 36) (z3 36) (z4 36) (z5 36) (z6 36) (z7 36) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v37 : { x : ℕ × ℕ // x = outputs (z1 37) (z2 37) (z3 37) (z4 37) (z5 37) (z6 37) (z7 37) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 37) (z2 37) (z3 37) (z4 37) (z5 37) (z6 37) (z7 37) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v38 : { x : ℕ × ℕ // x = outputs (z1 38) (z2 38) (z3 38) (z4 38) (z5 38) (z6 38) (z7 38) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 38) (z2 38) (z3 38) (z4 38) (z5 38) (z6 38) (z7 38) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v39 : { x : ℕ × ℕ // x = outputs (z1 39) (z2 39) (z3 39) (z4 39) (z5 39) (z6 39) (z7 39) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 39) (z2 39) (z3 39) (z4 39) (z5 39) (z6 39) (z7 39) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v40 : { x : ℕ × ℕ // x = outputs (z1 40) (z2 40) (z3 40) (z4 40) (z5 40) (z6 40) (z7 40) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 40) (z2 40) (z3 40) (z4 40) (z5 40) (z6 40) (z7 40) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v41 : { x : ℕ × ℕ // x = outputs (z1 41) (z2 41) (z3 41) (z4 41) (z5 41) (z6 41) (z7 41) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 41) (z2 41) (z3 41) (z4 41) (z5 41) (z6 41) (z7 41) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v42 : { x : ℕ × ℕ // x = outputs (z1 42) (z2 42) (z3 42) (z4 42) (z5 42) (z6 42) (z7 42) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 42) (z2 42) (z3 42) (z4 42) (z5 42) (z6 42) (z7 42) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v43 : { x : ℕ × ℕ // x = outputs (z1 43) (z2 43) (z3 43) (z4 43) (z5 43) (z6 43) (z7 43) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 43) (z2 43) (z3 43) (z4 43) (z5 43) (z6 43) (z7 43) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v44 : { x : ℕ × ℕ // x = outputs (z1 44) (z2 44) (z3 44) (z4 44) (z5 44) (z6 44) (z7 44) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 44) (z2 44) (z3 44) (z4 44) (z5 44) (z6 44) (z7 44) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v45 : { x : ℕ × ℕ // x = outputs (z1 45) (z2 45) (z3 45) (z4 45) (z5 45) (z6 45) (z7 45) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 45) (z2 45) (z3 45) (z4 45) (z5 45) (z6 45) (z7 45) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v46 : { x : ℕ × ℕ // x = outputs (z1 46) (z2 46) (z3 46) (z4 46) (z5 46) (z6 46) (z7 46) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 46) (z2 46) (z3 46) (z4 46) (z5 46) (z6 46) (z7 46) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v47 : { x : ℕ × ℕ // x = outputs (z1 47) (z2 47) (z3 47) (z4 47) (z5 47) (z6 47) (z7 47) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 47) (z2 47) (z3 47) (z4 47) (z5 47) (z6 47) (z7 47) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v48 : { x : ℕ × ℕ // x = outputs (z1 48) (z2 48) (z3 48) (z4 48) (z5 48) (z6 48) (z7 48) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 48) (z2 48) (z3 48) (z4 48) (z5 48) (z6 48) (z7 48) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v49 : { x : ℕ × ℕ // x = outputs (z1 49) (z2 49) (z3 49) (z4 49) (z5 49) (z6 49) (z7 49) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 49) (z2 49) (z3 49) (z4 49) (z5 49) (z6 49) (z7 49) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v50 : { x : ℕ × ℕ // x = outputs (z1 50) (z2 50) (z3 50) (z4 50) (z5 50) (z6 50) (z7 50) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 50) (z2 50) (z3 50) (z4 50) (z5 50) (z6 50) (z7 50) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v51 : { x : ℕ × ℕ // x = outputs (z1 51) (z2 51) (z3 51) (z4 51) (z5 51) (z6 51) (z7 51) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 51) (z2 51) (z3 51) (z4 51) (z5 51) (z6 51) (z7 51) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v52 : { x : ℕ × ℕ // x = outputs (z1 52) (z2 52) (z3 52) (z4 52) (z5 52) (z6 52) (z7 52) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 52) (z2 52) (z3 52) (z4 52) (z5 52) (z6 52) (z7 52) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v53 : { x : ℕ × ℕ // x = outputs (z1 53) (z2 53) (z3 53) (z4 53) (z5 53) (z6 53) (z7 53) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 53) (z2 53) (z3 53) (z4 53) (z5 53) (z6 53) (z7 53) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v54 : { x : ℕ × ℕ // x = outputs (z1 54) (z2 54) (z3 54) (z4 54) (z5 54) (z6 54) (z7 54) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 54) (z2 54) (z3 54) (z4 54) (z5 54) (z6 54) (z7 54) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v55 : { x : ℕ × ℕ // x = outputs (z1 55) (z2 55) (z3 55) (z4 55) (z5 55) (z6 55) (z7 55) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 55) (z2 55) (z3 55) (z4 55) (z5 55) (z6 55) (z7 55) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v56 : { x : ℕ × ℕ // x = outputs (z1 56) (z2 56) (z3 56) (z4 56) (z5 56) (z6 56) (z7 56) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 56) (z2 56) (z3 56) (z4 56) (z5 56) (z6 56) (z7 56) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v57 : { x : ℕ × ℕ // x = outputs (z1 57) (z2 57) (z3 57) (z4 57) (z5 57) (z6 57) (z7 57) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 57) (z2 57) (z3 57) (z4 57) (z5 57) (z6 57) (z7 57) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v58 : { x : ℕ × ℕ // x = outputs (z1 58) (z2 58) (z3 58) (z4 58) (z5 58) (z6 58) (z7 58) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 58) (z2 58) (z3 58) (z4 58) (z5 58) (z6 58) (z7 58) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v59 : { x : ℕ × ℕ // x = outputs (z1 59) (z2 59) (z3 59) (z4 59) (z5 59) (z6 59) (z7 59) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 59) (z2 59) (z3 59) (z4 59) (z5 59) (z6 59) (z7 59) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v60 : { x : ℕ × ℕ // x = outputs (z1 60) (z2 60) (z3 60) (z4 60) (z5 60) (z6 60) (z7 60) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 60) (z2 60) (z3 60) (z4 60) (z5 60) (z6 60) (z7 60) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v61 : { x : ℕ × ℕ // x = outputs (z1 61) (z2 61) (z3 61) (z4 61) (z5 61) (z6 61) (z7 61) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 61) (z2 61) (z3 61) (z4 61) (z5 61) (z6 61) (z7 61) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v62 : { x : ℕ × ℕ // x = outputs (z1 62) (z2 62) (z3 62) (z4 62) (z5 62) (z6 62) (z7 62) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 62) (z2 62) (z3 62) (z4 62) (z5 62) (z6 62) (z7 62) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def v63 : { x : ℕ × ℕ // x = outputs (z1 63) (z2 63) (z3 63) (z4 63) (z5 63) (z6 63) (z7 63) } := by
  refine ⟨?v, haveI _x : ?v = outputs (z1 63) (z2 63) (z3 63) (z4 63) (z5 63) (z6 63) (z7 63) := (by conv => rhs; reduce); ?_⟩
  decide +kernel
noncomputable def valPair : ℕ → ℕ × ℕ
  | 0 => v0.1
  | 1 => v1.1
  | 2 => v2.1
  | 3 => v3.1
  | 4 => v4.1
  | 5 => v5.1
  | 6 => v6.1
  | 7 => v7.1
  | 8 => v8.1
  | 9 => v9.1
  | 10 => v10.1
  | 11 => v11.1
  | 12 => v12.1
  | 13 => v13.1
  | 14 => v14.1
  | 15 => v15.1
  | 16 => v16.1
  | 17 => v17.1
  | 18 => v18.1
  | 19 => v19.1
  | 20 => v20.1
  | 21 => v21.1
  | 22 => v22.1
  | 23 => v23.1
  | 24 => v24.1
  | 25 => v25.1
  | 26 => v26.1
  | 27 => v27.1
  | 28 => v28.1
  | 29 => v29.1
  | 30 => v30.1
  | 31 => v31.1
  | 32 => v32.1
  | 33 => v33.1
  | 34 => v34.1
  | 35 => v35.1
  | 36 => v36.1
  | 37 => v37.1
  | 38 => v38.1
  | 39 => v39.1
  | 40 => v40.1
  | 41 => v41.1
  | 42 => v42.1
  | 43 => v43.1
  | 44 => v44.1
  | 45 => v45.1
  | 46 => v46.1
  | 47 => v47.1
  | 48 => v48.1
  | 49 => v49.1
  | 50 => v50.1
  | 51 => v51.1
  | 52 => v52.1
  | 53 => v53.1
  | 54 => v54.1
  | 55 => v55.1
  | 56 => v56.1
  | 57 => v57.1
  | 58 => v58.1
  | 59 => v59.1
  | 60 => v60.1
  | 61 => v61.1
  | 62 => v62.1
  | 63 => v63.1
  | _ => (0,0)
theorem valPair_eq : ∀ c < 64, valPair c = outputs (z1 c) (z2 c) (z3 c) (z4 c) (z5 c) (z6 c) (z7 c) := fun j hj => match j, hj with
  | 0, _ => v0.2
  | 1, _ => v1.2
  | 2, _ => v2.2
  | 3, _ => v3.2
  | 4, _ => v4.2
  | 5, _ => v5.2
  | 6, _ => v6.2
  | 7, _ => v7.2
  | 8, _ => v8.2
  | 9, _ => v9.2
  | 10, _ => v10.2
  | 11, _ => v11.2
  | 12, _ => v12.2
  | 13, _ => v13.2
  | 14, _ => v14.2
  | 15, _ => v15.2
  | 16, _ => v16.2
  | 17, _ => v17.2
  | 18, _ => v18.2
  | 19, _ => v19.2
  | 20, _ => v20.2
  | 21, _ => v21.2
  | 22, _ => v22.2
  | 23, _ => v23.2
  | 24, _ => v24.2
  | 25, _ => v25.2
  | 26, _ => v26.2
  | 27, _ => v27.2
  | 28, _ => v28.2
  | 29, _ => v29.2
  | 30, _ => v30.2
  | 31, _ => v31.2
  | 32, _ => v32.2
  | 33, _ => v33.2
  | 34, _ => v34.2
  | 35, _ => v35.2
  | 36, _ => v36.2
  | 37, _ => v37.2
  | 38, _ => v38.2
  | 39, _ => v39.2
  | 40, _ => v40.2
  | 41, _ => v41.2
  | 42, _ => v42.2
  | 43, _ => v43.2
  | 44, _ => v44.2
  | 45, _ => v45.2
  | 46, _ => v46.2
  | 47, _ => v47.2
  | 48, _ => v48.2
  | 49, _ => v49.2
  | 50, _ => v50.2
  | 51, _ => v51.2
  | 52, _ => v52.2
  | 53, _ => v53.2
  | 54, _ => v54.2
  | 55, _ => v55.2
  | 56, _ => v56.2
  | 57, _ => v57.2
  | 58, _ => v58.2
  | 59, _ => v59.2
  | 60, _ => v60.2
  | 61, _ => v61.2
  | 62, _ => v62.2
  | 63, _ => v63.2
  | _ + 64, h => absurd h (by omega)

noncomputable def check (loTab hiTab bias86 : ℕ) : Bool :=
  allRange 7 64 0 fun c =>
    bindZ (md (96 * nodes) (Nat.add (64 * (valPair c).1) bias86)) fun shL =>
    bindZ (md (96 * nodes) (Nat.add (64 * (valPair c).2) bias86)) fun shH =>
    allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shL) && allLe (nodes - 1) (shH >>> 96) hiTab
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev checked : check (buildLinTabS loLineW_q85 lastLoV_q85) (buildLinTabS hiLineW_q85 lastHiV_q85) (ones 96 nodes * 2^86) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem bound_q85 {a x : ℕ} (ha : a < 85) (hc : a.Coprime 85) (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi 85 a x - (x : ℝ) / ((85 : ℕ).totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  obtain ⟨hc_lt, hres_eq⟩ := G.dl_spec a ha hc
  let c := dl a
  change c < 64 at hc_lt
  change res c = a at hres_eq
  obtain ⟨M96,hM96⟩ : ∃ m : ℕ, m = 2^(96*nodes) := ⟨_,rfl⟩
  have hp := outputs_sound G hM96 z1 z2 z3 z4 z5 z6 z7 (good1 _) good2 good3 good4 good5 good6 good7 hc_lt (valPair_eq c hc_lt)
  change ((valPair c).1 : ZMod M96) = shortSum 85 (res c) M96 shortLoGen ∧ ((valPair c).2 : ZMod M96) = shortSum 85 (res c) M96 shortHiGen at hp
  rw [hres_eq] at hp
  have hphi : (85 : ℕ).totient = 64 := by decide
  have habs := shortBox_abs_q 85 64 hphi (by decide) (a := a)
  have hchk := checked
  unfold check at hchk
  have hall := (allRange_eq 7 64 0 _ (by decide)).mp hchk c hc_lt
  rw [Nat.zero_add] at hall
  simp only [bindZ_eq, Bool.and_eq_true] at hall
  obtain ⟨hLoChk,hHiChk⟩ := hall
  have hinvLo : (((64 * (valPair c).1 : ℕ)) : ZMod M96) =
      ∑ i ∈ range nodes, ((((85 : ℕ).totient : ℤ) * shortLoGen 85 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [Nat.cast_mul, hp.1, shortSum, Finset.mul_sum, hphi]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hinvHi : (((64 * (valPair c).2 : ℕ)) : ZMod M96) =
      ∑ i ∈ range nodes, ((((85 : ℕ).totient : ℤ) * shortHiGen 85 B0 logBin a (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
    rw [Nat.cast_mul, hp.2, shortSum, Finset.mul_sum, hphi]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hshLoW : md (96 * nodes) (Nat.add (64 * (valPair c).1) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((85 : ℕ).totient : ℤ) * shortLoGen 85 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).1) hinvLo
  have hshHiW : md (96 * nodes) (Nat.add (64 * (valPair c).2) (ones 96 nodes * 2 ^ 86)) =
      packed 96 nodes (fun k => (((85 : ℕ).totient : ℤ) * shortHiGen 85 B0 logBin a (4 * (start + k)) + (2 ^ 86 : ℤ)).toNat) :=
    unbias_M hM96 (fun k hk => (habs k hk).2) hinvHi
  have hsound : ∀ k < nodes, O08DScale17Boxes.Contains
      (boxWith 1 2 85 26 6 (4 * (start + k)) ((allNonzeroDivs B0 (nodeX k)).card) (sumLogDivs (allNonzeroDivs B0 (nodeX k)))
        (shortLoGen 85 B0 logBin a (4 * (start + k))) (shortHiGen 85 B0 logBin a (4 * (start + k))) (center B0 (nodeX k)))
      ((den 1 85 : ℝ) * O08DIntegerNode.psi 85 a (nodeX k)) := fun k hk => by
    have hs := sound16 (q := 85) (E := 26) (E0 := 6) (by decide) (by decide) (by decide) ha hc density_ok endpoint_ok (nodeX_ge_3 hk) (nodeX_lt_29_8 hk)
    dsimp only at hs
    rw [logBin_nodeX hk, (shortBox16_eq 85 B0 a _).1, (shortBox16_eq 85 B0 a _).2] at hs
    exact hs
  have hlin := linSpec_q85
  exact interval_of_allLe_bound (s := 1) (shMul := 2) (q := 85) (E := 26) (E0 := 6) (a := a) (nd := nodes)
    (xNode := nodeX) (jNode := fun k => 4 * (start + k)) (nzNode := fun k => (allNonzeroDivs B0 (nodeX k)).card) (sumLogNode := fun k => sumLogDivs (allNonzeroDivs B0 (nodeX k))) (cNode := fun k => center B0 (nodeX k))
    (by decide) (by decide) (by decide) (by decide) nodeX_0_le nodeX_last_ge hsound habs
    hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1 hlin.2.2.2.2.2 hlin.1 hlin.2.1 hshLoW hshHiW hLoChk hHiChk hx10 hx11


end
end O08DMod85.Q85
