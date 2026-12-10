import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Calc85A
namespace O08DMod85.Q85
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile O08DScale16Edges O08DModCommon O08DHist16 O08DProduct
noncomputable section
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c61 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c62 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p1c63 : { x : ℕ // x = O08DHalf.start halfPlan (lenBits 2) z1 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.start halfPlan (lenBits 2) z1 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y1 : ℕ → ℕ
  | 0 => p1c0.1
  | 1 => p1c1.1
  | 2 => p1c2.1
  | 3 => p1c3.1
  | 4 => p1c4.1
  | 5 => p1c5.1
  | 6 => p1c6.1
  | 7 => p1c7.1
  | 8 => p1c8.1
  | 9 => p1c9.1
  | 10 => p1c10.1
  | 11 => p1c11.1
  | 12 => p1c12.1
  | 13 => p1c13.1
  | 14 => p1c14.1
  | 15 => p1c15.1
  | 16 => p1c16.1
  | 17 => p1c17.1
  | 18 => p1c18.1
  | 19 => p1c19.1
  | 20 => p1c20.1
  | 21 => p1c21.1
  | 22 => p1c22.1
  | 23 => p1c23.1
  | 24 => p1c24.1
  | 25 => p1c25.1
  | 26 => p1c26.1
  | 27 => p1c27.1
  | 28 => p1c28.1
  | 29 => p1c29.1
  | 30 => p1c30.1
  | 31 => p1c31.1
  | 32 => p1c32.1
  | 33 => p1c33.1
  | 34 => p1c34.1
  | 35 => p1c35.1
  | 36 => p1c36.1
  | 37 => p1c37.1
  | 38 => p1c38.1
  | 39 => p1c39.1
  | 40 => p1c40.1
  | 41 => p1c41.1
  | 42 => p1c42.1
  | 43 => p1c43.1
  | 44 => p1c44.1
  | 45 => p1c45.1
  | 46 => p1c46.1
  | 47 => p1c47.1
  | 48 => p1c48.1
  | 49 => p1c49.1
  | 50 => p1c50.1
  | 51 => p1c51.1
  | 52 => p1c52.1
  | 53 => p1c53.1
  | 54 => p1c54.1
  | 55 => p1c55.1
  | 56 => p1c56.1
  | 57 => p1c57.1
  | 58 => p1c58.1
  | 59 => p1c59.1
  | 60 => p1c60.1
  | 61 => p1c61.1
  | 62 => p1c62.1
  | 63 => p1c63.1
  | _ => 0
theorem halfGood1 : O08DHalf.Good G halfPlan 1 (lenBits 2) y1 := by
  apply O08DHalf.initial halfSpec z1 y1 (fun c hc => eval_rowExp_eq c hc)
  change ∀ c < 64, y1 c = O08DHalf.start halfPlan (lenBits 2) z1 c
  exact fun j hj => match j, hj with
  | 0, _ => p1c0.2
  | 1, _ => p1c1.2
  | 2, _ => p1c2.2
  | 3, _ => p1c3.2
  | 4, _ => p1c4.2
  | 5, _ => p1c5.2
  | 6, _ => p1c6.2
  | 7, _ => p1c7.2
  | 8, _ => p1c8.2
  | 9, _ => p1c9.2
  | 10, _ => p1c10.2
  | 11, _ => p1c11.2
  | 12, _ => p1c12.2
  | 13, _ => p1c13.2
  | 14, _ => p1c14.2
  | 15, _ => p1c15.2
  | 16, _ => p1c16.2
  | 17, _ => p1c17.2
  | 18, _ => p1c18.2
  | 19, _ => p1c19.2
  | 20, _ => p1c20.2
  | 21, _ => p1c21.2
  | 22, _ => p1c22.2
  | 23, _ => p1c23.2
  | 24, _ => p1c24.2
  | 25, _ => p1c25.2
  | 26, _ => p1c26.2
  | 27, _ => p1c27.2
  | 28, _ => p1c28.2
  | 29, _ => p1c29.2
  | 30, _ => p1c30.2
  | 31, _ => p1c31.2
  | 32, _ => p1c32.2
  | 33, _ => p1c33.2
  | 34, _ => p1c34.2
  | 35, _ => p1c35.2
  | 36, _ => p1c36.2
  | 37, _ => p1c37.2
  | 38, _ => p1c38.2
  | 39, _ => p1c39.2
  | 40, _ => p1c40.2
  | 41, _ => p1c41.2
  | 42, _ => p1c42.2
  | 43, _ => p1c43.2
  | 44, _ => p1c44.2
  | 45, _ => p1c45.2
  | 46, _ => p1c46.2
  | 47, _ => p1c47.2
  | 48, _ => p1c48.2
  | 49, _ => p1c49.2
  | 50, _ => p1c50.2
  | 51, _ => p1c51.2
  | 52, _ => p1c52.2
  | 53, _ => p1c53.2
  | 54, _ => p1c54.2
  | 55, _ => p1c55.2
  | 56, _ => p1c56.2
  | 57, _ => p1c57.2
  | 58, _ => p1c58.2
  | 59, _ => p1c59.2
  | 60, _ => p1c60.2
  | 61, _ => p1c61.2
  | 62, _ => p1c62.2
  | 63, _ => p1c63.2
  | _ + 64, h => absurd h (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c0 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c1 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c2 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c3 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c4 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c5 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c6 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c7 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c8 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c9 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c10 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c11 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c12 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c13 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c14 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c15 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c16 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c17 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c18 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c19 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c20 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c21 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c22 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c23 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c24 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c25 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c26 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c27 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c28 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c29 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c30 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c31 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c32 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c33 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c34 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c35 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c36 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c37 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c38 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c39 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c40 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c41 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c42 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c43 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c44 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c45 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c46 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c47 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c48 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c49 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c50 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c51 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c52 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c53 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c54 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c55 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c56 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c57 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c58 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c59 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 59 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c60 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 60 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 60 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c61 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 61 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 61 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c62 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 62 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 62 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p2c63 : { x : ℕ // x = O08DHalf.sqAt halfPlan (lenBits 2) y1 63 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.sqAt halfPlan (lenBits 2) y1 63 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
noncomputable def y2 : ℕ → ℕ
  | 0 => p2c0.1
  | 1 => p2c1.1
  | 2 => p2c2.1
  | 3 => p2c3.1
  | 4 => p2c4.1
  | 5 => p2c5.1
  | 6 => p2c6.1
  | 7 => p2c7.1
  | 8 => p2c8.1
  | 9 => p2c9.1
  | 10 => p2c10.1
  | 11 => p2c11.1
  | 12 => p2c12.1
  | 13 => p2c13.1
  | 14 => p2c14.1
  | 15 => p2c15.1
  | 16 => p2c16.1
  | 17 => p2c17.1
  | 18 => p2c18.1
  | 19 => p2c19.1
  | 20 => p2c20.1
  | 21 => p2c21.1
  | 22 => p2c22.1
  | 23 => p2c23.1
  | 24 => p2c24.1
  | 25 => p2c25.1
  | 26 => p2c26.1
  | 27 => p2c27.1
  | 28 => p2c28.1
  | 29 => p2c29.1
  | 30 => p2c30.1
  | 31 => p2c31.1
  | 32 => p2c32.1
  | 33 => p2c33.1
  | 34 => p2c34.1
  | 35 => p2c35.1
  | 36 => p2c36.1
  | 37 => p2c37.1
  | 38 => p2c38.1
  | 39 => p2c39.1
  | 40 => p2c40.1
  | 41 => p2c41.1
  | 42 => p2c42.1
  | 43 => p2c43.1
  | 44 => p2c44.1
  | 45 => p2c45.1
  | 46 => p2c46.1
  | 47 => p2c47.1
  | 48 => p2c48.1
  | 49 => p2c49.1
  | 50 => p2c50.1
  | 51 => p2c51.1
  | 52 => p2c52.1
  | 53 => p2c53.1
  | 54 => p2c54.1
  | 55 => p2c55.1
  | 56 => p2c56.1
  | 57 => p2c57.1
  | 58 => p2c58.1
  | 59 => p2c59.1
  | 60 => p2c60.1
  | 61 => p2c61.1
  | 62 => p2c62.1
  | 63 => p2c63.1
  | _ => 0
theorem halfGood2 : O08DHalf.Good G halfPlan 2 (lenBits 2) y2 := by
  apply O08DHalf.next halfSpec y1 y1 y2 (O08DHalf.good_le halfGood1 (by decide : lenBits 2 ≤ lenBits 2)) (O08DHalf.good_le halfGood1 (by decide : lenBits 2 ≤ lenBits 2))
  intro t ht
  rw [← O08DHalf.sqAt_eq halfSpec halfTwist]
  have hh : ∀ c < 64, y2 c = O08DHalf.sqAt halfPlan (lenBits 2) y1 c := fun j hj => match j, hj with
    | 0, _ => p2c0.2
    | 1, _ => p2c1.2
    | 2, _ => p2c2.2
    | 3, _ => p2c3.2
    | 4, _ => p2c4.2
    | 5, _ => p2c5.2
    | 6, _ => p2c6.2
    | 7, _ => p2c7.2
    | 8, _ => p2c8.2
    | 9, _ => p2c9.2
    | 10, _ => p2c10.2
    | 11, _ => p2c11.2
    | 12, _ => p2c12.2
    | 13, _ => p2c13.2
    | 14, _ => p2c14.2
    | 15, _ => p2c15.2
    | 16, _ => p2c16.2
    | 17, _ => p2c17.2
    | 18, _ => p2c18.2
    | 19, _ => p2c19.2
    | 20, _ => p2c20.2
    | 21, _ => p2c21.2
    | 22, _ => p2c22.2
    | 23, _ => p2c23.2
    | 24, _ => p2c24.2
    | 25, _ => p2c25.2
    | 26, _ => p2c26.2
    | 27, _ => p2c27.2
    | 28, _ => p2c28.2
    | 29, _ => p2c29.2
    | 30, _ => p2c30.2
    | 31, _ => p2c31.2
    | 32, _ => p2c32.2
    | 33, _ => p2c33.2
    | 34, _ => p2c34.2
    | 35, _ => p2c35.2
    | 36, _ => p2c36.2
    | 37, _ => p2c37.2
    | 38, _ => p2c38.2
    | 39, _ => p2c39.2
    | 40, _ => p2c40.2
    | 41, _ => p2c41.2
    | 42, _ => p2c42.2
    | 43, _ => p2c43.2
    | 44, _ => p2c44.2
    | 45, _ => p2c45.2
    | 46, _ => p2c46.2
    | 47, _ => p2c47.2
    | 48, _ => p2c48.2
    | 49, _ => p2c49.2
    | 50, _ => p2c50.2
    | 51, _ => p2c51.2
    | 52, _ => p2c52.2
    | 53, _ => p2c53.2
    | 54, _ => p2c54.2
    | 55, _ => p2c55.2
    | 56, _ => p2c56.2
    | 57, _ => p2c57.2
    | 58, _ => p2c58.2
    | 59, _ => p2c59.2
    | 60, _ => p2c60.2
    | 61, _ => p2c61.2
    | 62, _ => p2c62.2
    | 63, _ => p2c63.2
    | _ + 64, h => absurd h (by omega)

  exact hh t ht
noncomputable def z2 := O08DHalf.recover halfPlan (lenBits 2) y2
theorem good2 : Valid G 2 (lenBits 2) z2 := O08DHalf.recover_valid halfSpec halfGood2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c0 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 0 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 0 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c1 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 1 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 1 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c2 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 2 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 2 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c3 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 3 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 3 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c4 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 4 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 4 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c5 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 5 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 5 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c6 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 6 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 6 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c7 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 7 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 7 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c8 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 8 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 8 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c9 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 9 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 9 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c10 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 10 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 10 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c11 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 11 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 11 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c12 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 12 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 12 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c13 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 13 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 13 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c14 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 14 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 14 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c15 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 15 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 15 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c16 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 16 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 16 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c17 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 17 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 17 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c18 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 18 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 18 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c19 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 19 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 19 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c20 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 20 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 20 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c21 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 21 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 21 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c22 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 22 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 22 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c23 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 23 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 23 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c24 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 24 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 24 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c25 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 25 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 25 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c26 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 26 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 26 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c27 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 27 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 27 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c28 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 28 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 28 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c29 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 29 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 29 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c30 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 30 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 30 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c31 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 31 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 31 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c32 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 32 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 32 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c33 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 33 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 33 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c34 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 34 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 34 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c35 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 35 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 35 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c36 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 36 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 36 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c37 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 37 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 37 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c38 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 38 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 38 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c39 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 39 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 39 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c40 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 40 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 40 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c41 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 41 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 41 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c42 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 42 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 42 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c43 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 43 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 43 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c44 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 44 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 44 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c45 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 45 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 45 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c46 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 46 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 46 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c47 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 47 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 47 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c48 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 48 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 48 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c49 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 49 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 49 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c50 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 50 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 50 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c51 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 51 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 51 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c52 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 52 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 52 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c53 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 53 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 53 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c54 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 54 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 54 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c55 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 55 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 55 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c56 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 56 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 56 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c57 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 57 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 57 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c58 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 58 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 58 := (by conv => rhs; whnf); ?_⟩
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def p3c59 : { x : ℕ // x = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 59 } := by
  refine ⟨?v, haveI _x : ?v = O08DHalf.mulAt halfPlan (lenBits 3) y1 y2 59 := (by conv => rhs; whnf); ?_⟩
  decide +kernel

end
end O08DMod85.Q85
