import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0A

namespace Even4AP.Q12Fac0B
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.PackedPower PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.NodeMoments PrimePowerAP.AtomTuples PrimePowerAP.MomentWords
open Even4AP.Q12Mesh Even4AP.Q12BlocksB Even4AP.Q12Fac0A

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R0 : {v : ℕ // v = wideChunk 24 s3.packed24 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R1 : {v : ℕ // v = wideChunk 24 s3.packed24 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R2 : {v : ℕ // v = wideChunk 24 s3.packed24 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R3 : {v : ℕ // v = wideChunk 24 s3.packed24 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R4 : {v : ℕ // v = wideChunk 24 s3.packed24 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R5 : {v : ℕ // v = wideChunk 24 s3.packed24 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R6 : {v : ℕ // v = wideChunk 24 s3.packed24 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R7 : {v : ℕ // v = wideChunk 24 s3.packed24 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R8 : {v : ℕ // v = wideChunk 24 s3.packed24 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank3R9 : {v : ℕ // v = wideChunk 24 s3.packed24 9} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def wideBank3 : {v : List ℕ // v = spreadChunks 24 3 s3.packed24} :=
  ⟨[wideBank3R0.val, wideBank3R1.val, wideBank3R2.val, wideBank3R3.val, wideBank3R4.val, wideBank3R5.val, wideBank3R6.val, wideBank3R7.val, wideBank3R8.val, wideBank3R9.val], congrArg₂ List.cons wideBank3R0.property (congrArg₂ List.cons wideBank3R1.property (congrArg₂ List.cons wideBank3R2.property (congrArg₂ List.cons wideBank3R3.property (congrArg₂ List.cons wideBank3R4.property (congrArg₂ List.cons wideBank3R5.property (congrArg₂ List.cons wideBank3R6.property (congrArg₂ List.cons wideBank3R7.property (congrArg₂ List.cons wideBank3R8.property (congrArg₂ List.cons wideBank3R9.property ((rfl : ([] : List ℕ) = [])))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R0 : {v : ℕ // v = checkedBucket 3 24 0 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R1 : {v : ℕ // v = checkedBucket 3 24 1 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R2 : {v : ℕ // v = checkedBucket 3 24 2 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R3 : {v : ℕ // v = checkedBucket 3 24 3 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R4 : {v : ℕ // v = checkedBucket 3 24 4 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R5 : {v : ℕ // v = checkedBucket 3 24 5 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R6 : {v : ℕ // v = checkedBucket 3 24 6 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank4R7 : {v : ℕ // v = checkedBucket 3 24 7 wideBank3.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def outputBank4 : {v : List ℕ // v = (List.range (nC (3+1))).map (fun m => checkedBucket 3 24 m wideBank3.val wideBank1.val)} :=
  ⟨[outputBank4R0.val, outputBank4R1.val, outputBank4R2.val, outputBank4R3.val, outputBank4R4.val, outputBank4R5.val, outputBank4R6.val, outputBank4R7.val], congrArg₂ List.cons outputBank4R0.property (congrArg₂ List.cons outputBank4R1.property (congrArg₂ List.cons outputBank4R2.property (congrArg₂ List.cons outputBank4R3.property (congrArg₂ List.cons outputBank4R4.property (congrArg₂ List.cons outputBank4R5.property (congrArg₂ List.cons outputBank4R6.property (congrArg₂ List.cons outputBank4R7.property ((rfl : ([] : List ℕ) = [])))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBank4 : {v : ℕ // v = collectChunksM M21 24 (fun m => outputBank4.val.getD m 0) (nC (3+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def s4_res : {v : ℕ // v = step0Expr 3 24 s3.packed24} :=
  ⟨joinedBank4.val, joinedBank4.property.trans
    (step0_cached_eq 3 24 s3.packed24 wideBank3.val wideBank1.val outputBank4.val
      wideBank3.property (wideBank1.property.trans (if_neg (by decide)).symm) outputBank4.property)⟩

noncomputable def s4 : Layer0 4 :=
  step0 3 24 (by decide) (by decide) (by decide) (by decide) s3.packed24 s3.fits24 s3.eq (Or.inl (by decide)) (fun h => by cases h) s4_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R0 : {v : ℕ // v = wideChunk 24 s4.packed24 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R1 : {v : ℕ // v = wideChunk 24 s4.packed24 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R2 : {v : ℕ // v = wideChunk 24 s4.packed24 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R3 : {v : ℕ // v = wideChunk 24 s4.packed24 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R4 : {v : ℕ // v = wideChunk 24 s4.packed24 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R5 : {v : ℕ // v = wideChunk 24 s4.packed24 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R6 : {v : ℕ // v = wideChunk 24 s4.packed24 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank4R7 : {v : ℕ // v = wideChunk 24 s4.packed24 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def wideBank4 : {v : List ℕ // v = spreadChunks 24 4 s4.packed24} :=
  ⟨[wideBank4R0.val, wideBank4R1.val, wideBank4R2.val, wideBank4R3.val, wideBank4R4.val, wideBank4R5.val, wideBank4R6.val, wideBank4R7.val], congrArg₂ List.cons wideBank4R0.property (congrArg₂ List.cons wideBank4R1.property (congrArg₂ List.cons wideBank4R2.property (congrArg₂ List.cons wideBank4R3.property (congrArg₂ List.cons wideBank4R4.property (congrArg₂ List.cons wideBank4R5.property (congrArg₂ List.cons wideBank4R6.property (congrArg₂ List.cons wideBank4R7.property ((rfl : ([] : List ℕ) = [])))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank5R0 : {v : ℕ // v = checkedBucket 4 24 0 wideBank4.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank5R1 : {v : ℕ // v = checkedBucket 4 24 1 wideBank4.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank5R2 : {v : ℕ // v = checkedBucket 4 24 2 wideBank4.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank5R3 : {v : ℕ // v = checkedBucket 4 24 3 wideBank4.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank5R4 : {v : ℕ // v = checkedBucket 4 24 4 wideBank4.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank5R5 : {v : ℕ // v = checkedBucket 4 24 5 wideBank4.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def outputBank5 : {v : List ℕ // v = (List.range (nC (4+1))).map (fun m => checkedBucket 4 24 m wideBank4.val wideBank1.val)} :=
  ⟨[outputBank5R0.val, outputBank5R1.val, outputBank5R2.val, outputBank5R3.val, outputBank5R4.val, outputBank5R5.val], congrArg₂ List.cons outputBank5R0.property (congrArg₂ List.cons outputBank5R1.property (congrArg₂ List.cons outputBank5R2.property (congrArg₂ List.cons outputBank5R3.property (congrArg₂ List.cons outputBank5R4.property (congrArg₂ List.cons outputBank5R5.property ((rfl : ([] : List ℕ) = [])))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBank5 : {v : ℕ // v = collectChunksM M21 24 (fun m => outputBank5.val.getD m 0) (nC (4+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def s5_res : {v : ℕ // v = step0Expr 4 24 s4.packed24} :=
  ⟨joinedBank5.val, joinedBank5.property.trans
    (step0_cached_eq 4 24 s4.packed24 wideBank4.val wideBank1.val outputBank5.val
      wideBank4.property (wideBank1.property.trans (if_neg (by decide)).symm) outputBank5.property)⟩

noncomputable def s5 : Layer0 5 :=
  step0 4 24 (by decide) (by decide) (by decide) (by decide) s4.packed24 s4.fits24 s4.eq (Or.inl (by decide)) (fun h => by cases h) s5_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank5R0 : {v : ℕ // v = wideChunk 24 s5.packed24 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank5R1 : {v : ℕ // v = wideChunk 24 s5.packed24 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank5R2 : {v : ℕ // v = wideChunk 24 s5.packed24 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank5R3 : {v : ℕ // v = wideChunk 24 s5.packed24 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank5R4 : {v : ℕ // v = wideChunk 24 s5.packed24 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank5R5 : {v : ℕ // v = wideChunk 24 s5.packed24 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def wideBank5 : {v : List ℕ // v = spreadChunks 24 5 s5.packed24} :=
  ⟨[wideBank5R0.val, wideBank5R1.val, wideBank5R2.val, wideBank5R3.val, wideBank5R4.val, wideBank5R5.val], congrArg₂ List.cons wideBank5R0.property (congrArg₂ List.cons wideBank5R1.property (congrArg₂ List.cons wideBank5R2.property (congrArg₂ List.cons wideBank5R3.property (congrArg₂ List.cons wideBank5R4.property (congrArg₂ List.cons wideBank5R5.property ((rfl : ([] : List ℕ) = [])))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank6R0 : {v : ℕ // v = checkedBucket 5 24 0 wideBank5.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank6R1 : {v : ℕ // v = checkedBucket 5 24 1 wideBank5.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank6R2 : {v : ℕ // v = checkedBucket 5 24 2 wideBank5.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank6R3 : {v : ℕ // v = checkedBucket 5 24 3 wideBank5.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def outputBank6 : {v : List ℕ // v = (List.range (nC (5+1))).map (fun m => checkedBucket 5 24 m wideBank5.val wideBank1.val)} :=
  ⟨[outputBank6R0.val, outputBank6R1.val, outputBank6R2.val, outputBank6R3.val], congrArg₂ List.cons outputBank6R0.property (congrArg₂ List.cons outputBank6R1.property (congrArg₂ List.cons outputBank6R2.property (congrArg₂ List.cons outputBank6R3.property ((rfl : ([] : List ℕ) = [])))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBank6 : {v : ℕ // v = collectChunksM M21 24 (fun m => outputBank6.val.getD m 0) (nC (5+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def s6_res : {v : ℕ // v = step0Expr 5 24 s5.packed24} :=
  ⟨joinedBank6.val, joinedBank6.property.trans
    (step0_cached_eq 5 24 s5.packed24 wideBank5.val wideBank1.val outputBank6.val
      wideBank5.property (wideBank1.property.trans (if_neg (by decide)).symm) outputBank6.property)⟩

noncomputable def s6 : Layer0 6 :=
  step0 5 24 (by decide) (by decide) (by decide) (by decide) s5.packed24 s5.fits24 s5.eq (Or.inl (by decide)) (fun h => by cases h) s6_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank6R0 : {v : ℕ // v = wideChunk 24 s6.packed24 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank6R1 : {v : ℕ // v = wideChunk 24 s6.packed24 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank6R2 : {v : ℕ // v = wideChunk 24 s6.packed24 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank6R3 : {v : ℕ // v = wideChunk 24 s6.packed24 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def wideBank6 : {v : List ℕ // v = spreadChunks 24 6 s6.packed24} :=
  ⟨[wideBank6R0.val, wideBank6R1.val, wideBank6R2.val, wideBank6R3.val], congrArg₂ List.cons wideBank6R0.property (congrArg₂ List.cons wideBank6R1.property (congrArg₂ List.cons wideBank6R2.property (congrArg₂ List.cons wideBank6R3.property ((rfl : ([] : List ℕ) = [])))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank7R0 : {v : ℕ // v = checkedBucket 6 24 0 wideBank6.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank7R1 : {v : ℕ // v = checkedBucket 6 24 1 wideBank6.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def outputBank7 : {v : List ℕ // v = (List.range (nC (6+1))).map (fun m => checkedBucket 6 24 m wideBank6.val wideBank1.val)} :=
  ⟨[outputBank7R0.val, outputBank7R1.val], congrArg₂ List.cons outputBank7R0.property (congrArg₂ List.cons outputBank7R1.property ((rfl : ([] : List ℕ) = [])))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBank7 : {v : ℕ // v = collectChunksM M21 24 (fun m => outputBank7.val.getD m 0) (nC (6+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def s7_res : {v : ℕ // v = step0Expr 6 24 s6.packed24} :=
  ⟨joinedBank7.val, joinedBank7.property.trans
    (step0_cached_eq 6 24 s6.packed24 wideBank6.val wideBank1.val outputBank7.val
      wideBank6.property (wideBank1.property.trans (if_neg (by decide)).symm) outputBank7.property)⟩

noncomputable def s7 : Layer0 7 :=
  step0 6 24 (by decide) (by decide) (by decide) (by decide) s6.packed24 s6.fits24 s6.eq (Or.inl (by decide)) (fun h => by cases h) s7_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_4_lo : {v : ℕ // v = momentFromChunks 24 4 6 (cut0_12 4 false - 6 * M21) (offset12 4 false) s4.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_4_lo_eq :
    m0_4_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 4 false) (F0Poly 4).coeff (cut0_12 4 false + 4 * i)) := by
  rw [m0_4_lo.property]
  have hm := momentFromChunks_eq 24 4 6 (cut0_12 4 false - 6 * M21) (offset12 4 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 4).coeff s4.fits24 s4.packed24 s4.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 6 * M21 + (cut0_12 4 false - 6 * M21 + 4 * i) = cut0_12 4 false + 4 * i := by
    have h0 : 6 * M21 ≤ cut0_12 4 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_4_hi : {v : ℕ // v = momentFromChunks 24 4 6 (cut0_12 4 true - 6 * M21) (offset12 4 true) s4.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_4_hi_eq :
    m0_4_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 4 true) (F0Poly 4).coeff (cut0_12 4 true + 4 * i)) := by
  rw [m0_4_hi.property]
  have hm := momentFromChunks_eq 24 4 6 (cut0_12 4 true - 6 * M21) (offset12 4 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 4).coeff s4.fits24 s4.packed24 s4.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 6 * M21 + (cut0_12 4 true - 6 * M21 + 4 * i) = cut0_12 4 true + 4 * i := by
    have h0 : 6 * M21 ≤ cut0_12 4 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_5_lo : {v : ℕ // v = momentFromChunks 24 5 4 (cut0_12 5 false - 4 * M21) (offset12 5 false) s5.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_5_lo_eq :
    m0_5_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 5 false) (F0Poly 5).coeff (cut0_12 5 false + 4 * i)) := by
  rw [m0_5_lo.property]
  have hm := momentFromChunks_eq 24 5 4 (cut0_12 5 false - 4 * M21) (offset12 5 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 5).coeff s5.fits24 s5.packed24 s5.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 4 * M21 + (cut0_12 5 false - 4 * M21 + 4 * i) = cut0_12 5 false + 4 * i := by
    have h0 : 4 * M21 ≤ cut0_12 5 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_5_hi : {v : ℕ // v = momentFromChunks 24 5 4 (cut0_12 5 true - 4 * M21) (offset12 5 true) s5.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_5_hi_eq :
    m0_5_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 5 true) (F0Poly 5).coeff (cut0_12 5 true + 4 * i)) := by
  rw [m0_5_hi.property]
  have hm := momentFromChunks_eq 24 5 4 (cut0_12 5 true - 4 * M21) (offset12 5 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 5).coeff s5.fits24 s5.packed24 s5.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 4 * M21 + (cut0_12 5 true - 4 * M21 + 4 * i) = cut0_12 5 true + 4 * i := by
    have h0 : 4 * M21 ≤ cut0_12 5 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_6_lo : {v : ℕ // v = momentFromChunks 24 6 2 (cut0_12 6 false - 2 * M21) (offset12 6 false) s6.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_6_lo_eq :
    m0_6_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 6 false) (F0Poly 6).coeff (cut0_12 6 false + 4 * i)) := by
  rw [m0_6_lo.property]
  have hm := momentFromChunks_eq 24 6 2 (cut0_12 6 false - 2 * M21) (offset12 6 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 6).coeff s6.fits24 s6.packed24 s6.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 2 * M21 + (cut0_12 6 false - 2 * M21 + 4 * i) = cut0_12 6 false + 4 * i := by
    have h0 : 2 * M21 ≤ cut0_12 6 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_6_hi : {v : ℕ // v = momentFromChunks 24 6 2 (cut0_12 6 true - 2 * M21) (offset12 6 true) s6.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_6_hi_eq :
    m0_6_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 6 true) (F0Poly 6).coeff (cut0_12 6 true + 4 * i)) := by
  rw [m0_6_hi.property]
  have hm := momentFromChunks_eq 24 6 2 (cut0_12 6 true - 2 * M21) (offset12 6 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 6).coeff s6.fits24 s6.packed24 s6.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 2 * M21 + (cut0_12 6 true - 2 * M21 + 4 * i) = cut0_12 6 true + 4 * i := by
    have h0 : 2 * M21 ≤ cut0_12 6 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_7_lo : {v : ℕ // v = momentFromChunks 24 7 0 (cut0_12 7 false - 0 * M21) (offset12 7 false) s7.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_7_lo_eq :
    m0_7_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 7 false) (F0Poly 7).coeff (cut0_12 7 false + 4 * i)) := by
  rw [m0_7_lo.property]
  have hm := momentFromChunks_eq 24 7 0 (cut0_12 7 false - 0 * M21) (offset12 7 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 7).coeff s7.fits24 s7.packed24 s7.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 0 * M21 + (cut0_12 7 false - 0 * M21 + 4 * i) = cut0_12 7 false + 4 * i := by
    have h0 : 0 * M21 ≤ cut0_12 7 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_7_hi : {v : ℕ // v = momentFromChunks 24 7 0 (cut0_12 7 true - 0 * M21) (offset12 7 true) s7.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_7_hi_eq :
    m0_7_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 7 true) (F0Poly 7).coeff (cut0_12 7 true + 4 * i)) := by
  rw [m0_7_hi.property]
  have hm := momentFromChunks_eq 24 7 0 (cut0_12 7 true - 0 * M21) (offset12 7 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 7).coeff s7.fits24 s7.packed24 s7.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 0 * M21 + (cut0_12 7 true - 0 * M21 + 4 * i) = cut0_12 7 true + 4 * i := by
    have h0 : 0 * M21 ≤ cut0_12 7 true := by decide
    omega
  rw [hadd]

end Even4AP.Q12Fac0B
