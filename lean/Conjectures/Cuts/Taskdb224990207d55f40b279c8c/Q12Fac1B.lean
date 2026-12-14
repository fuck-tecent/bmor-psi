import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac1A

namespace Even4AP.Q12Fac1B
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.PackedPower PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.NodeMoments PrimePowerAP.AtomTuples PrimePowerAP.MomentWords
open Even4AP.Q12Mesh Even4AP.Q12BlocksB Even4AP.Q12Fac0A Even4AP.Q12Fac1A

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R0 : {v : ℕ // v = wideChunk 18 b3.packed18 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R1 : {v : ℕ // v = wideChunk 18 b3.packed18 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R2 : {v : ℕ // v = wideChunk 18 b3.packed18 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R3 : {v : ℕ // v = wideChunk 18 b3.packed18 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R4 : {v : ℕ // v = wideChunk 18 b3.packed18 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R5 : {v : ℕ // v = wideChunk 18 b3.packed18 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R6 : {v : ℕ // v = wideChunk 18 b3.packed18 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R7 : {v : ℕ // v = wideChunk 18 b3.packed18 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R8 : {v : ℕ // v = wideChunk 18 b3.packed18 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide3R9 : {v : ℕ // v = wideChunk 18 b3.packed18 9} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedWide3 : {v : List ℕ // v = spreadChunks 18 3 b3.packed18} :=
  ⟨[signedWide3R0.val, signedWide3R1.val, signedWide3R2.val, signedWide3R3.val, signedWide3R4.val, signedWide3R5.val, signedWide3R6.val, signedWide3R7.val, signedWide3R8.val, signedWide3R9.val], (congrArg₂ List.cons signedWide3R0.property (congrArg₂ List.cons signedWide3R1.property (congrArg₂ List.cons signedWide3R2.property (congrArg₂ List.cons signedWide3R3.property (congrArg₂ List.cons signedWide3R4.property (congrArg₂ List.cons signedWide3R5.property (congrArg₂ List.cons signedWide3R6.property (congrArg₂ List.cons signedWide3R7.property (congrArg₂ List.cons signedWide3R8.property (congrArg₂ List.cons signedWide3R9.property ((rfl : ([] : List ℕ) = []))))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R0 : {v : ℕ // v = signedCheckedBucket 3 18 0 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R1 : {v : ℕ // v = signedCheckedBucket 3 18 1 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R2 : {v : ℕ // v = signedCheckedBucket 3 18 2 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R3Neg : {v : ℕ // v = originalNegative 3 3 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R3Value : {v : ℕ // v = afterNegative 3 3 signedCells4R3Neg.val signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells4R3 : {v : ℕ // v = signedCheckedBucket 3 18 3 signedWide3.val signedWide1.val} :=
  ⟨signedCells4R3Value.val, signedCells4R3Value.property.trans (afterNegative_eq 3 3 signedCells4R3Neg.val signedWide3.val signedWide1.val
    signedCells4R3Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R4Neg : {v : ℕ // v = originalNegative 3 4 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R4Value : {v : ℕ // v = afterNegative 3 4 signedCells4R4Neg.val signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells4R4 : {v : ℕ // v = signedCheckedBucket 3 18 4 signedWide3.val signedWide1.val} :=
  ⟨signedCells4R4Value.val, signedCells4R4Value.property.trans (afterNegative_eq 3 4 signedCells4R4Neg.val signedWide3.val signedWide1.val
    signedCells4R4Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R5Neg : {v : ℕ // v = originalNegative 3 5 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R5Value : {v : ℕ // v = afterNegative 3 5 signedCells4R5Neg.val signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells4R5 : {v : ℕ // v = signedCheckedBucket 3 18 5 signedWide3.val signedWide1.val} :=
  ⟨signedCells4R5Value.val, signedCells4R5Value.property.trans (afterNegative_eq 3 5 signedCells4R5Neg.val signedWide3.val signedWide1.val
    signedCells4R5Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R6Neg : {v : ℕ // v = originalNegative 3 6 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R6Value : {v : ℕ // v = afterNegative 3 6 signedCells4R6Neg.val signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells4R6 : {v : ℕ // v = signedCheckedBucket 3 18 6 signedWide3.val signedWide1.val} :=
  ⟨signedCells4R6Value.val, signedCells4R6Value.property.trans (afterNegative_eq 3 6 signedCells4R6Neg.val signedWide3.val signedWide1.val
    signedCells4R6Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R7Neg : {v : ℕ // v = originalNegative 3 7 signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells4R7Value : {v : ℕ // v = afterNegative 3 7 signedCells4R7Neg.val signedWide3.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells4R7 : {v : ℕ // v = signedCheckedBucket 3 18 7 signedWide3.val signedWide1.val} :=
  ⟨signedCells4R7Value.val, signedCells4R7Value.property.trans (afterNegative_eq 3 7 signedCells4R7Neg.val signedWide3.val signedWide1.val
    signedCells4R7Neg.property)⟩

private noncomputable def signedCells4 : {v : List ℕ // v = (List.range (nC (3+1))).map (fun m => signedCheckedBucket 3 18 m signedWide3.val signedWide1.val)} :=
  ⟨[signedCells4R0.val, signedCells4R1.val, signedCells4R2.val, signedCells4R3.val, signedCells4R4.val, signedCells4R5.val, signedCells4R6.val, signedCells4R7.val], (congrArg₂ List.cons signedCells4R0.property (congrArg₂ List.cons signedCells4R1.property (congrArg₂ List.cons signedCells4R2.property (congrArg₂ List.cons signedCells4R3.property (congrArg₂ List.cons signedCells4R4.property (congrArg₂ List.cons signedCells4R5.property (congrArg₂ List.cons signedCells4R6.property (congrArg₂ List.cons signedCells4R7.property ((rfl : ([] : List ℕ) = []))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedJoin4 : {v : ℕ // v = collectChunksM M21 18 (fun m => signedCells4.val.getD m 0) (nC (3+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b4_res : {v : ℕ // v = stepSignedExpr 3 18 b3.packed18} :=
  ⟨signedJoin4.val, signedJoin4.property.trans
    (stepSignedCached 3 18 b3.packed18 signedWide3.val signedWide1.val signedCells4.val signedWide3.property (signedWide1.property.trans (if_neg (by decide : ¬ (18:ℕ) = 10)).symm) signedCells4.property)⟩

noncomputable def b4 : SignedLayer 4 :=
  stepSigned 3 18 131072 (by decide) (by decide) (by decide) (by decide) (fun j => b3.fp j + 131072 - b3.fn j) (fun j hj => by change b3.fp j + 131072 - b3.fn j < 2^18; have := b3.hp j hj; omega) (fun j hj => by change b3.fp j + 131072 - b3.fn j < 2^18; have := b3.hp j hj; omega) rfl (fun h => by cases h) (fun j hj => by have hn := b3.hn j hj; have hd := b3.diff j hj; omega) b3.packed18 b3.eq (Or.inl (by decide)) b4_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R0 : {v : ℕ // v = wideChunk 18 b4.packed18 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R1 : {v : ℕ // v = wideChunk 18 b4.packed18 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R2 : {v : ℕ // v = wideChunk 18 b4.packed18 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R3 : {v : ℕ // v = wideChunk 18 b4.packed18 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R4 : {v : ℕ // v = wideChunk 18 b4.packed18 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R5 : {v : ℕ // v = wideChunk 18 b4.packed18 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R6 : {v : ℕ // v = wideChunk 18 b4.packed18 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide4R7 : {v : ℕ // v = wideChunk 18 b4.packed18 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedWide4 : {v : List ℕ // v = spreadChunks 18 4 b4.packed18} :=
  ⟨[signedWide4R0.val, signedWide4R1.val, signedWide4R2.val, signedWide4R3.val, signedWide4R4.val, signedWide4R5.val, signedWide4R6.val, signedWide4R7.val], (congrArg₂ List.cons signedWide4R0.property (congrArg₂ List.cons signedWide4R1.property (congrArg₂ List.cons signedWide4R2.property (congrArg₂ List.cons signedWide4R3.property (congrArg₂ List.cons signedWide4R4.property (congrArg₂ List.cons signedWide4R5.property (congrArg₂ List.cons signedWide4R6.property (congrArg₂ List.cons signedWide4R7.property ((rfl : ([] : List ℕ) = []))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R0 : {v : ℕ // v = signedCheckedBucket 4 18 0 signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R1 : {v : ℕ // v = signedCheckedBucket 4 18 1 signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R2 : {v : ℕ // v = signedCheckedBucket 4 18 2 signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R3Neg : {v : ℕ // v = originalNegative 4 3 signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R3Value : {v : ℕ // v = afterNegative 4 3 signedCells5R3Neg.val signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells5R3 : {v : ℕ // v = signedCheckedBucket 4 18 3 signedWide4.val signedWide1.val} :=
  ⟨signedCells5R3Value.val, signedCells5R3Value.property.trans (afterNegative_eq 4 3 signedCells5R3Neg.val signedWide4.val signedWide1.val
    signedCells5R3Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R4Neg : {v : ℕ // v = originalNegative 4 4 signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R4Value : {v : ℕ // v = afterNegative 4 4 signedCells5R4Neg.val signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells5R4 : {v : ℕ // v = signedCheckedBucket 4 18 4 signedWide4.val signedWide1.val} :=
  ⟨signedCells5R4Value.val, signedCells5R4Value.property.trans (afterNegative_eq 4 4 signedCells5R4Neg.val signedWide4.val signedWide1.val
    signedCells5R4Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R5Neg : {v : ℕ // v = originalNegative 4 5 signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells5R5Value : {v : ℕ // v = afterNegative 4 5 signedCells5R5Neg.val signedWide4.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells5R5 : {v : ℕ // v = signedCheckedBucket 4 18 5 signedWide4.val signedWide1.val} :=
  ⟨signedCells5R5Value.val, signedCells5R5Value.property.trans (afterNegative_eq 4 5 signedCells5R5Neg.val signedWide4.val signedWide1.val
    signedCells5R5Neg.property)⟩

private noncomputable def signedCells5 : {v : List ℕ // v = (List.range (nC (4+1))).map (fun m => signedCheckedBucket 4 18 m signedWide4.val signedWide1.val)} :=
  ⟨[signedCells5R0.val, signedCells5R1.val, signedCells5R2.val, signedCells5R3.val, signedCells5R4.val, signedCells5R5.val], (congrArg₂ List.cons signedCells5R0.property (congrArg₂ List.cons signedCells5R1.property (congrArg₂ List.cons signedCells5R2.property (congrArg₂ List.cons signedCells5R3.property (congrArg₂ List.cons signedCells5R4.property (congrArg₂ List.cons signedCells5R5.property ((rfl : ([] : List ℕ) = []))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedJoin5 : {v : ℕ // v = collectChunksM M21 18 (fun m => signedCells5.val.getD m 0) (nC (4+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b5_res : {v : ℕ // v = stepSignedExpr 4 18 b4.packed18} :=
  ⟨signedJoin5.val, signedJoin5.property.trans
    (stepSignedCached 4 18 b4.packed18 signedWide4.val signedWide1.val signedCells5.val signedWide4.property (signedWide1.property.trans (if_neg (by decide : ¬ (18:ℕ) = 10)).symm) signedCells5.property)⟩

noncomputable def b5 : SignedLayer 5 :=
  stepSigned 4 18 131072 (by decide) (by decide) (by decide) (by decide) (fun j => b4.fp j + 131072 - b4.fn j) (fun j hj => by change b4.fp j + 131072 - b4.fn j < 2^18; have := b4.hp j hj; omega) (fun j hj => by change b4.fp j + 131072 - b4.fn j < 2^18; have := b4.hp j hj; omega) rfl (fun h => by cases h) (fun j hj => by have hn := b4.hn j hj; have hd := b4.diff j hj; omega) b4.packed18 b4.eq (Or.inl (by decide)) b5_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide5R0 : {v : ℕ // v = wideChunk 18 b5.packed18 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide5R1 : {v : ℕ // v = wideChunk 18 b5.packed18 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide5R2 : {v : ℕ // v = wideChunk 18 b5.packed18 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide5R3 : {v : ℕ // v = wideChunk 18 b5.packed18 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide5R4 : {v : ℕ // v = wideChunk 18 b5.packed18 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide5R5 : {v : ℕ // v = wideChunk 18 b5.packed18 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedWide5 : {v : List ℕ // v = spreadChunks 18 5 b5.packed18} :=
  ⟨[signedWide5R0.val, signedWide5R1.val, signedWide5R2.val, signedWide5R3.val, signedWide5R4.val, signedWide5R5.val], (congrArg₂ List.cons signedWide5R0.property (congrArg₂ List.cons signedWide5R1.property (congrArg₂ List.cons signedWide5R2.property (congrArg₂ List.cons signedWide5R3.property (congrArg₂ List.cons signedWide5R4.property (congrArg₂ List.cons signedWide5R5.property ((rfl : ([] : List ℕ) = []))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells6R0 : {v : ℕ // v = signedCheckedBucket 5 18 0 signedWide5.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells6R1 : {v : ℕ // v = signedCheckedBucket 5 18 1 signedWide5.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells6R2 : {v : ℕ // v = signedCheckedBucket 5 18 2 signedWide5.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells6R3Neg : {v : ℕ // v = originalNegative 5 3 signedWide5.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells6R3Value : {v : ℕ // v = afterNegative 5 3 signedCells6R3Neg.val signedWide5.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells6R3 : {v : ℕ // v = signedCheckedBucket 5 18 3 signedWide5.val signedWide1.val} :=
  ⟨signedCells6R3Value.val, signedCells6R3Value.property.trans (afterNegative_eq 5 3 signedCells6R3Neg.val signedWide5.val signedWide1.val
    signedCells6R3Neg.property)⟩

private noncomputable def signedCells6 : {v : List ℕ // v = (List.range (nC (5+1))).map (fun m => signedCheckedBucket 5 18 m signedWide5.val signedWide1.val)} :=
  ⟨[signedCells6R0.val, signedCells6R1.val, signedCells6R2.val, signedCells6R3.val], (congrArg₂ List.cons signedCells6R0.property (congrArg₂ List.cons signedCells6R1.property (congrArg₂ List.cons signedCells6R2.property (congrArg₂ List.cons signedCells6R3.property ((rfl : ([] : List ℕ) = []))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedJoin6 : {v : ℕ // v = collectChunksM M21 18 (fun m => signedCells6.val.getD m 0) (nC (5+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b6_res : {v : ℕ // v = stepSignedExpr 5 18 b5.packed18} :=
  ⟨signedJoin6.val, signedJoin6.property.trans
    (stepSignedCached 5 18 b5.packed18 signedWide5.val signedWide1.val signedCells6.val signedWide5.property (signedWide1.property.trans (if_neg (by decide : ¬ (18:ℕ) = 10)).symm) signedCells6.property)⟩

noncomputable def b6 : SignedLayer 6 :=
  stepSigned 5 18 131072 (by decide) (by decide) (by decide) (by decide) (fun j => b5.fp j + 131072 - b5.fn j) (fun j hj => by change b5.fp j + 131072 - b5.fn j < 2^18; have := b5.hp j hj; omega) (fun j hj => by change b5.fp j + 131072 - b5.fn j < 2^18; have := b5.hp j hj; omega) rfl (fun h => by cases h) (fun j hj => by have hn := b5.hn j hj; have hd := b5.diff j hj; omega) b5.packed18 b5.eq (Or.inl (by decide)) b6_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide6R0 : {v : ℕ // v = wideChunk 18 b6.packed18 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide6R1 : {v : ℕ // v = wideChunk 18 b6.packed18 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide6R2 : {v : ℕ // v = wideChunk 18 b6.packed18 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide6R3 : {v : ℕ // v = wideChunk 18 b6.packed18 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedWide6 : {v : List ℕ // v = spreadChunks 18 6 b6.packed18} :=
  ⟨[signedWide6R0.val, signedWide6R1.val, signedWide6R2.val, signedWide6R3.val], (congrArg₂ List.cons signedWide6R0.property (congrArg₂ List.cons signedWide6R1.property (congrArg₂ List.cons signedWide6R2.property (congrArg₂ List.cons signedWide6R3.property ((rfl : ([] : List ℕ) = []))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells7R0 : {v : ℕ // v = signedCheckedBucket 6 18 0 signedWide6.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells7R1 : {v : ℕ // v = signedCheckedBucket 6 18 1 signedWide6.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells7 : {v : List ℕ // v = (List.range (nC (6+1))).map (fun m => signedCheckedBucket 6 18 m signedWide6.val signedWide1.val)} :=
  ⟨[signedCells7R0.val, signedCells7R1.val], (congrArg₂ List.cons signedCells7R0.property (congrArg₂ List.cons signedCells7R1.property ((rfl : ([] : List ℕ) = []))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedJoin7 : {v : ℕ // v = collectChunksM M21 18 (fun m => signedCells7.val.getD m 0) (nC (6+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b7_res : {v : ℕ // v = stepSignedExpr 6 18 b6.packed18} :=
  ⟨signedJoin7.val, signedJoin7.property.trans
    (stepSignedCached 6 18 b6.packed18 signedWide6.val signedWide1.val signedCells7.val signedWide6.property (signedWide1.property.trans (if_neg (by decide : ¬ (18:ℕ) = 10)).symm) signedCells7.property)⟩

noncomputable def b7 : SignedLayer 7 :=
  stepSigned 6 18 131072 (by decide) (by decide) (by decide) (by decide) (fun j => b6.fp j + 131072 - b6.fn j) (fun j hj => by change b6.fp j + 131072 - b6.fn j < 2^18; have := b6.hp j hj; omega) (fun j hj => by change b6.fp j + 131072 - b6.fn j < 2^18; have := b6.hp j hj; omega) rfl (fun h => by cases h) (fun j hj => by have hn := b6.hn j hj; have hd := b6.diff j hj; omega) b6.packed18 b6.eq (Or.inl (by decide)) b7_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_4_lo : {v : ℕ // v = momentFromChunks 18 4 6 (cut0_12 4 false - 6 * M21) (offset12 4 false) b4.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_4_lo_eq :
    m1_4_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 4 false) (fun j => b4.fp j + 131072 - b4.fn j) (cut0_12 4 false + 4 * i)) := by
  rw [m1_4_lo.property]
  have hm := momentFromChunks_eq 18 4 6 (cut0_12 4 false - 6 * M21) (offset12 4 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b4.fp j + 131072 - b4.fn j) (fun j hj => by change b4.fp j + 131072 - b4.fn j < 2^18; have := b4.hp j hj; omega) b4.packed18 b4.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 6 * M21 + (cut0_12 4 false - 6 * M21 + 4 * i) = cut0_12 4 false + 4 * i := by
    have h0 : 6 * M21 ≤ cut0_12 4 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_4_hi : {v : ℕ // v = momentFromChunks 18 4 6 (cut0_12 4 true - 6 * M21) (offset12 4 true) b4.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_4_hi_eq :
    m1_4_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 4 true) (fun j => b4.fp j + 131072 - b4.fn j) (cut0_12 4 true + 4 * i)) := by
  rw [m1_4_hi.property]
  have hm := momentFromChunks_eq 18 4 6 (cut0_12 4 true - 6 * M21) (offset12 4 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b4.fp j + 131072 - b4.fn j) (fun j hj => by change b4.fp j + 131072 - b4.fn j < 2^18; have := b4.hp j hj; omega) b4.packed18 b4.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 6 * M21 + (cut0_12 4 true - 6 * M21 + 4 * i) = cut0_12 4 true + 4 * i := by
    have h0 : 6 * M21 ≤ cut0_12 4 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_5_lo : {v : ℕ // v = momentFromChunks 18 5 4 (cut0_12 5 false - 4 * M21) (offset12 5 false) b5.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_5_lo_eq :
    m1_5_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 5 false) (fun j => b5.fp j + 131072 - b5.fn j) (cut0_12 5 false + 4 * i)) := by
  rw [m1_5_lo.property]
  have hm := momentFromChunks_eq 18 5 4 (cut0_12 5 false - 4 * M21) (offset12 5 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b5.fp j + 131072 - b5.fn j) (fun j hj => by change b5.fp j + 131072 - b5.fn j < 2^18; have := b5.hp j hj; omega) b5.packed18 b5.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 4 * M21 + (cut0_12 5 false - 4 * M21 + 4 * i) = cut0_12 5 false + 4 * i := by
    have h0 : 4 * M21 ≤ cut0_12 5 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_5_hi : {v : ℕ // v = momentFromChunks 18 5 4 (cut0_12 5 true - 4 * M21) (offset12 5 true) b5.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_5_hi_eq :
    m1_5_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 5 true) (fun j => b5.fp j + 131072 - b5.fn j) (cut0_12 5 true + 4 * i)) := by
  rw [m1_5_hi.property]
  have hm := momentFromChunks_eq 18 5 4 (cut0_12 5 true - 4 * M21) (offset12 5 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b5.fp j + 131072 - b5.fn j) (fun j hj => by change b5.fp j + 131072 - b5.fn j < 2^18; have := b5.hp j hj; omega) b5.packed18 b5.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 4 * M21 + (cut0_12 5 true - 4 * M21 + 4 * i) = cut0_12 5 true + 4 * i := by
    have h0 : 4 * M21 ≤ cut0_12 5 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_6_lo : {v : ℕ // v = momentFromChunks 18 6 2 (cut0_12 6 false - 2 * M21) (offset12 6 false) b6.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_6_lo_eq :
    m1_6_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 6 false) (fun j => b6.fp j + 131072 - b6.fn j) (cut0_12 6 false + 4 * i)) := by
  rw [m1_6_lo.property]
  have hm := momentFromChunks_eq 18 6 2 (cut0_12 6 false - 2 * M21) (offset12 6 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b6.fp j + 131072 - b6.fn j) (fun j hj => by change b6.fp j + 131072 - b6.fn j < 2^18; have := b6.hp j hj; omega) b6.packed18 b6.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 2 * M21 + (cut0_12 6 false - 2 * M21 + 4 * i) = cut0_12 6 false + 4 * i := by
    have h0 : 2 * M21 ≤ cut0_12 6 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_6_hi : {v : ℕ // v = momentFromChunks 18 6 2 (cut0_12 6 true - 2 * M21) (offset12 6 true) b6.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_6_hi_eq :
    m1_6_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 6 true) (fun j => b6.fp j + 131072 - b6.fn j) (cut0_12 6 true + 4 * i)) := by
  rw [m1_6_hi.property]
  have hm := momentFromChunks_eq 18 6 2 (cut0_12 6 true - 2 * M21) (offset12 6 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b6.fp j + 131072 - b6.fn j) (fun j hj => by change b6.fp j + 131072 - b6.fn j < 2^18; have := b6.hp j hj; omega) b6.packed18 b6.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 2 * M21 + (cut0_12 6 true - 2 * M21 + 4 * i) = cut0_12 6 true + 4 * i := by
    have h0 : 2 * M21 ≤ cut0_12 6 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_7_lo : {v : ℕ // v = momentFromChunks 18 7 0 (cut0_12 7 false - 0 * M21) (offset12 7 false) b7.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_7_lo_eq :
    m1_7_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 7 false) (fun j => b7.fp j + 131072 - b7.fn j) (cut0_12 7 false + 4 * i)) := by
  rw [m1_7_lo.property]
  have hm := momentFromChunks_eq 18 7 0 (cut0_12 7 false - 0 * M21) (offset12 7 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b7.fp j + 131072 - b7.fn j) (fun j hj => by change b7.fp j + 131072 - b7.fn j < 2^18; have := b7.hp j hj; omega) b7.packed18 b7.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 0 * M21 + (cut0_12 7 false - 0 * M21 + 4 * i) = cut0_12 7 false + 4 * i := by
    have h0 : 0 * M21 ≤ cut0_12 7 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m1_7_hi : {v : ℕ // v = momentFromChunks 18 7 0 (cut0_12 7 true - 0 * M21) (offset12 7 true) b7.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m1_7_hi_eq :
    m1_7_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 7 true) (fun j => b7.fp j + 131072 - b7.fn j) (cut0_12 7 true + 4 * i)) := by
  rw [m1_7_hi.property]
  have hm := momentFromChunks_eq 18 7 0 (cut0_12 7 true - 0 * M21) (offset12 7 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b7.fp j + 131072 - b7.fn j) (fun j hj => by change b7.fp j + 131072 - b7.fn j < 2^18; have := b7.hp j hj; omega) b7.packed18 b7.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 0 * M21 + (cut0_12 7 true - 0 * M21 + 4 * i) = cut0_12 7 true + 4 * i := by
    have h0 : 0 * M21 ≤ cut0_12 7 true := by decide
    omega
  rw [hadd]

end Even4AP.Q12Fac1B
