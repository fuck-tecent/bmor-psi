import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0Inputs

namespace Even4AP.Q12Fac0A
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.PackedPower PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.NodeMoments PrimePowerAP.AtomTuples PrimePowerAP.MomentWords PrimePowerAP.FastConvolution
open Even4AP.Q12Mesh Even4AP.Q12BlocksB

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R0 : {v : ℕ // v = checkedBucket 1 10 0 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R1 : {v : ℕ // v = checkedBucket 1 10 1 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R2 : {v : ℕ // v = checkedBucket 1 10 2 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R3 : {v : ℕ // v = checkedBucket 1 10 3 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R4 : {v : ℕ // v = checkedBucket 1 10 4 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R5 : {v : ℕ // v = checkedBucket 1 10 5 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R6 : {v : ℕ // v = checkedBucket 1 10 6 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R7 : {v : ℕ // v = checkedBucket 1 10 7 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R8 : {v : ℕ // v = checkedBucket 1 10 8 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R9 : {v : ℕ // v = checkedBucket 1 10 9 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R10 : {v : ℕ // v = checkedBucket 1 10 10 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank2R11 : {v : ℕ // v = checkedBucket 1 10 11 wideBank1.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def outputBank2 : {v : List ℕ // v = (List.range (nC (1+1))).map (fun m => checkedBucket 1 10 m wideBank1.val wideBank1.val)} :=
  ⟨[outputBank2R0.val, outputBank2R1.val, outputBank2R2.val, outputBank2R3.val, outputBank2R4.val, outputBank2R5.val, outputBank2R6.val, outputBank2R7.val, outputBank2R8.val, outputBank2R9.val, outputBank2R10.val, outputBank2R11.val], congrArg₂ List.cons outputBank2R0.property (congrArg₂ List.cons outputBank2R1.property (congrArg₂ List.cons outputBank2R2.property (congrArg₂ List.cons outputBank2R3.property (congrArg₂ List.cons outputBank2R4.property (congrArg₂ List.cons outputBank2R5.property (congrArg₂ List.cons outputBank2R6.property (congrArg₂ List.cons outputBank2R7.property (congrArg₂ List.cons outputBank2R8.property (congrArg₂ List.cons outputBank2R9.property (congrArg₂ List.cons outputBank2R10.property (congrArg₂ List.cons outputBank2R11.property ((rfl : ([] : List ℕ) = [])))))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBank2 : {v : ℕ // v = collectChunksM M21 24 (fun m => outputBank2.val.getD m 0) (nC (1+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def s2_res : {v : ℕ // v = step0Expr 1 10 s1.val} :=
  ⟨joinedBank2.val, joinedBank2.property.trans
    (step0_cached_eq 1 10 s1.val wideBank1.val wideBank1.val outputBank2.val
      wideBank1.property (if_pos rfl).symm outputBank2.property)⟩

noncomputable def s2 : Layer0 2 :=
  step0 1 10 (by decide) (by decide) (by decide) (by decide) s1.val s1_fits10 s1_eq (Or.inr rfl) (fun _ => rfl) s2_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R0 : {v : ℕ // v = wideChunk 24 s2.packed24 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R1 : {v : ℕ // v = wideChunk 24 s2.packed24 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R2 : {v : ℕ // v = wideChunk 24 s2.packed24 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R3 : {v : ℕ // v = wideChunk 24 s2.packed24 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R4 : {v : ℕ // v = wideChunk 24 s2.packed24 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R5 : {v : ℕ // v = wideChunk 24 s2.packed24 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R6 : {v : ℕ // v = wideChunk 24 s2.packed24 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R7 : {v : ℕ // v = wideChunk 24 s2.packed24 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R8 : {v : ℕ // v = wideChunk 24 s2.packed24 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R9 : {v : ℕ // v = wideChunk 24 s2.packed24 9} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R10 : {v : ℕ // v = wideChunk 24 s2.packed24 10} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def wideBank2R11 : {v : ℕ // v = wideChunk 24 s2.packed24 11} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def wideBank2 : {v : List ℕ // v = spreadChunks 24 2 s2.packed24} :=
  ⟨[wideBank2R0.val, wideBank2R1.val, wideBank2R2.val, wideBank2R3.val, wideBank2R4.val, wideBank2R5.val, wideBank2R6.val, wideBank2R7.val, wideBank2R8.val, wideBank2R9.val, wideBank2R10.val, wideBank2R11.val], congrArg₂ List.cons wideBank2R0.property (congrArg₂ List.cons wideBank2R1.property (congrArg₂ List.cons wideBank2R2.property (congrArg₂ List.cons wideBank2R3.property (congrArg₂ List.cons wideBank2R4.property (congrArg₂ List.cons wideBank2R5.property (congrArg₂ List.cons wideBank2R6.property (congrArg₂ List.cons wideBank2R7.property (congrArg₂ List.cons wideBank2R8.property (congrArg₂ List.cons wideBank2R9.property (congrArg₂ List.cons wideBank2R10.property (congrArg₂ List.cons wideBank2R11.property ((rfl : ([] : List ℕ) = [])))))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R0 : {v : ℕ // v = checkedBucket 2 24 0 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R1 : {v : ℕ // v = checkedBucket 2 24 1 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R2 : {v : ℕ // v = checkedBucket 2 24 2 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R3 : {v : ℕ // v = checkedBucket 2 24 3 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R4 : {v : ℕ // v = checkedBucket 2 24 4 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R5 : {v : ℕ // v = checkedBucket 2 24 5 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R6 : {v : ℕ // v = checkedBucket 2 24 6 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R7 : {v : ℕ // v = checkedBucket 2 24 7 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R8 : {v : ℕ // v = checkedBucket 2 24 8 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def outputBank3R9 : {v : ℕ // v = checkedBucket 2 24 9 wideBank2.val wideBank1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def outputBank3 : {v : List ℕ // v = (List.range (nC (2+1))).map (fun m => checkedBucket 2 24 m wideBank2.val wideBank1.val)} :=
  ⟨[outputBank3R0.val, outputBank3R1.val, outputBank3R2.val, outputBank3R3.val, outputBank3R4.val, outputBank3R5.val, outputBank3R6.val, outputBank3R7.val, outputBank3R8.val, outputBank3R9.val], congrArg₂ List.cons outputBank3R0.property (congrArg₂ List.cons outputBank3R1.property (congrArg₂ List.cons outputBank3R2.property (congrArg₂ List.cons outputBank3R3.property (congrArg₂ List.cons outputBank3R4.property (congrArg₂ List.cons outputBank3R5.property (congrArg₂ List.cons outputBank3R6.property (congrArg₂ List.cons outputBank3R7.property (congrArg₂ List.cons outputBank3R8.property (congrArg₂ List.cons outputBank3R9.property ((rfl : ([] : List ℕ) = [])))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def joinedBank3 : {v : ℕ // v = collectChunksM M21 24 (fun m => outputBank3.val.getD m 0) (nC (2+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def s3_res : {v : ℕ // v = step0Expr 2 24 s2.packed24} :=
  ⟨joinedBank3.val, joinedBank3.property.trans
    (step0_cached_eq 2 24 s2.packed24 wideBank2.val wideBank1.val outputBank3.val
      wideBank2.property (wideBank1.property.trans (if_neg (by decide)).symm) outputBank3.property)⟩

noncomputable def s3 : Layer0 3 :=
  step0 2 24 (by decide) (by decide) (by decide) (by decide) s2.packed24 s2.fits24 s2.eq (Or.inl (by decide)) (fun h => by cases h) s3_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_1_lo : {v : ℕ // v = moment1FromChunks 10 (offset12 1 false) s1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private theorem moment_extend (o N n : ℕ) (f : ℕ → ℕ) (hn : N ≤ n) (hf : ∀ j, N ≤ j → f j = 0) :
    moment o f N = moment o f n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [moment_add o f N d]
  have hz : moment (o+N) (fun j => f (N+j)) d = 0 := by
    unfold moment
    apply sum_eq_zero
    intro j _
    change (o + N + j) * f (N+j) = 0
    rw [hf (N+j) (by omega), Nat.mul_zero]
  rw [hz, Nat.add_zero]

theorem m0_1_lo_eq (i : ℕ) :
    m0_1_lo.val = moment (offset12 1 false) (F0Poly 1).coeff (cut0_12 1 false + 4 * i) := by
  have h0 : N12 ≤ cut0_12 1 false := by decide
  refine m0_1_lo.property.trans ((moment1FromChunks_eq 10 (offset12 1 false) (by decide) (by decide)
    (F0Poly 1).coeff s1_fits10 s1.val s1_eq).trans ?_)
  exact moment_extend _ _ _ _ (by omega) F0Poly1_deg

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_1_hi : {v : ℕ // v = moment1FromChunks 10 (offset12 1 true) s1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_1_hi_eq (i : ℕ) :
    m0_1_hi.val = moment (offset12 1 true) (F0Poly 1).coeff (cut0_12 1 true + 4 * i) := by
  have h0 : N12 ≤ cut0_12 1 true := by decide
  refine m0_1_hi.property.trans ((moment1FromChunks_eq 10 (offset12 1 true) (by decide) (by decide)
    (F0Poly 1).coeff s1_fits10 s1.val s1_eq).trans ?_)
  exact moment_extend _ _ _ _ (by omega) F0Poly1_deg

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_2_lo : {v : ℕ // v = momentFromChunks 24 2 10 (cut0_12 2 false - 10 * M21) (offset12 2 false) s2.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_2_lo_eq :
    m0_2_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 2 false) (F0Poly 2).coeff (cut0_12 2 false + 4 * i)) := by
  rw [m0_2_lo.property]
  have hm := momentFromChunks_eq 24 2 10 (cut0_12 2 false - 10 * M21) (offset12 2 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 2).coeff s2.fits24 s2.packed24 s2.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 10 * M21 + (cut0_12 2 false - 10 * M21 + 4 * i) = cut0_12 2 false + 4 * i := by
    have h0 : 10 * M21 ≤ cut0_12 2 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_2_hi : {v : ℕ // v = momentFromChunks 24 2 10 (cut0_12 2 true - 10 * M21) (offset12 2 true) s2.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_2_hi_eq :
    m0_2_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 2 true) (F0Poly 2).coeff (cut0_12 2 true + 4 * i)) := by
  rw [m0_2_hi.property]
  have hm := momentFromChunks_eq 24 2 10 (cut0_12 2 true - 10 * M21) (offset12 2 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 2).coeff s2.fits24 s2.packed24 s2.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 10 * M21 + (cut0_12 2 true - 10 * M21 + 4 * i) = cut0_12 2 true + 4 * i := by
    have h0 : 10 * M21 ≤ cut0_12 2 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_3_lo : {v : ℕ // v = momentFromChunks 24 3 8 (cut0_12 3 false - 8 * M21) (offset12 3 false) s3.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_3_lo_eq :
    m0_3_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 3 false) (F0Poly 3).coeff (cut0_12 3 false + 4 * i)) := by
  rw [m0_3_lo.property]
  have hm := momentFromChunks_eq 24 3 8 (cut0_12 3 false - 8 * M21) (offset12 3 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 3).coeff s3.fits24 s3.packed24 s3.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 8 * M21 + (cut0_12 3 false - 8 * M21 + 4 * i) = cut0_12 3 false + 4 * i := by
    have h0 : 8 * M21 ≤ cut0_12 3 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m0_3_hi : {v : ℕ // v = momentFromChunks 24 3 8 (cut0_12 3 true - 8 * M21) (offset12 3 true) s3.packed24} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m0_3_hi_eq :
    m0_3_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 3 true) (F0Poly 3).coeff (cut0_12 3 true + 4 * i)) := by
  rw [m0_3_hi.property]
  have hm := momentFromChunks_eq 24 3 8 (cut0_12 3 true - 8 * M21) (offset12 3 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (F0Poly 3).coeff s3.fits24 s3.packed24 s3.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 8 * M21 + (cut0_12 3 true - 8 * M21 + 4 * i) = cut0_12 3 true + 4 * i := by
    have h0 : 8 * M21 ≤ cut0_12 3 true := by decide
    omega
  rw [hadd]

end Even4AP.Q12Fac0A
