import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerBases

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, signed convolution certificates. -/

namespace QuadAP.Power
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes
open Ap2PowMomentEngine (BiasPack)

private def singleBias (b : Fin 2) (k p : ℕ) (hi : Bool) : ℕ :=
  let N := QuadAP.NGrid k b
  let o := onesFast 240 N
  let l := (prefixW 240 (N - 1) (onesFast 240 (N - 1))) <<< 240
  let t := (prefixW 240 (N - 2) (prefixW 240 (N - 2) (onesFast 240 (N - 2)))) <<< 480
  biasStageFast b k p hi o l t

private def fixedBias (b : Fin 2) (k l6 h6 l7 h7 : ℕ) : BiasPack :=
  let N := QuadAP.NGrid k b
  let g := singleBias b k
  ⟨840 * g 1 false + 280 * g 3 false + 168 * g 5 false + 120 * l7,
   420 * g 2 true  + 210 * g 4 true  + 140 * h6,
   840 * g 1 true  + 280 * g 3 true  + 168 * g 5 true  + 120 * h7,
   420 * g 2 false + 210 * g 4 false + 140 * l6,
   biasFast 240 N⟩

private theorem fixedBias_eq {b : Fin 2} {k l6 h6 l7 h7 : ℕ}
    (hl6 : l6 = singleBias b k 6 false) (hh6 : h6 = singleBias b k 6 true)
    (hl7 : l7 = singleBias b k 7 false) (hh7 : h7 = singleBias b k 7 true) :
    fixedBias b k l6 h6 l7 h7 = mkBiasPackFast b k := by
  rw [hl6, hh6, hl7, hh7]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias00l6 :
    {x : ℕ // x = singleBias 0 0 6 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias00h6 :
    {x : ℕ // x = singleBias 0 0 6 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias00l7 :
    {x : ℕ // x = singleBias 0 0 7 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias00h7 :
    {x : ℕ // x = singleBias 0 0 7 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias00raw :
    {x : BiasPack // x = fixedBias 0 0 bias00l6.1 bias00h6.1 bias00l7.1 bias00h7.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias00 : BiasPack := bias00raw.1

theorem bias00_eq : bias00 = mkBiasPack 0 0 :=
  bias00raw.2.trans ((fixedBias_eq bias00l6.2 bias00h6.2 bias00l7.2 bias00h7.2).trans
    (mkBiasPackFast_eq 0 (by decide)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias01l6 :
    {x : ℕ // x = singleBias 1 0 6 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias01h6 :
    {x : ℕ // x = singleBias 1 0 6 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias01l7 :
    {x : ℕ // x = singleBias 1 0 7 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias01h7 :
    {x : ℕ // x = singleBias 1 0 7 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias01raw :
    {x : BiasPack // x = fixedBias 1 0 bias01l6.1 bias01h6.1 bias01l7.1 bias01h7.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias01 : BiasPack := bias01raw.1

theorem bias01_eq : bias01 = mkBiasPack 1 0 :=
  bias01raw.2.trans ((fixedBias_eq bias01l6.2 bias01h6.2 bias01l7.2 bias01h7.2).trans
    (mkBiasPackFast_eq 1 (by decide)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias10l6 :
    {x : ℕ // x = singleBias 0 1 6 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias10h6 :
    {x : ℕ // x = singleBias 0 1 6 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias10l7 :
    {x : ℕ // x = singleBias 0 1 7 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias10h7 :
    {x : ℕ // x = singleBias 0 1 7 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias10raw :
    {x : BiasPack // x = fixedBias 0 1 bias10l6.1 bias10h6.1 bias10l7.1 bias10h7.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias10 : BiasPack := bias10raw.1

theorem bias10_eq : bias10 = mkBiasPack 0 1 :=
  bias10raw.2.trans ((fixedBias_eq bias10l6.2 bias10h6.2 bias10l7.2 bias10h7.2).trans
    (mkBiasPackFast_eq 0 (by decide)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias11l6 :
    {x : ℕ // x = singleBias 1 1 6 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias11h6 :
    {x : ℕ // x = singleBias 1 1 6 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias11l7 :
    {x : ℕ // x = singleBias 1 1 7 false} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias11h7 :
    {x : ℕ // x = singleBias 1 1 7 true} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias11raw :
    {x : BiasPack // x = fixedBias 1 1 bias11l6.1 bias11h6.1 bias11l7.1 bias11h7.1} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias11 : BiasPack := bias11raw.1

theorem bias11_eq : bias11 = mkBiasPack 1 1 :=
  bias11raw.2.trans ((fixedBias_eq bias11l6.2 bias11h6.2 bias11l7.2 bias11h7.2).trans
    (mkBiasPackFast_eq 1 (by decide)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias20raw :
    {x : BiasPack // x = mkBiasPackFast 0 2} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias20 : BiasPack := bias20raw.1

theorem bias20_eq : bias20 = mkBiasPack 0 2 :=
  bias20raw.2.trans (mkBiasPackFast_eq 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def bias21raw :
    {x : BiasPack // x = mkBiasPackFast 1 2} := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

noncomputable def bias21 : BiasPack := bias21raw.1

theorem bias21_eq : bias21 = mkBiasPack 1 2 :=
  bias21raw.2.trans (mkBiasPackFast_eq 1 (by decide))

end QuadAP.Power
