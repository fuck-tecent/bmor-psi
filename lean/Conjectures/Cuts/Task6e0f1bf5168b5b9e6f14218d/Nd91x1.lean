import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd91x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd91x1 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 91 (xU1, xU2, xU7, xU11, xU15, xU19, xU25, xU29).
-- agent L8 (UNMERGE, U box module 1 of 4): predicted compile 5.41 / replay 3.09 G (pair model,
-- leanL/NOTES.txt L8).

namespace Pilot.Nd91
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xU1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU1 : {v : Nat // v = chainZ 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 69).P0 (Pilot.Q91.wr 69).W (Pilot.Q91.wr 69).R1 (Pilot.Q91.wr 69).A (Pilot.Q91.wr 69).Am fun F =>
    withChk 9062028 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 357187, 275005, 192824, 110641, 28460] [489688, 407506, 325324, 243143, 160960, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU1 : ckTop 9062028 xU1.val = true := by
  decide +kernel

-- xU2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU2 : {v : Nat // v = chainZ 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 70).P0 (Pilot.Q91.wr 70).W (Pilot.Q91.wr 70).R1 (Pilot.Q91.wr 70).A (Pilot.Q91.wr 70).Am fun F =>
    withChk 9062028 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 357187, 275005, 192824, 110641, 28460] [489688, 407506, 325324, 243143, 160960, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU2 : ckTop 9062028 xU2.val = true := by
  decide +kernel

-- xU7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU7 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 63).P0 (Pilot.Q91.wr 64).P0 (Pilot.Q91.wr 63).W (Pilot.Q91.wr 64).W (Pilot.Q91.wr 63).R1 (Pilot.Q91.wr 64).R1 (Pilot.Q91.wr 63).A (Pilot.Q91.wr 64).A (Pilot.Q91.wr 63).Am (Pilot.Q91.wr 64).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU7 : ckTop 18124056 xU7.val = true := by
  decide +kernel

-- xU11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU11 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 23).P0 (Pilot.Q91.wr 24).P0 (Pilot.Q91.wr 23).W (Pilot.Q91.wr 24).W (Pilot.Q91.wr 23).R1 (Pilot.Q91.wr 24).R1 (Pilot.Q91.wr 23).A (Pilot.Q91.wr 24).A (Pilot.Q91.wr 23).Am (Pilot.Q91.wr 24).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU11 : ckTop 18124056 xU11.val = true := by
  decide +kernel

-- xU15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU15 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 67).P0 (Pilot.Q91.wr 68).P0 (Pilot.Q91.wr 67).W (Pilot.Q91.wr 68).W (Pilot.Q91.wr 67).R1 (Pilot.Q91.wr 68).R1 (Pilot.Q91.wr 67).A (Pilot.Q91.wr 68).A (Pilot.Q91.wr 67).Am (Pilot.Q91.wr 68).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU15 : ckTop 18124056 xU15.val = true := by
  decide +kernel

-- xU19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU19 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 31).P0 (Pilot.Q91.wr 32).P0 (Pilot.Q91.wr 31).W (Pilot.Q91.wr 32).W (Pilot.Q91.wr 31).R1 (Pilot.Q91.wr 32).R1 (Pilot.Q91.wr 31).A (Pilot.Q91.wr 32).A (Pilot.Q91.wr 31).Am (Pilot.Q91.wr 32).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU19 : ckTop 18124056 xU19.val = true := by
  decide +kernel

-- xU25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU25 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 51).P0, (Pilot.Q91.wr 52).P0, (Pilot.Q91.wr 53).P0, (Pilot.Q91.wr 54).P0] [(Pilot.Q91.wr 51).W, (Pilot.Q91.wr 52).W, (Pilot.Q91.wr 53).W, (Pilot.Q91.wr 54).W] [(Pilot.Q91.wr 51).R1, (Pilot.Q91.wr 52).R1, (Pilot.Q91.wr 53).R1, (Pilot.Q91.wr 54).R1] [(Pilot.Q91.wr 51).A, (Pilot.Q91.wr 52).A, (Pilot.Q91.wr 53).A, (Pilot.Q91.wr 54).A] [(Pilot.Q91.wr 51).Am, (Pilot.Q91.wr 52).Am, (Pilot.Q91.wr 53).Am, (Pilot.Q91.wr 54).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU25 : ckTop 36248112 xU25.val = true := by
  decide +kernel

-- xU29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU29 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 43).P0, (Pilot.Q91.wr 44).P0, (Pilot.Q91.wr 45).P0, (Pilot.Q91.wr 46).P0] [(Pilot.Q91.wr 43).W, (Pilot.Q91.wr 44).W, (Pilot.Q91.wr 45).W, (Pilot.Q91.wr 46).W] [(Pilot.Q91.wr 43).R1, (Pilot.Q91.wr 44).R1, (Pilot.Q91.wr 45).R1, (Pilot.Q91.wr 46).R1] [(Pilot.Q91.wr 43).A, (Pilot.Q91.wr 44).A, (Pilot.Q91.wr 45).A, (Pilot.Q91.wr 46).A] [(Pilot.Q91.wr 43).Am, (Pilot.Q91.wr 44).Am, (Pilot.Q91.wr 45).Am, (Pilot.Q91.wr 46).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU29 : ckTop 36248112 xU29.val = true := by
  decide +kernel

end Pilot.Nd91
