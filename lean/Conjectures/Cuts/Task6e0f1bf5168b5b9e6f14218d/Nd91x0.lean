import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd91
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd91x0 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 91 (xT, xU3, xU6, xU10, xU14, xU18, xU24, xU28).
-- agent L8 (UNMERGE, U box module 0 of 4): predicted compile 5.42 / replay 3.09 G (pair model,
-- leanL/NOTES.txt L8).

namespace Pilot.Nd91
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xT
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xT : {v : Nat // v = chainT 81 29 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 0).P0 (Pilot.Q91.wr 0).W (Pilot.Q91.wr 0).R1 (Pilot.Q91.wr 0).A (Pilot.Q91.wr 0).Am fun Ts D =>
    withChk 24456570 ((D.set 6 0).all (fun d => d == 0) && Pilot.NodesU.lanesBelow 81 407506 29 (Ts.getD 1 0)) (extT 81 50319 [439369, 357187, 275005, 192824, 110641, 28460] Ts)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kT : ckTop 24456570 xT.val = true := by
  decide +kernel

-- xU3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU3 : {v : Nat // v = chainZ 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 71).P0 (Pilot.Q91.wr 71).W (Pilot.Q91.wr 71).R1 (Pilot.Q91.wr 71).A (Pilot.Q91.wr 71).Am fun F =>
    withChk 9062028 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 357187, 275005, 192824, 110641, 28460] [489688, 407506, 325324, 243143, 160960, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU3 : ckTop 9062028 xU3.val = true := by
  decide +kernel

-- xU6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU6 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 11).P0 (Pilot.Q91.wr 12).P0 (Pilot.Q91.wr 11).W (Pilot.Q91.wr 12).W (Pilot.Q91.wr 11).R1 (Pilot.Q91.wr 12).R1 (Pilot.Q91.wr 11).A (Pilot.Q91.wr 12).A (Pilot.Q91.wr 11).Am (Pilot.Q91.wr 12).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU6 : ckTop 18124056 xU6.val = true := by
  decide +kernel

-- xU10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU10 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 25).P0 (Pilot.Q91.wr 26).P0 (Pilot.Q91.wr 25).W (Pilot.Q91.wr 26).W (Pilot.Q91.wr 25).R1 (Pilot.Q91.wr 26).R1 (Pilot.Q91.wr 25).A (Pilot.Q91.wr 26).A (Pilot.Q91.wr 25).Am (Pilot.Q91.wr 26).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU10 : ckTop 18124056 xU10.val = true := by
  decide +kernel

-- xU14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU14 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 21).P0 (Pilot.Q91.wr 22).P0 (Pilot.Q91.wr 21).W (Pilot.Q91.wr 22).W (Pilot.Q91.wr 21).R1 (Pilot.Q91.wr 22).R1 (Pilot.Q91.wr 21).A (Pilot.Q91.wr 22).A (Pilot.Q91.wr 21).Am (Pilot.Q91.wr 22).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU14 : ckTop 18124056 xU14.val = true := by
  decide +kernel

-- xU18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU18 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 19).P0 (Pilot.Q91.wr 20).P0 (Pilot.Q91.wr 19).W (Pilot.Q91.wr 20).W (Pilot.Q91.wr 19).R1 (Pilot.Q91.wr 20).R1 (Pilot.Q91.wr 19).A (Pilot.Q91.wr 20).A (Pilot.Q91.wr 19).Am (Pilot.Q91.wr 20).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU18 : ckTop 18124056 xU18.val = true := by
  decide +kernel

-- xU24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU24 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 59).P0, (Pilot.Q91.wr 60).P0, (Pilot.Q91.wr 61).P0, (Pilot.Q91.wr 62).P0] [(Pilot.Q91.wr 59).W, (Pilot.Q91.wr 60).W, (Pilot.Q91.wr 61).W, (Pilot.Q91.wr 62).W] [(Pilot.Q91.wr 59).R1, (Pilot.Q91.wr 60).R1, (Pilot.Q91.wr 61).R1, (Pilot.Q91.wr 62).R1] [(Pilot.Q91.wr 59).A, (Pilot.Q91.wr 60).A, (Pilot.Q91.wr 61).A, (Pilot.Q91.wr 62).A] [(Pilot.Q91.wr 59).Am, (Pilot.Q91.wr 60).Am, (Pilot.Q91.wr 61).Am, (Pilot.Q91.wr 62).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU24 : ckTop 36248112 xU24.val = true := by
  decide +kernel

-- xU28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU28 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 1).P0, (Pilot.Q91.wr 2).P0, (Pilot.Q91.wr 3).P0, (Pilot.Q91.wr 4).P0] [(Pilot.Q91.wr 1).W, (Pilot.Q91.wr 2).W, (Pilot.Q91.wr 3).W, (Pilot.Q91.wr 4).W] [(Pilot.Q91.wr 1).R1, (Pilot.Q91.wr 2).R1, (Pilot.Q91.wr 3).R1, (Pilot.Q91.wr 4).R1] [(Pilot.Q91.wr 1).A, (Pilot.Q91.wr 2).A, (Pilot.Q91.wr 3).A, (Pilot.Q91.wr 4).A] [(Pilot.Q91.wr 1).Am, (Pilot.Q91.wr 2).Am, (Pilot.Q91.wr 3).Am, (Pilot.Q91.wr 4).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU28 : ckTop 36248112 xU28.val = true := by
  decide +kernel

end Pilot.Nd91
