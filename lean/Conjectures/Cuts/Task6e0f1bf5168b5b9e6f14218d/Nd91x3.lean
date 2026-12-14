import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd91x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd91x3 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 91 (xU5, xU9, xU13, xU17, xU21, xU23, xU27).
-- agent L8 (UNMERGE, U box module 3 of 4): predicted compile 5.42 / replay 3.09 G (pair model,
-- leanL/NOTES.txt L8).

namespace Pilot.Nd91
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xU5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU5 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 13).P0 (Pilot.Q91.wr 14).P0 (Pilot.Q91.wr 13).W (Pilot.Q91.wr 14).W (Pilot.Q91.wr 13).R1 (Pilot.Q91.wr 14).R1 (Pilot.Q91.wr 13).A (Pilot.Q91.wr 14).A (Pilot.Q91.wr 13).Am (Pilot.Q91.wr 14).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU5 : ckTop 18124056 xU5.val = true := by
  decide +kernel

-- xU9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU9 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sGauss [(Pilot.Q91.wr 35).P0, (Pilot.Q91.wr 36).P0] [(Pilot.Q91.wr 35).W, (Pilot.Q91.wr 36).W] [(Pilot.Q91.wr 35).R1, (Pilot.Q91.wr 36).R1] [(Pilot.Q91.wr 35).A, (Pilot.Q91.wr 36).A] [(Pilot.Q91.wr 35).Am, (Pilot.Q91.wr 36).Am] fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU9 : ckTop 18124056 xU9.val = true := by
  decide +kernel

-- xU13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU13 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 65).P0 (Pilot.Q91.wr 66).P0 (Pilot.Q91.wr 65).W (Pilot.Q91.wr 66).W (Pilot.Q91.wr 65).R1 (Pilot.Q91.wr 66).R1 (Pilot.Q91.wr 65).A (Pilot.Q91.wr 66).A (Pilot.Q91.wr 65).Am (Pilot.Q91.wr 66).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU13 : ckTop 18124056 xU13.val = true := by
  decide +kernel

-- xU17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU17 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 29).P0 (Pilot.Q91.wr 30).P0 (Pilot.Q91.wr 29).W (Pilot.Q91.wr 30).W (Pilot.Q91.wr 29).R1 (Pilot.Q91.wr 30).R1 (Pilot.Q91.wr 29).A (Pilot.Q91.wr 30).A (Pilot.Q91.wr 29).Am (Pilot.Q91.wr 30).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU17 : ckTop 18124056 xU17.val = true := by
  decide +kernel

-- xU21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU21 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 17).P0 (Pilot.Q91.wr 18).P0 (Pilot.Q91.wr 17).W (Pilot.Q91.wr 18).W (Pilot.Q91.wr 17).R1 (Pilot.Q91.wr 18).R1 (Pilot.Q91.wr 17).A (Pilot.Q91.wr 18).A (Pilot.Q91.wr 17).Am (Pilot.Q91.wr 18).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU21 : ckTop 18124056 xU21.val = true := by
  decide +kernel

-- xU23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU23 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 5).P0, (Pilot.Q91.wr 6).P0, (Pilot.Q91.wr 7).P0, (Pilot.Q91.wr 8).P0] [(Pilot.Q91.wr 5).W, (Pilot.Q91.wr 6).W, (Pilot.Q91.wr 7).W, (Pilot.Q91.wr 8).W] [(Pilot.Q91.wr 5).R1, (Pilot.Q91.wr 6).R1, (Pilot.Q91.wr 7).R1, (Pilot.Q91.wr 8).R1] [(Pilot.Q91.wr 5).A, (Pilot.Q91.wr 6).A, (Pilot.Q91.wr 7).A, (Pilot.Q91.wr 8).A] [(Pilot.Q91.wr 5).Am, (Pilot.Q91.wr 6).Am, (Pilot.Q91.wr 7).Am, (Pilot.Q91.wr 8).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU23 : ckTop 36248112 xU23.val = true := by
  decide +kernel

-- xU27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU27 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 47).P0, (Pilot.Q91.wr 48).P0, (Pilot.Q91.wr 49).P0, (Pilot.Q91.wr 50).P0] [(Pilot.Q91.wr 47).W, (Pilot.Q91.wr 48).W, (Pilot.Q91.wr 49).W, (Pilot.Q91.wr 50).W] [(Pilot.Q91.wr 47).R1, (Pilot.Q91.wr 48).R1, (Pilot.Q91.wr 49).R1, (Pilot.Q91.wr 50).R1] [(Pilot.Q91.wr 47).A, (Pilot.Q91.wr 48).A, (Pilot.Q91.wr 49).A, (Pilot.Q91.wr 50).A] [(Pilot.Q91.wr 47).Am, (Pilot.Q91.wr 48).Am, (Pilot.Q91.wr 49).Am, (Pilot.Q91.wr 50).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU27 : ckTop 36248112 xU27.val = true := by
  decide +kernel

end Pilot.Nd91
