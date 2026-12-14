import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd91x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
-- Nd91x2 (agent L5/L6, split mode of emit_nd.py; staging): split extract / store boxes of q = 91 (xU4, xU8, xU12, xU16, xU20, xU22, xU26).
-- agent L8 (UNMERGE, U box module 2 of 4): predicted compile 5.42 / replay 3.09 G (pair model,
-- leanL/NOTES.txt L8).

namespace Pilot.Nd91
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS

-- xU4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU4 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 9).P0 (Pilot.Q91.wr 10).P0 (Pilot.Q91.wr 9).W (Pilot.Q91.wr 10).W (Pilot.Q91.wr 9).R1 (Pilot.Q91.wr 10).R1 (Pilot.Q91.wr 9).A (Pilot.Q91.wr 10).A (Pilot.Q91.wr 9).Am (Pilot.Q91.wr 10).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU4 : ckTop 18124056 xU4.val = true := by
  decide +kernel

-- xU8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU8 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sGauss [(Pilot.Q91.wr 37).P0, (Pilot.Q91.wr 38).P0] [(Pilot.Q91.wr 37).W, (Pilot.Q91.wr 38).W] [(Pilot.Q91.wr 37).R1, (Pilot.Q91.wr 38).R1] [(Pilot.Q91.wr 37).A, (Pilot.Q91.wr 38).A] [(Pilot.Q91.wr 37).Am, (Pilot.Q91.wr 38).Am] fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU8 : ckTop 18124056 xU8.val = true := by
  decide +kernel

-- xU12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU12 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 27).P0 (Pilot.Q91.wr 28).P0 (Pilot.Q91.wr 27).W (Pilot.Q91.wr 28).W (Pilot.Q91.wr 27).R1 (Pilot.Q91.wr 28).R1 (Pilot.Q91.wr 27).A (Pilot.Q91.wr 28).A (Pilot.Q91.wr 27).Am (Pilot.Q91.wr 28).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU12 : ckTop 18124056 xU12.val = true := by
  decide +kernel

-- xU16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU16 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 15).P0 (Pilot.Q91.wr 16).P0 (Pilot.Q91.wr 15).W (Pilot.Q91.wr 16).W (Pilot.Q91.wr 15).R1 (Pilot.Q91.wr 16).R1 (Pilot.Q91.wr 15).A (Pilot.Q91.wr 16).A (Pilot.Q91.wr 15).Am (Pilot.Q91.wr 16).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU16 : ckTop 18124056 xU16.val = true := by
  decide +kernel

-- xU20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU20 : {v : Nat // v = chainE 30 489688 407506 325324 243143 160960 78779 (Pilot.Q91.wr 33).P0 (Pilot.Q91.wr 34).P0 (Pilot.Q91.wr 33).W (Pilot.Q91.wr 34).W (Pilot.Q91.wr 33).R1 (Pilot.Q91.wr 34).R1 (Pilot.Q91.wr 33).A (Pilot.Q91.wr 34).A (Pilot.Q91.wr 33).Am (Pilot.Q91.wr 34).Am fun F =>
    withChk 18124056 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 357187, 357187, 275005, 275005, 192824, 192824, 110641, 110641, 28460, 28460] [489688, 489688, 407506, 407506, 325324, 325324, 243143, 243143, 160960, 160960, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU20 : ckTop 18124056 xU20.val = true := by
  decide +kernel

-- xU22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU22 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 39).P0, (Pilot.Q91.wr 40).P0, (Pilot.Q91.wr 41).P0, (Pilot.Q91.wr 42).P0] [(Pilot.Q91.wr 39).W, (Pilot.Q91.wr 40).W, (Pilot.Q91.wr 41).W, (Pilot.Q91.wr 42).W] [(Pilot.Q91.wr 39).R1, (Pilot.Q91.wr 40).R1, (Pilot.Q91.wr 41).R1, (Pilot.Q91.wr 42).R1] [(Pilot.Q91.wr 39).A, (Pilot.Q91.wr 40).A, (Pilot.Q91.wr 41).A, (Pilot.Q91.wr 42).A] [(Pilot.Q91.wr 39).Am, (Pilot.Q91.wr 40).Am, (Pilot.Q91.wr 41).Am, (Pilot.Q91.wr 42).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU22 : ckTop 36248112 xU22.val = true := by
  decide +kernel

-- xU26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xU26 : {v : Nat // v = chainB 30 489688 407506 325324 243143 160960 78779 sCyc12 [(Pilot.Q91.wr 55).P0, (Pilot.Q91.wr 56).P0, (Pilot.Q91.wr 57).P0, (Pilot.Q91.wr 58).P0] [(Pilot.Q91.wr 55).W, (Pilot.Q91.wr 56).W, (Pilot.Q91.wr 57).W, (Pilot.Q91.wr 58).W] [(Pilot.Q91.wr 55).R1, (Pilot.Q91.wr 56).R1, (Pilot.Q91.wr 57).R1, (Pilot.Q91.wr 58).R1] [(Pilot.Q91.wr 55).A, (Pilot.Q91.wr 56).A, (Pilot.Q91.wr 57).A, (Pilot.Q91.wr 58).A] [(Pilot.Q91.wr 55).Am, (Pilot.Q91.wr 56).Am, (Pilot.Q91.wr 57).Am, (Pilot.Q91.wr 58).Am] fun F =>
    withChk 36248112 (F.all (fun x => Nat.ble 1 x)) (extC 30 50319 [439369, 439369, 439369, 439369, 357187, 357187, 357187, 357187, 275005, 275005, 275005, 275005, 192824, 192824, 192824, 192824, 110641, 110641, 110641, 110641, 28460, 28460, 28460, 28460] [489688, 489688, 489688, 489688, 407506, 407506, 407506, 407506, 325324, 325324, 325324, 325324, 243143, 243143, 243143, 243143, 160960, 160960, 160960, 160960, 78779, 78779, 78779, 78779] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 8192 in
def kU26 : ckTop 36248112 xU26.val = true := by
  decide +kernel

end Pilot.Nd91
