import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Mesh
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12BlocksA

namespace Even4AP.Q12BlocksB
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.SharedBand PrimePowerAP.CommonBands PrimePowerAP.TileEdges
open Even4AP.Q12Mesh Even4AP.Q12BlocksA

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb0 : (List.range 2048).all (fun i => midChecked12 (22144 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb1 : (List.range 2048).all (fun i => midChecked12 (24192 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb2 : (List.range 2048).all (fun i => midChecked12 (26240 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb3 : (List.range 2048).all (fun i => midChecked12 (28288 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb4 : (List.range 2048).all (fun i => midChecked12 (30336 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb5 : (List.range 2048).all (fun i => midChecked12 (32384 + i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mb6 : (List.range 2048).all (fun i => midChecked12 (34432 + i)) = true := by decide +kernel

private theorem halfB_mid (t i : ℕ) (hge : 22144 ≤ t) (hi : t + i < 34740) : midChecked12 (t + i) = true := by
  have hq : (t + i - 22144) / 2048 < 7 := by omega
  have hmod : Nat.mod (t + i - 22144) 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hdm : 22144 + 2048 * ((t + i - 22144) / 2048) + Nat.mod (t + i - 22144) 2048 = t + i := by
    have h0 : 2048 * ((t + i - 22144) / 2048) + Nat.mod (t + i - 22144) 2048 = t + i - 22144 := Nat.div_add_mod _ _
    omega
  rw [← hdm]
  have hcases : (t + i - 22144) / 2048 = 0 ∨ (t + i - 22144) / 2048 = 1 ∨ (t + i - 22144) / 2048 = 2 ∨
      (t + i - 22144) / 2048 = 3 ∨ (t + i - 22144) / 2048 = 4 ∨ (t + i - 22144) / 2048 = 5 ∨
      (t + i - 22144) / 2048 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · rw [h, show 22144 + 2048 * 0 + Nat.mod (t + i - 22144) 2048 = 22144 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb0 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)
  · rw [h, show 22144 + 2048 * 1 + Nat.mod (t + i - 22144) 2048 = 24192 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb1 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)
  · rw [h, show 22144 + 2048 * 2 + Nat.mod (t + i - 22144) 2048 = 26240 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb2 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)
  · rw [h, show 22144 + 2048 * 3 + Nat.mod (t + i - 22144) 2048 = 28288 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb3 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)
  · rw [h, show 22144 + 2048 * 4 + Nat.mod (t + i - 22144) 2048 = 30336 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb4 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)
  · rw [h, show 22144 + 2048 * 5 + Nat.mod (t + i - 22144) 2048 = 32384 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb5 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)
  · rw [h, show 22144 + 2048 * 6 + Nat.mod (t + i - 22144) 2048 = 34432 + Nat.mod (t + i - 22144) 2048 by ring]; exact List.all_eq_true.mp mb6 (Nat.mod (t + i - 22144) 2048) (List.mem_range.mpr hmod)

private noncomputable def mkLB (k t off ln : ℕ)
    (a : Block (8 + k) (fun i => HistTile.e 9 (startBinAt 9 t + i)))
    (v : {x : ℕ // x = splitProject4 a (midRange12 k t)})
    (hge : 22144 ≤ t := by decide)
    (hi : t + 2 ^ k ≤ 34740 := by decide)
    (hoff : off = 512 * t := by decide)
    (hln : ln = 2 ^ (8 + k + 1) := by decide)
    (b256 : ncycles 12 a.width ≤ 256 := by decide)
    (wcap : a.width ≤ 3049 := by decide) : B12 off ln :=
  ⟨v.1, by rw [v.2, hln]; exact leaf12_ok a (fun i hi' => halfB_mid t i hge (by omega)) b256 wcap off hoff rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL0 : B12 11337728 65536 :=
  mkLB 7 22144 11337728 65536 b22144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL1 : B12 11403264 65536 :=
  mkLB 7 22272 11403264 65536 b22272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL2 : B12 11468800 65536 :=
  mkLB 7 22400 11468800 65536 b22400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL3 : B12 11534336 65536 :=
  mkLB 7 22528 11534336 65536 b22528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL4 : B12 11599872 65536 :=
  mkLB 7 22656 11599872 65536 b22656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL5 : B12 11665408 65536 :=
  mkLB 7 22784 11665408 65536 b22784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL6 : B12 11730944 65536 :=
  mkLB 7 22912 11730944 65536 b22912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL7 : B12 11796480 65536 :=
  mkLB 7 23040 11796480 65536 b23040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL8 : B12 11862016 65536 :=
  mkLB 7 23168 11862016 65536 b23168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL9 : B12 11927552 65536 :=
  mkLB 7 23296 11927552 65536 b23296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL10 : B12 11993088 65536 :=
  mkLB 7 23424 11993088 65536 b23424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL11 : B12 12058624 65536 :=
  mkLB 7 23552 12058624 65536 b23552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL12 : B12 12124160 65536 :=
  mkLB 7 23680 12124160 65536 b23680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL13 : B12 12189696 65536 :=
  mkLB 7 23808 12189696 65536 b23808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL14 : B12 12255232 65536 :=
  mkLB 7 23936 12255232 65536 b23936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL15 : B12 12320768 65536 :=
  mkLB 7 24064 12320768 65536 b24064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL16 : B12 12386304 65536 :=
  mkLB 7 24192 12386304 65536 b24192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL17 : B12 12451840 65536 :=
  mkLB 7 24320 12451840 65536 b24320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL18 : B12 12517376 65536 :=
  mkLB 7 24448 12517376 65536 b24448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL19 : B12 12582912 65536 :=
  mkLB 7 24576 12582912 65536 b24576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL20 : B12 12648448 65536 :=
  mkLB 7 24704 12648448 65536 b24704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL21 : B12 12713984 65536 :=
  mkLB 7 24832 12713984 65536 b24832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL22 : B12 12779520 65536 :=
  mkLB 7 24960 12779520 65536 b24960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL23 : B12 12845056 65536 :=
  mkLB 7 25088 12845056 65536 b25088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL24 : B12 12910592 65536 :=
  mkLB 7 25216 12910592 65536 b25216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL25 : B12 12976128 65536 :=
  mkLB 7 25344 12976128 65536 b25344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL26 : B12 13041664 65536 :=
  mkLB 7 25472 13041664 65536 b25472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL27 : B12 13107200 65536 :=
  mkLB 7 25600 13107200 65536 b25600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL28 : B12 13172736 65536 :=
  mkLB 7 25728 13172736 65536 b25728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL29 : B12 13238272 65536 :=
  mkLB 7 25856 13238272 65536 b25856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL30 : B12 13303808 65536 :=
  mkLB 7 25984 13303808 65536 b25984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL31 : B12 13369344 65536 :=
  mkLB 7 26112 13369344 65536 b26112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL32 : B12 13434880 65536 :=
  mkLB 7 26240 13434880 65536 b26240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL33 : B12 13500416 65536 :=
  mkLB 7 26368 13500416 65536 b26368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL34 : B12 13565952 65536 :=
  mkLB 7 26496 13565952 65536 b26496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL35 : B12 13631488 65536 :=
  mkLB 7 26624 13631488 65536 b26624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL36 : B12 13697024 65536 :=
  mkLB 7 26752 13697024 65536 b26752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL37 : B12 13762560 65536 :=
  mkLB 7 26880 13762560 65536 b26880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL38 : B12 13828096 65536 :=
  mkLB 7 27008 13828096 65536 b27008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL39 : B12 13893632 65536 :=
  mkLB 7 27136 13893632 65536 b27136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL40 : B12 13959168 65536 :=
  mkLB 7 27264 13959168 65536 b27264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL41 : B12 14024704 65536 :=
  mkLB 7 27392 14024704 65536 b27392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL42 : B12 14090240 65536 :=
  mkLB 7 27520 14090240 65536 b27520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL43 : B12 14155776 65536 :=
  mkLB 7 27648 14155776 65536 b27648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL44 : B12 14221312 65536 :=
  mkLB 7 27776 14221312 65536 b27776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL45 : B12 14286848 65536 :=
  mkLB 7 27904 14286848 65536 b27904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL46 : B12 14352384 65536 :=
  mkLB 7 28032 14352384 65536 b28032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL47 : B12 14417920 65536 :=
  mkLB 7 28160 14417920 65536 b28160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL48 : B12 14483456 65536 :=
  mkLB 7 28288 14483456 65536 b28288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL49 : B12 14548992 65536 :=
  mkLB 7 28416 14548992 65536 b28416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL50 : B12 14614528 65536 :=
  mkLB 7 28544 14614528 65536 b28544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL51 : B12 14680064 65536 :=
  mkLB 7 28672 14680064 65536 b28672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL52 : B12 14745600 65536 :=
  mkLB 7 28800 14745600 65536 b28800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL53 : B12 14811136 65536 :=
  mkLB 7 28928 14811136 65536 b28928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL54 : B12 14876672 65536 :=
  mkLB 7 29056 14876672 65536 b29056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL55 : B12 14942208 65536 :=
  mkLB 7 29184 14942208 65536 b29184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL56 : B12 15007744 65536 :=
  mkLB 7 29312 15007744 65536 b29312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL57 : B12 15073280 65536 :=
  mkLB 7 29440 15073280 65536 b29440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL58 : B12 15138816 65536 :=
  mkLB 7 29568 15138816 65536 b29568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL59 : B12 15204352 65536 :=
  mkLB 7 29696 15204352 65536 b29696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL60 : B12 15269888 65536 :=
  mkLB 7 29824 15269888 65536 b29824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL61 : B12 15335424 65536 :=
  mkLB 7 29952 15335424 65536 b29952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL62 : B12 15400960 65536 :=
  mkLB 7 30080 15400960 65536 b30080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL63 : B12 15466496 65536 :=
  mkLB 7 30208 15466496 65536 b30208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL64 : B12 15532032 65536 :=
  mkLB 7 30336 15532032 65536 b30336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL65 : B12 15597568 65536 :=
  mkLB 7 30464 15597568 65536 b30464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL66 : B12 15663104 65536 :=
  mkLB 7 30592 15663104 65536 b30592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL67 : B12 15728640 65536 :=
  mkLB 7 30720 15728640 65536 b30720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL68 : B12 15794176 65536 :=
  mkLB 7 30848 15794176 65536 b30848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL69 : B12 15859712 65536 :=
  mkLB 7 30976 15859712 65536 b30976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL70 : B12 15925248 65536 :=
  mkLB 7 31104 15925248 65536 b31104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL71 : B12 15990784 65536 :=
  mkLB 7 31232 15990784 65536 b31232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL72 : B12 16056320 32768 :=
  mkLB 6 31360 16056320 32768 b31360k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL73 : B12 16089088 32768 :=
  mkLB 6 31424 16089088 32768 b31424k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL74 : B12 16121856 32768 :=
  mkLB 6 31488 16121856 32768 b31488k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL75 : B12 16154624 32768 :=
  mkLB 6 31552 16154624 32768 b31552k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL76 : B12 16187392 32768 :=
  mkLB 6 31616 16187392 32768 b31616k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL77 : B12 16220160 32768 :=
  mkLB 6 31680 16220160 32768 b31680k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL78 : B12 16252928 32768 :=
  mkLB 6 31744 16252928 32768 b31744k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL79 : B12 16285696 32768 :=
  mkLB 6 31808 16285696 32768 b31808k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL80 : B12 16318464 32768 :=
  mkLB 6 31872 16318464 32768 b31872k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL81 : B12 16351232 32768 :=
  mkLB 6 31936 16351232 32768 b31936k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL82 : B12 16384000 32768 :=
  mkLB 6 32000 16384000 32768 b32000k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL83 : B12 16416768 32768 :=
  mkLB 6 32064 16416768 32768 b32064k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL84 : B12 16449536 32768 :=
  mkLB 6 32128 16449536 32768 b32128k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL85 : B12 16482304 32768 :=
  mkLB 6 32192 16482304 32768 b32192k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL86 : B12 16515072 32768 :=
  mkLB 6 32256 16515072 32768 b32256k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL87 : B12 16547840 32768 :=
  mkLB 6 32320 16547840 32768 b32320k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL88 : B12 16580608 32768 :=
  mkLB 6 32384 16580608 32768 b32384k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL89 : B12 16613376 32768 :=
  mkLB 6 32448 16613376 32768 b32448k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL90 : B12 16646144 32768 :=
  mkLB 6 32512 16646144 32768 b32512k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL91 : B12 16678912 32768 :=
  mkLB 6 32576 16678912 32768 b32576k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL92 : B12 16711680 32768 :=
  mkLB 6 32640 16711680 32768 b32640k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL93 : B12 16744448 32768 :=
  mkLB 6 32704 16744448 32768 b32704k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL94 : B12 16777216 16384 :=
  mkLB 5 32768 16777216 16384 b32768k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL95 : B12 16793600 16384 :=
  mkLB 5 32800 16793600 16384 b32800k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL96 : B12 16809984 16384 :=
  mkLB 5 32832 16809984 16384 b32832k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL97 : B12 16826368 16384 :=
  mkLB 5 32864 16826368 16384 b32864k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL98 : B12 16842752 16384 :=
  mkLB 5 32896 16842752 16384 b32896k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL99 : B12 16859136 16384 :=
  mkLB 5 32928 16859136 16384 b32928k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL100 : B12 16875520 16384 :=
  mkLB 5 32960 16875520 16384 b32960k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL101 : B12 16891904 16384 :=
  mkLB 5 32992 16891904 16384 b32992k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL102 : B12 16908288 16384 :=
  mkLB 5 33024 16908288 16384 b33024k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL103 : B12 16924672 16384 :=
  mkLB 5 33056 16924672 16384 b33056k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL104 : B12 16941056 16384 :=
  mkLB 5 33088 16941056 16384 b33088k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL105 : B12 16957440 16384 :=
  mkLB 5 33120 16957440 16384 b33120k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL106 : B12 16973824 16384 :=
  mkLB 5 33152 16973824 16384 b33152k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL107 : B12 16990208 16384 :=
  mkLB 5 33184 16990208 16384 b33184k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL108 : B12 17006592 16384 :=
  mkLB 5 33216 17006592 16384 b33216k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL109 : B12 17022976 16384 :=
  mkLB 5 33248 17022976 16384 b33248k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL110 : B12 17039360 16384 :=
  mkLB 5 33280 17039360 16384 b33280k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL111 : B12 17055744 16384 :=
  mkLB 5 33312 17055744 16384 b33312k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL112 : B12 17072128 16384 :=
  mkLB 5 33344 17072128 16384 b33344k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL113 : B12 17088512 16384 :=
  mkLB 5 33376 17088512 16384 b33376k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL114 : B12 17104896 16384 :=
  mkLB 5 33408 17104896 16384 b33408k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL115 : B12 17121280 16384 :=
  mkLB 5 33440 17121280 16384 b33440k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL116 : B12 17137664 16384 :=
  mkLB 5 33472 17137664 16384 b33472k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL117 : B12 17154048 16384 :=
  mkLB 5 33504 17154048 16384 b33504k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL118 : B12 17170432 16384 :=
  mkLB 5 33536 17170432 16384 b33536k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL119 : B12 17186816 16384 :=
  mkLB 5 33568 17186816 16384 b33568k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL120 : B12 17203200 16384 :=
  mkLB 5 33600 17203200 16384 b33600k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL121 : B12 17219584 16384 :=
  mkLB 5 33632 17219584 16384 b33632k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL122 : B12 17235968 16384 :=
  mkLB 5 33664 17235968 16384 b33664k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL123 : B12 17252352 16384 :=
  mkLB 5 33696 17252352 16384 b33696k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL124 : B12 17268736 16384 :=
  mkLB 5 33728 17268736 16384 b33728k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL125 : B12 17285120 16384 :=
  mkLB 5 33760 17285120 16384 b33760k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL126 : B12 17301504 16384 :=
  mkLB 5 33792 17301504 16384 b33792k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL127 : B12 17317888 16384 :=
  mkLB 5 33824 17317888 16384 b33824k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL128 : B12 17334272 16384 :=
  mkLB 5 33856 17334272 16384 b33856k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL129 : B12 17350656 16384 :=
  mkLB 5 33888 17350656 16384 b33888k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL130 : B12 17367040 16384 :=
  mkLB 5 33920 17367040 16384 b33920k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL131 : B12 17383424 16384 :=
  mkLB 5 33952 17383424 16384 b33952k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL132 : B12 17399808 16384 :=
  mkLB 5 33984 17399808 16384 b33984k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL133 : B12 17416192 16384 :=
  mkLB 5 34016 17416192 16384 b34016k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL134 : B12 17432576 16384 :=
  mkLB 5 34048 17432576 16384 b34048k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL135 : B12 17448960 16384 :=
  mkLB 5 34080 17448960 16384 b34080k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL136 : B12 17465344 16384 :=
  mkLB 5 34112 17465344 16384 b34112k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL137 : B12 17481728 16384 :=
  mkLB 5 34144 17481728 16384 b34144k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL138 : B12 17498112 16384 :=
  mkLB 5 34176 17498112 16384 b34176k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL139 : B12 17514496 8192 :=
  mkLB 4 34208 17514496 8192 b34208k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL140 : B12 17522688 8192 :=
  mkLB 4 34224 17522688 8192 b34224k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL141 : B12 17530880 8192 :=
  mkLB 4 34240 17530880 8192 b34240k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL142 : B12 17539072 8192 :=
  mkLB 4 34256 17539072 8192 b34256k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL143 : B12 17547264 8192 :=
  mkLB 4 34272 17547264 8192 b34272k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL144 : B12 17555456 8192 :=
  mkLB 4 34288 17555456 8192 b34288k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL145 : B12 17563648 8192 :=
  mkLB 4 34304 17563648 8192 b34304k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL146 : B12 17571840 8192 :=
  mkLB 4 34320 17571840 8192 b34320k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL147 : B12 17580032 8192 :=
  mkLB 4 34336 17580032 8192 b34336k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL148 : B12 17588224 8192 :=
  mkLB 4 34352 17588224 8192 b34352k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL149 : B12 17596416 8192 :=
  mkLB 4 34368 17596416 8192 b34368k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL150 : B12 17604608 8192 :=
  mkLB 4 34384 17604608 8192 b34384k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL151 : B12 17612800 8192 :=
  mkLB 4 34400 17612800 8192 b34400k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL152 : B12 17620992 8192 :=
  mkLB 4 34416 17620992 8192 b34416k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL153 : B12 17629184 8192 :=
  mkLB 4 34432 17629184 8192 b34432k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL154 : B12 17637376 8192 :=
  mkLB 4 34448 17637376 8192 b34448k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL155 : B12 17645568 8192 :=
  mkLB 4 34464 17645568 8192 b34464k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL156 : B12 17653760 8192 :=
  mkLB 4 34480 17653760 8192 b34480k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL157 : B12 17661952 8192 :=
  mkLB 4 34496 17661952 8192 b34496k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL158 : B12 17670144 8192 :=
  mkLB 4 34512 17670144 8192 b34512k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL159 : B12 17678336 8192 :=
  mkLB 4 34528 17678336 8192 b34528k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL160 : B12 17686528 8192 :=
  mkLB 4 34544 17686528 8192 b34544k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL161 : B12 17694720 8192 :=
  mkLB 4 34560 17694720 8192 b34560k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL162 : B12 17702912 8192 :=
  mkLB 4 34576 17702912 8192 b34576k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL163 : B12 17711104 8192 :=
  mkLB 4 34592 17711104 8192 b34592k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL164 : B12 17719296 8192 :=
  mkLB 4 34608 17719296 8192 b34608k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL165 : B12 17727488 8192 :=
  mkLB 4 34624 17727488 8192 b34624k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL166 : B12 17735680 8192 :=
  mkLB 4 34640 17735680 8192 b34640k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL167 : B12 17743872 8192 :=
  mkLB 4 34656 17743872 8192 b34656k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL168 : B12 17752064 8192 :=
  mkLB 4 34672 17752064 8192 b34672k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL169 : B12 17760256 8192 :=
  mkLB 4 34688 17760256 8192 b34688k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL170 : B12 17768448 8192 :=
  mkLB 4 34704 17768448 8192 b34704k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL171 : B12 17776640 8192 :=
  mkLB 4 34720 17776640 8192 b34720k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bL172 : B12 17784832 2048 :=
  mkLB 2 34736 17784832 2048 b34736k2 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def bN0 : B12 11337728 131072 := mkJ bL0 bL1
private noncomputable def bN1 : B12 11468800 131072 := mkJ bL2 bL3
private noncomputable def bN2 : B12 11599872 131072 := mkJ bL4 bL5
private noncomputable def bN3 : B12 11730944 131072 := mkJ bL6 bL7
private noncomputable def bN4 : B12 11862016 131072 := mkJ bL8 bL9
private noncomputable def bN5 : B12 11993088 131072 := mkJ bL10 bL11
private noncomputable def bN6 : B12 12124160 131072 := mkJ bL12 bL13
private noncomputable def bN7 : B12 12255232 131072 := mkJ bL14 bL15
private noncomputable def bN8 : B12 12386304 131072 := mkJ bL16 bL17
private noncomputable def bN9 : B12 12517376 131072 := mkJ bL18 bL19
private noncomputable def bN10 : B12 12648448 131072 := mkJ bL20 bL21
private noncomputable def bN11 : B12 12779520 131072 := mkJ bL22 bL23
private noncomputable def bN12 : B12 12910592 131072 := mkJ bL24 bL25
private noncomputable def bN13 : B12 13041664 131072 := mkJ bL26 bL27
private noncomputable def bN14 : B12 13172736 131072 := mkJ bL28 bL29
private noncomputable def bN15 : B12 13303808 131072 := mkJ bL30 bL31
private noncomputable def bN16 : B12 13434880 131072 := mkJ bL32 bL33
private noncomputable def bN17 : B12 13565952 131072 := mkJ bL34 bL35
private noncomputable def bN18 : B12 13697024 131072 := mkJ bL36 bL37
private noncomputable def bN19 : B12 13828096 131072 := mkJ bL38 bL39
private noncomputable def bN20 : B12 13959168 131072 := mkJ bL40 bL41
private noncomputable def bN21 : B12 11337728 262144 := mkJ bN0 bN1
private noncomputable def bN22 : B12 11599872 262144 := mkJ bN2 bN3
private noncomputable def bN23 : B12 11862016 262144 := mkJ bN4 bN5
private noncomputable def bN24 : B12 12124160 262144 := mkJ bN6 bN7
private noncomputable def bN25 : B12 12386304 262144 := mkJ bN8 bN9
private noncomputable def bN26 : B12 12648448 262144 := mkJ bN10 bN11
private noncomputable def bN27 : B12 12910592 262144 := mkJ bN12 bN13
private noncomputable def bN28 : B12 13172736 262144 := mkJ bN14 bN15
private noncomputable def bN29 : B12 13434880 262144 := mkJ bN16 bN17
private noncomputable def bN30 : B12 13697024 262144 := mkJ bN18 bN19
private noncomputable def bN31 : B12 13959168 196608 := mkJ bN20 bL42
private noncomputable def bN32 : B12 11337728 524288 := mkJ bN21 bN22
private noncomputable def bN33 : B12 11862016 524288 := mkJ bN23 bN24
private noncomputable def bN34 : B12 12386304 524288 := mkJ bN25 bN26
private noncomputable def bN35 : B12 12910592 524288 := mkJ bN27 bN28
private noncomputable def bN36 : B12 13434880 524288 := mkJ bN29 bN30
private noncomputable def bN37 : B12 11337728 1048576 := mkJ bN32 bN33
private noncomputable def bN38 : B12 12386304 1048576 := mkJ bN34 bN35
private noncomputable def bN39 : B12 13434880 720896 := mkJ bN36 bN31
private noncomputable def bN40 : B12 11337728 2097152 := mkJ bN37 bN38
private noncomputable def bN41 : B12 11337728 2818048 := mkJ bN40 bN39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bQ0 : B12 11337728 2818048 :=
  mkJC bN41 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def bN42 : B12 14155776 131072 := mkJ bL43 bL44
private noncomputable def bN43 : B12 14286848 131072 := mkJ bL45 bL46
private noncomputable def bN44 : B12 14417920 131072 := mkJ bL47 bL48
private noncomputable def bN45 : B12 14548992 131072 := mkJ bL49 bL50
private noncomputable def bN46 : B12 14680064 131072 := mkJ bL51 bL52
private noncomputable def bN47 : B12 14811136 131072 := mkJ bL53 bL54
private noncomputable def bN48 : B12 14942208 131072 := mkJ bL55 bL56
private noncomputable def bN49 : B12 15073280 131072 := mkJ bL57 bL58
private noncomputable def bN50 : B12 15204352 131072 := mkJ bL59 bL60
private noncomputable def bN51 : B12 15335424 131072 := mkJ bL61 bL62
private noncomputable def bN52 : B12 15466496 131072 := mkJ bL63 bL64
private noncomputable def bN53 : B12 15597568 131072 := mkJ bL65 bL66
private noncomputable def bN54 : B12 15728640 131072 := mkJ bL67 bL68
private noncomputable def bN55 : B12 15859712 131072 := mkJ bL69 bL70
private noncomputable def bN56 : B12 15990784 98304 := mkJ bL71 bL72
private noncomputable def bN57 : B12 16089088 65536 := mkJ bL73 bL74
private noncomputable def bN58 : B12 16154624 65536 := mkJ bL75 bL76
private noncomputable def bN59 : B12 16220160 65536 := mkJ bL77 bL78
private noncomputable def bN60 : B12 16285696 65536 := mkJ bL79 bL80
private noncomputable def bN61 : B12 16351232 65536 := mkJ bL81 bL82
private noncomputable def bN62 : B12 16416768 65536 := mkJ bL83 bL84
private noncomputable def bN63 : B12 14155776 262144 := mkJ bN42 bN43
private noncomputable def bN64 : B12 14417920 262144 := mkJ bN44 bN45
private noncomputable def bN65 : B12 14680064 262144 := mkJ bN46 bN47
private noncomputable def bN66 : B12 14942208 262144 := mkJ bN48 bN49
private noncomputable def bN67 : B12 15204352 262144 := mkJ bN50 bN51
private noncomputable def bN68 : B12 15466496 262144 := mkJ bN52 bN53
private noncomputable def bN69 : B12 15728640 262144 := mkJ bN54 bN55
private noncomputable def bN70 : B12 15990784 163840 := mkJ bN56 bN57
private noncomputable def bN71 : B12 16154624 131072 := mkJ bN58 bN59
private noncomputable def bN72 : B12 16285696 131072 := mkJ bN60 bN61
private noncomputable def bN73 : B12 16416768 98304 := mkJ bN62 bL85
private noncomputable def bN74 : B12 14155776 524288 := mkJ bN63 bN64
private noncomputable def bN75 : B12 14680064 524288 := mkJ bN65 bN66
private noncomputable def bN76 : B12 15204352 524288 := mkJ bN67 bN68
private noncomputable def bN77 : B12 15728640 425984 := mkJ bN69 bN70
private noncomputable def bN78 : B12 16154624 262144 := mkJ bN71 bN72
private noncomputable def bN79 : B12 14155776 1048576 := mkJ bN74 bN75
private noncomputable def bN80 : B12 15204352 950272 := mkJ bN76 bN77
private noncomputable def bN81 : B12 16154624 360448 := mkJ bN78 bN73
private noncomputable def bN82 : B12 14155776 1998848 := mkJ bN79 bN80
private noncomputable def bN83 : B12 14155776 2359296 := mkJ bN82 bN81
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bQ1 : B12 14155776 2359296 :=
  mkJC bN83 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def bN84 : B12 16515072 65536 := mkJ bL86 bL87
private noncomputable def bN85 : B12 16580608 65536 := mkJ bL88 bL89
private noncomputable def bN86 : B12 16646144 65536 := mkJ bL90 bL91
private noncomputable def bN87 : B12 16711680 65536 := mkJ bL92 bL93
private noncomputable def bN88 : B12 16777216 32768 := mkJ bL94 bL95
private noncomputable def bN89 : B12 16809984 32768 := mkJ bL96 bL97
private noncomputable def bN90 : B12 16842752 32768 := mkJ bL98 bL99
private noncomputable def bN91 : B12 16875520 32768 := mkJ bL100 bL101
private noncomputable def bN92 : B12 16908288 32768 := mkJ bL102 bL103
private noncomputable def bN93 : B12 16941056 32768 := mkJ bL104 bL105
private noncomputable def bN94 : B12 16973824 32768 := mkJ bL106 bL107
private noncomputable def bN95 : B12 17006592 32768 := mkJ bL108 bL109
private noncomputable def bN96 : B12 17039360 32768 := mkJ bL110 bL111
private noncomputable def bN97 : B12 17072128 32768 := mkJ bL112 bL113
private noncomputable def bN98 : B12 17104896 32768 := mkJ bL114 bL115
private noncomputable def bN99 : B12 17137664 32768 := mkJ bL116 bL117
private noncomputable def bN100 : B12 17170432 32768 := mkJ bL118 bL119
private noncomputable def bN101 : B12 17203200 32768 := mkJ bL120 bL121
private noncomputable def bN102 : B12 17235968 32768 := mkJ bL122 bL123
private noncomputable def bN103 : B12 17268736 32768 := mkJ bL124 bL125
private noncomputable def bN104 : B12 17301504 32768 := mkJ bL126 bL127
private noncomputable def bN105 : B12 16515072 131072 := mkJ bN84 bN85
private noncomputable def bN106 : B12 16646144 131072 := mkJ bN86 bN87
private noncomputable def bN107 : B12 16777216 65536 := mkJ bN88 bN89
private noncomputable def bN108 : B12 16842752 65536 := mkJ bN90 bN91
private noncomputable def bN109 : B12 16908288 65536 := mkJ bN92 bN93
private noncomputable def bN110 : B12 16973824 65536 := mkJ bN94 bN95
private noncomputable def bN111 : B12 17039360 65536 := mkJ bN96 bN97
private noncomputable def bN112 : B12 17104896 65536 := mkJ bN98 bN99
private noncomputable def bN113 : B12 17170432 65536 := mkJ bN100 bN101
private noncomputable def bN114 : B12 17235968 65536 := mkJ bN102 bN103
private noncomputable def bN115 : B12 17301504 49152 := mkJ bN104 bL128
private noncomputable def bN116 : B12 16515072 262144 := mkJ bN105 bN106
private noncomputable def bN117 : B12 16777216 131072 := mkJ bN107 bN108
private noncomputable def bN118 : B12 16908288 131072 := mkJ bN109 bN110
private noncomputable def bN119 : B12 17039360 131072 := mkJ bN111 bN112
private noncomputable def bN120 : B12 17170432 131072 := mkJ bN113 bN114
private noncomputable def bN121 : B12 16515072 393216 := mkJ bN116 bN117
private noncomputable def bN122 : B12 16908288 262144 := mkJ bN118 bN119
private noncomputable def bN123 : B12 17170432 180224 := mkJ bN120 bN115
private noncomputable def bN124 : B12 16515072 655360 := mkJ bN121 bN122
private noncomputable def bN125 : B12 16515072 835584 := mkJ bN124 bN123
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bQ2 : B12 16515072 835584 :=
  mkJC bN125 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def bN126 : B12 17350656 32768 := mkJ bL129 bL130
private noncomputable def bN127 : B12 17383424 32768 := mkJ bL131 bL132
private noncomputable def bN128 : B12 17416192 32768 := mkJ bL133 bL134
private noncomputable def bN129 : B12 17448960 32768 := mkJ bL135 bL136
private noncomputable def bN130 : B12 17481728 32768 := mkJ bL137 bL138
private noncomputable def bN131 : B12 17514496 16384 := mkJ bL139 bL140
private noncomputable def bN132 : B12 17530880 16384 := mkJ bL141 bL142
private noncomputable def bN133 : B12 17547264 16384 := mkJ bL143 bL144
private noncomputable def bN134 : B12 17563648 16384 := mkJ bL145 bL146
private noncomputable def bN135 : B12 17580032 16384 := mkJ bL147 bL148
private noncomputable def bN136 : B12 17596416 16384 := mkJ bL149 bL150
private noncomputable def bN137 : B12 17612800 16384 := mkJ bL151 bL152
private noncomputable def bN138 : B12 17629184 16384 := mkJ bL153 bL154
private noncomputable def bN139 : B12 17645568 16384 := mkJ bL155 bL156
private noncomputable def bN140 : B12 17661952 16384 := mkJ bL157 bL158
private noncomputable def bN141 : B12 17678336 16384 := mkJ bL159 bL160
private noncomputable def bN142 : B12 17694720 16384 := mkJ bL161 bL162
private noncomputable def bN143 : B12 17711104 16384 := mkJ bL163 bL164
private noncomputable def bN144 : B12 17727488 16384 := mkJ bL165 bL166
private noncomputable def bN145 : B12 17743872 16384 := mkJ bL167 bL168
private noncomputable def bN146 : B12 17760256 16384 := mkJ bL169 bL170
private noncomputable def bN147 : B12 17776640 10240 := mkJ bL171 bL172
private noncomputable def bN148 : B12 17350656 65536 := mkJ bN126 bN127
private noncomputable def bN149 : B12 17416192 65536 := mkJ bN128 bN129
private noncomputable def bN150 : B12 17481728 49152 := mkJ bN130 bN131
private noncomputable def bN151 : B12 17530880 32768 := mkJ bN132 bN133
private noncomputable def bN152 : B12 17563648 32768 := mkJ bN134 bN135
private noncomputable def bN153 : B12 17596416 32768 := mkJ bN136 bN137
private noncomputable def bN154 : B12 17629184 32768 := mkJ bN138 bN139
private noncomputable def bN155 : B12 17661952 32768 := mkJ bN140 bN141
private noncomputable def bN156 : B12 17694720 32768 := mkJ bN142 bN143
private noncomputable def bN157 : B12 17727488 32768 := mkJ bN144 bN145
private noncomputable def bN158 : B12 17760256 26624 := mkJ bN146 bN147
private noncomputable def bN159 : B12 17350656 131072 := mkJ bN148 bN149
private noncomputable def bN160 : B12 17481728 81920 := mkJ bN150 bN151
private noncomputable def bN161 : B12 17563648 65536 := mkJ bN152 bN153
private noncomputable def bN162 : B12 17629184 65536 := mkJ bN154 bN155
private noncomputable def bN163 : B12 17694720 65536 := mkJ bN156 bN157
private noncomputable def bN164 : B12 17350656 212992 := mkJ bN159 bN160
private noncomputable def bN165 : B12 17563648 131072 := mkJ bN161 bN162
private noncomputable def bN166 : B12 17694720 92160 := mkJ bN163 bN158
private noncomputable def bN167 : B12 17350656 344064 := mkJ bN164 bN165
private noncomputable def bN168 : B12 17350656 436224 := mkJ bN167 bN166
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def bQ3 : B12 17350656 436224 :=
  mkJC bN168 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
private noncomputable def bN169 : B12 11337728 5177344 := mkJ bQ0 bQ1
private noncomputable def bN170 : B12 16515072 1271808 := mkJ bQ2 bQ3
private noncomputable def bN171 : B12 11337728 6449152 := mkJ bN169 bN170

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def halfB : {v : ℕ // v = bN171.val} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

theorem halfB_eq : Band12 (Even4AP.baseBin 12 + 11337728) 6449152 halfB.val := by
  rw [halfB.property]; exact bN171.eq

theorem hist12_lt_256 {r j : ℕ} (hr : r < 12) (hj : Even4AP.baseBin 12 ≤ j) : hist12 r j < 256 := by
  by_cases hcap : Even4AP.capBin 12 < j
  · rw [past_cap12 hr hcap]; decide
  · have hjcap : j ≤ Even4AP.capBin 12 := by omega
    have hpb : logBin (Even4AP.rate 12) HistTile.bound = Even4AP.capBin 12 := pin_constants12.2.1
    have hid_le : ideal (Even4AP.rate 12) j ≤ HistTile.bound := (ideal_log (by decide : 0 < HistTile.bound)).2 (by omega)
    have hid_gt : 1 < ideal (Even4AP.rate 12) j := e12_gt_one hj
    have he_eq : e12 j = ideal (Even4AP.rate 12) j - 1 := by rw [e12]; exact min_eq_right (by omega)
    have hc : Real.exp ((j : ℝ) / ((Even4AP.rate 12 : ℕ) : ℝ)) ≤ (ideal (Even4AP.rate 12) j : ℝ) := Nat.le_ceil _
    have hexp_j : Real.exp ((j : ℝ) / ((Even4AP.rate 12 : ℕ) : ℝ)) ≤ (e12 j : ℝ) + 1 := by
      have hid_cast : ((ideal (Even4AP.rate 12) j : ℕ) : ℝ) = (e12 j : ℝ) + 1 := by
        rw [he_eq, Nat.cast_sub (by omega : 1 ≤ ideal (Even4AP.rate 12) j), Nat.cast_one]; ring
      linarith only [hc, hid_cast]
    have hexp_1 : Real.exp (1 / 1048576 : ℝ) ≤ 1 + 2 / 1048576 := by
      have hb := Real.exp_bound' (n := 2) (show (0 : ℝ) ≤ 1 / 1048576 by norm_num) (show (1 : ℝ) / 1048576 ≤ 1 by norm_num) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      linarith only [hb]
    have hcov_next : (ideal (Even4AP.rate 12) (j + 1) : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) / ((Even4AP.rate 12 : ℕ) : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hr12 : (Even4AP.rate 12 : ℕ) = 1048576 := by decide
    have hexp_next : Real.exp (((j + 1 : ℕ) : ℝ) / ((Even4AP.rate 12 : ℕ) : ℝ)) =
        Real.exp ((j : ℝ) / ((Even4AP.rate 12 : ℕ) : ℝ)) * Real.exp (1 / 1048576 : ℝ) := by
      rw [hr12, Nat.cast_add, Nat.cast_one, add_div, Real.exp_add]; norm_num
    have he_bound : (e12 j : ℝ) ≤ 1000000000 := by exact_mod_cast (min_le_left HistTile.bound _ : e12 j ≤ HistTile.bound)
    have hid_next : (ideal (Even4AP.rate 12) (j + 1) : ℝ) < (e12 j : ℝ) + 2000 := by
      have hm := mul_le_mul hexp_j hexp_1 (Real.exp_pos _).le (by positivity)
      rw [← hexp_next] at hm
      linarith only [hcov_next, hm, he_bound]
    have he_next_le : e12 (j + 1) ≤ ideal (Even4AP.rate 12) (j + 1) - 1 := min_le_right _ _
    have hid_next_nat : ideal (Even4AP.rate 12) (j + 1) < e12 j + 2000 := by exact_mod_cast hid_next
    have hdiff : e12 (j + 1) - e12 j ≤ 3000 := by omega
    rw [hist12_eq hr hid_gt]
    exact (PrimePowerAP.HistSieve.count_cap (by decide : 0 < 12) hdiff (e12 j) r).trans_lt (by decide)

private theorem join_trim_band {lenA lenB lenC : ℕ} (hAB : lenC ≤ lenA + lenB)
    (f : ℕ → ℕ) (fit : Fits 8 (lenA + lenB) f)
    (pA pB : ℕ) (hA : pA = packed 8 lenA f) (hB : pB = packed 8 lenB (fun i => f (lenA + i))) :
    (pA + (pB <<< (8 * lenA))) &&& ((1 <<< (8 * lenC)) - 1) = packed 8 lenC f := by
  have hsum : pA + (pB <<< (8 * lenA)) = packed 8 (lenA + lenB) f := by
    rw [hA, hB, Nat.shiftLeft_eq, pow_mul]
    have hsp := Packing.split (2 ^ 8) lenA lenB f
    change packed 8 (lenA + lenB) f = packed 8 lenA f + (2 ^ 8) ^ lenA * packed 8 lenB (fun i => f (lenA + i)) at hsp
    rw [Nat.mul_comm ((2 ^ 8) ^ lenA)] at hsp
    exact hsp.symm
  have hdec : lenA + lenB = lenC + (lenA + lenB - lenC) := (Nat.add_sub_cancel' hAB).symm
  have hsp2 := Packing.split (2 ^ 8) lenC (lenA + lenB - lenC) f
  rw [← hdec] at hsp2
  change packed 8 (lenA + lenB) f = packed 8 lenC f + (2 ^ 8) ^ lenC * packed 8 (lenA + lenB - lenC) (fun i => f (lenC + i)) at hsp2
  rw [Nat.mul_comm ((2 ^ 8) ^ lenC)] at hsp2
  have hlt : packed 8 lenC f < 2 ^ (8 * lenC) := packed_lt 8 lenC f (fun i hi => fit i (hi.trans_le hAB))
  rw [hsum, hsp2, ← pow_mul, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private noncomputable def trimClass12 (c : ℕ) : ℕ :=
  let partA := splitExtract 11337728 c halfA.val
  let partB := splitExtract 6449152 c halfB.val
  (partA + (partB <<< (8 * 11337728))) &&& ((1 <<< (8 * 17786016)) - 1)

private theorem trimClass12_eq (c : ℕ) (hc : c < 4) :
    trimClass12 c = packed 8 17786016 (fun i => hist12 (res12 c) (Even4AP.baseBin 12 + i)) := by
  let f := fun i => hist12 (res12 c) (Even4AP.baseBin 12 + i)
  have hA := halfA_eq c hc
  have hB := halfB_eq c hc
  have hBc : packed 8 6449152 (fun i => hist12 (res12 c) (Even4AP.baseBin 12 + 11337728 + i)) =
      packed 8 6449152 (fun i => f (11337728 + i)) :=
    pack_congr _ _ fun i _ => congrArg (hist12 (res12 c)) (Nat.add_assoc (Even4AP.baseBin 12) 11337728 i)
  rw [hBc] at hB
  have fitF : Fits 8 (11337728 + 6449152) f := fun i _ =>
    hist12_lt_256 (by rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide) (by omega)
  exact join_trim_band (by decide) f fitF _ _ hA hB

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c0 : {v : ℕ // v = trimClass12 0} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

theorem c0_eq : c0.val = packed 8 17786016 (fun i => hist12 1 (Even4AP.baseBin 12 + i)) := by
  have h := c0.property.trans (trimClass12_eq 0 (by decide))
  simpa [res12] using h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1 : {v : ℕ // v = trimClass12 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

theorem c1_eq : c1.val = packed 8 17786016 (fun i => hist12 5 (Even4AP.baseBin 12 + i)) := by
  have h := c1.property.trans (trimClass12_eq 1 (by decide))
  simpa [res12] using h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c2 : {v : ℕ // v = trimClass12 2} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

theorem c2_eq : c2.val = packed 8 17786016 (fun i => hist12 7 (Even4AP.baseBin 12 + i)) := by
  have h := c2.property.trans (trimClass12_eq 2 (by decide))
  simpa [res12] using h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c3 : {v : ℕ // v = trimClass12 3} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

theorem c3_eq : c3.val = packed 8 17786016 (fun i => hist12 11 (Even4AP.baseBin 12 + i)) := by
  have h := c3.property.trans (trimClass12_eq 3 (by decide))
  simpa [res12] using h

noncomputable def classWord12 : ℕ → ℕ
  | 0 => c0.val
  | 1 => c1.val
  | 2 => c2.val
  | _ => c3.val

theorem classWord12_eq (c : ℕ) (hc : c < 4) :
    classWord12 c = packed 8 17786016 (fun i => hist12 (res12 c) (Even4AP.baseBin 12 + i)) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · exact c0_eq
  · exact c1_eq
  · exact c2_eq
  · exact c3_eq

end Even4AP.Q12BlocksB
