import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.CompBase

noncomputable section

namespace F260
namespace F260Rows
noncomputable section
open HistSieve RowSieve PackedWord Comp CompSlice

abbrev R0 := Option (List (List Nat))
abbrev ex1 (r : Nat) := extractOneRowF (mkRowMasks 1) allSpecs12 r
abbrev ex2 (s : List ModSpec) (r : Nat) := extractOneRowF (mkRowMasks 2) s r
abbrev ex4 (s : List ModSpec) (r : Nat) := extractOneRowF (mkRowMasks 4) s r

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg0_v : R0 := by guard_target = (fun _ : ?v = ex1 0 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg0_eq : PLift (rg0_v = ex1 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg4_v : R0 := by guard_target = (fun _ : ?v = ex1 4 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg4_eq : PLift (rg4_v = ex1 4) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg8_v : R0 := by guard_target = (fun _ : ?v = ex1 8 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg8_eq : PLift (rg8_v = ex1 8) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg12_v : R0 := by guard_target = (fun _ : ?v = ex1 12 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg12_eq : PLift (rg12_v = ex1 12) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg16_v : R0 := by guard_target = (fun _ : ?v = ex1 16 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg16_eq : PLift (rg16_v = ex1 16) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg20_v : R0 := by guard_target = (fun _ : ?v = ex1 20 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg20_eq : PLift (rg20_v = ex1 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg24_v : R0 := by guard_target = (fun _ : ?v = ex1 24 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg24_eq : PLift (rg24_v = ex1 24) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg28_v : R0 := by guard_target = (fun _ : ?v = ex1 28 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg28_eq : PLift (rg28_v = ex1 28) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg32_v : R0 := by guard_target = (fun _ : ?v = ex1 32 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg32_eq : PLift (rg32_v = ex1 32) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg36_v : R0 := by guard_target = (fun _ : ?v = ex1 36 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg36_eq : PLift (rg36_v = ex1 36) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg40_v : R0 := by guard_target = (fun _ : ?v = ex1 40 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg40_eq : PLift (rg40_v = ex1 40) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg44_v : R0 := by guard_target = (fun _ : ?v = ex1 44 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg44_eq : PLift (rg44_v = ex1 44) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg48_v : R0 := by guard_target = (fun _ : ?v = ex1 48 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg48_eq : PLift (rg48_v = ex1 48) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg52_v : R0 := by guard_target = (fun _ : ?v = ex1 52 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg52_eq : PLift (rg52_v = ex1 52) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg56_v : R0 := by guard_target = (fun _ : ?v = ex1 56 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg56_eq : PLift (rg56_v = ex1 56) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg60_v : R0 := by guard_target = (fun _ : ?v = ex1 60 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg60_eq : PLift (rg60_v = ex1 60) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg64_v : R0 := by guard_target = (fun _ : ?v = ex1 64 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg64_eq : PLift (rg64_v = ex1 64) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg68_v : R0 := by guard_target = (fun _ : ?v = ex1 68 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg68_eq : PLift (rg68_v = ex1 68) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg72_v : R0 := by guard_target = (fun _ : ?v = ex1 72 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg72_eq : PLift (rg72_v = ex1 72) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg76_v : R0 := by guard_target = (fun _ : ?v = ex1 76 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg76_eq : PLift (rg76_v = ex1 76) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg80_v : R0 := by guard_target = (fun _ : ?v = ex1 80 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg80_eq : PLift (rg80_v = ex1 80) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg84_v : R0 := by guard_target = (fun _ : ?v = ex1 84 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg84_eq : PLift (rg84_v = ex1 84) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg88_v : R0 := by guard_target = (fun _ : ?v = ex1 88 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg88_eq : PLift (rg88_v = ex1 88) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg92_v : R0 := by guard_target = (fun _ : ?v = ex1 92 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg92_eq : PLift (rg92_v = ex1 92) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg96_v : R0 := by guard_target = (fun _ : ?v = ex1 96 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg96_eq : PLift (rg96_v = ex1 96) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg100_v : R0 := by guard_target = (fun _ : ?v = ex1 100 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg100_eq : PLift (rg100_v = ex1 100) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg104_v : R0 := by guard_target = (fun _ : ?v = ex1 104 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg104_eq : PLift (rg104_v = ex1 104) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg108_v : R0 := by guard_target = (fun _ : ?v = ex1 108 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg108_eq : PLift (rg108_v = ex1 108) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg112_v : R0 := by guard_target = (fun _ : ?v = ex1 112 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg112_eq : PLift (rg112_v = ex1 112) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg116_v : R0 := by guard_target = (fun _ : ?v = ex1 116 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg116_eq : PLift (rg116_v = ex1 116) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg120_v : R0 := by guard_target = (fun _ : ?v = ex1 120 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg120_eq : PLift (rg120_v = ex1 120) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg124_v : R0 := by guard_target = (fun _ : ?v = ex1 124 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg124_eq : PLift (rg124_v = ex1 124) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg128_v : R0 := by guard_target = (fun _ : ?v = ex1 128 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg128_eq : PLift (rg128_v = ex1 128) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg132_v : R0 := by guard_target = (fun _ : ?v = ex1 132 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg132_eq : PLift (rg132_v = ex1 132) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg136_v : R0 := by guard_target = (fun _ : ?v = ex1 136 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg136_eq : PLift (rg136_v = ex1 136) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg140_v : R0 := by guard_target = (fun _ : ?v = ex1 140 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg140_eq : PLift (rg140_v = ex1 140) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg144_v : R0 := by guard_target = (fun _ : ?v = ex1 144 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg144_eq : PLift (rg144_v = ex1 144) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg148_v : R0 := by guard_target = (fun _ : ?v = ex1 148 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg148_eq : PLift (rg148_v = ex1 148) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg152_v : R0 := by guard_target = (fun _ : ?v = ex1 152 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg152_eq : PLift (rg152_v = ex1 152) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg156_v : R0 := by guard_target = (fun _ : ?v = ex1 156 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg156_eq : PLift (rg156_v = ex1 156) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg160_v : R0 := by guard_target = (fun _ : ?v = ex1 160 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg160_eq : PLift (rg160_v = ex1 160) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg164_v : R0 := by guard_target = (fun _ : ?v = ex1 164 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg164_eq : PLift (rg164_v = ex1 164) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg168_v : R0 := by guard_target = (fun _ : ?v = ex1 168 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg168_eq : PLift (rg168_v = ex1 168) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg172_v : R0 := by guard_target = (fun _ : ?v = ex1 172 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg172_eq : PLift (rg172_v = ex1 172) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg176_v : R0 := by guard_target = (fun _ : ?v = ex1 176 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg176_eq : PLift (rg176_v = ex1 176) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg180_v : R0 := by guard_target = (fun _ : ?v = ex1 180 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg180_eq : PLift (rg180_v = ex1 180) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg184_v : R0 := by guard_target = (fun _ : ?v = ex1 184 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg184_eq : PLift (rg184_v = ex1 184) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg188_v : R0 := by guard_target = (fun _ : ?v = ex1 188 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg188_eq : PLift (rg188_v = ex1 188) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg192_v : R0 := by guard_target = (fun _ : ?v = ex1 192 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg192_eq : PLift (rg192_v = ex1 192) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg196_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 196 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg196_0_eq : PLift (rg196_0_v = ex2 spH0 196) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg198_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 198 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg198_0_eq : PLift (rg198_0_v = ex2 spH0 198) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg200_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 200 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg200_0_eq : PLift (rg200_0_v = ex2 spH0 200) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg202_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 202 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg202_0_eq : PLift (rg202_0_v = ex2 spH0 202) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg204_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 204 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg204_0_eq : PLift (rg204_0_v = ex2 spH0 204) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg206_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 206 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg206_0_eq : PLift (rg206_0_v = ex2 spH0 206) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg208_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 208 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg208_0_eq : PLift (rg208_0_v = ex2 spH0 208) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg210_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 210 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg210_0_eq : PLift (rg210_0_v = ex2 spH0 210) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg212_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 212 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg212_0_eq : PLift (rg212_0_v = ex2 spH0 212) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg214_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 214 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg214_0_eq : PLift (rg214_0_v = ex2 spH0 214) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg216_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 216 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg216_0_eq : PLift (rg216_0_v = ex2 spH0 216) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg218_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 218 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg218_0_eq : PLift (rg218_0_v = ex2 spH0 218) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg219_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spH0 219 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg219_0_eq : PLift (rg219_0_v = ex4 spH0 219) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg221_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spH0 221 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg221_0_eq : PLift (rg221_0_v = ex4 spH0 221) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 223 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_0_eq : PLift (rg223_0_v = ex4 spQ0 223) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 224 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_0_eq : PLift (rg224_0_v = ex4 spQ0 224) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 225 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_0_eq : PLift (rg225_0_v = ex4 spQ0 225) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 226 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_0_eq : PLift (rg226_0_v = ex4 spQ0 226) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 227 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_0_eq : PLift (rg227_0_v = ex4 spQ0 227) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 228 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_0_eq : PLift (rg228_0_v = ex4 spQ0 228) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 229 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_0_eq : PLift (rg229_0_v = ex4 spQ0 229) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 230 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_0_eq : PLift (rg230_0_v = ex4 spQ0 230) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 231 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_0_eq : PLift (rg231_0_v = ex4 spQ0 231) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 232 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_0_eq : PLift (rg232_0_v = ex4 spQ0 232) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ0 233 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_0_eq : PLift (rg233_0_v = ex4 spQ0 233) := ⟨by decide +kernel⟩

end
end F260Rows
end F260
