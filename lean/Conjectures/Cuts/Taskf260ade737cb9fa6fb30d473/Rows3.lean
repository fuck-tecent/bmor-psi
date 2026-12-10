import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.CompBase

noncomputable section

namespace F260
namespace F260Rows
noncomputable section
open HistSieve RowSieve PackedWord Comp CompSlice

private abbrev R0 := Option (List (List Nat))
private abbrev ex1 (r : Nat) := extractOneRowF (mkRowMasks 1) allSpecs12 r
private abbrev ex2 (s : List ModSpec) (r : Nat) := extractOneRowF (mkRowMasks 2) s r
private abbrev ex4 (s : List ModSpec) (r : Nat) := extractOneRowF (mkRowMasks 4) s r

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg2_v : R0 := by guard_target = (fun _ : ?v = ex1 2 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg2_eq : PLift (rg2_v = ex1 2) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg6_v : R0 := by guard_target = (fun _ : ?v = ex1 6 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg6_eq : PLift (rg6_v = ex1 6) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg10_v : R0 := by guard_target = (fun _ : ?v = ex1 10 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg10_eq : PLift (rg10_v = ex1 10) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg14_v : R0 := by guard_target = (fun _ : ?v = ex1 14 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg14_eq : PLift (rg14_v = ex1 14) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg18_v : R0 := by guard_target = (fun _ : ?v = ex1 18 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg18_eq : PLift (rg18_v = ex1 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg22_v : R0 := by guard_target = (fun _ : ?v = ex1 22 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg22_eq : PLift (rg22_v = ex1 22) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg26_v : R0 := by guard_target = (fun _ : ?v = ex1 26 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg26_eq : PLift (rg26_v = ex1 26) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg30_v : R0 := by guard_target = (fun _ : ?v = ex1 30 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg30_eq : PLift (rg30_v = ex1 30) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg34_v : R0 := by guard_target = (fun _ : ?v = ex1 34 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg34_eq : PLift (rg34_v = ex1 34) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg38_v : R0 := by guard_target = (fun _ : ?v = ex1 38 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg38_eq : PLift (rg38_v = ex1 38) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg42_v : R0 := by guard_target = (fun _ : ?v = ex1 42 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg42_eq : PLift (rg42_v = ex1 42) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg46_v : R0 := by guard_target = (fun _ : ?v = ex1 46 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg46_eq : PLift (rg46_v = ex1 46) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg50_v : R0 := by guard_target = (fun _ : ?v = ex1 50 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg50_eq : PLift (rg50_v = ex1 50) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg54_v : R0 := by guard_target = (fun _ : ?v = ex1 54 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg54_eq : PLift (rg54_v = ex1 54) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg58_v : R0 := by guard_target = (fun _ : ?v = ex1 58 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg58_eq : PLift (rg58_v = ex1 58) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg62_v : R0 := by guard_target = (fun _ : ?v = ex1 62 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg62_eq : PLift (rg62_v = ex1 62) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg66_v : R0 := by guard_target = (fun _ : ?v = ex1 66 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg66_eq : PLift (rg66_v = ex1 66) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg70_v : R0 := by guard_target = (fun _ : ?v = ex1 70 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg70_eq : PLift (rg70_v = ex1 70) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg74_v : R0 := by guard_target = (fun _ : ?v = ex1 74 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg74_eq : PLift (rg74_v = ex1 74) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg78_v : R0 := by guard_target = (fun _ : ?v = ex1 78 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg78_eq : PLift (rg78_v = ex1 78) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg82_v : R0 := by guard_target = (fun _ : ?v = ex1 82 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg82_eq : PLift (rg82_v = ex1 82) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg86_v : R0 := by guard_target = (fun _ : ?v = ex1 86 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg86_eq : PLift (rg86_v = ex1 86) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg90_v : R0 := by guard_target = (fun _ : ?v = ex1 90 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg90_eq : PLift (rg90_v = ex1 90) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg94_v : R0 := by guard_target = (fun _ : ?v = ex1 94 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg94_eq : PLift (rg94_v = ex1 94) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg98_v : R0 := by guard_target = (fun _ : ?v = ex1 98 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg98_eq : PLift (rg98_v = ex1 98) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg102_v : R0 := by guard_target = (fun _ : ?v = ex1 102 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg102_eq : PLift (rg102_v = ex1 102) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg106_v : R0 := by guard_target = (fun _ : ?v = ex1 106 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg106_eq : PLift (rg106_v = ex1 106) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg110_v : R0 := by guard_target = (fun _ : ?v = ex1 110 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg110_eq : PLift (rg110_v = ex1 110) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg114_v : R0 := by guard_target = (fun _ : ?v = ex1 114 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg114_eq : PLift (rg114_v = ex1 114) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg118_v : R0 := by guard_target = (fun _ : ?v = ex1 118 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg118_eq : PLift (rg118_v = ex1 118) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg122_v : R0 := by guard_target = (fun _ : ?v = ex1 122 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg122_eq : PLift (rg122_v = ex1 122) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg126_v : R0 := by guard_target = (fun _ : ?v = ex1 126 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg126_eq : PLift (rg126_v = ex1 126) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg130_v : R0 := by guard_target = (fun _ : ?v = ex1 130 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg130_eq : PLift (rg130_v = ex1 130) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg134_v : R0 := by guard_target = (fun _ : ?v = ex1 134 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg134_eq : PLift (rg134_v = ex1 134) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg138_v : R0 := by guard_target = (fun _ : ?v = ex1 138 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg138_eq : PLift (rg138_v = ex1 138) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg142_v : R0 := by guard_target = (fun _ : ?v = ex1 142 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg142_eq : PLift (rg142_v = ex1 142) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg146_v : R0 := by guard_target = (fun _ : ?v = ex1 146 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg146_eq : PLift (rg146_v = ex1 146) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg150_v : R0 := by guard_target = (fun _ : ?v = ex1 150 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg150_eq : PLift (rg150_v = ex1 150) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg154_v : R0 := by guard_target = (fun _ : ?v = ex1 154 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg154_eq : PLift (rg154_v = ex1 154) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg158_v : R0 := by guard_target = (fun _ : ?v = ex1 158 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg158_eq : PLift (rg158_v = ex1 158) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg162_v : R0 := by guard_target = (fun _ : ?v = ex1 162 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg162_eq : PLift (rg162_v = ex1 162) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg166_v : R0 := by guard_target = (fun _ : ?v = ex1 166 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg166_eq : PLift (rg166_v = ex1 166) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg170_v : R0 := by guard_target = (fun _ : ?v = ex1 170 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg170_eq : PLift (rg170_v = ex1 170) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg174_v : R0 := by guard_target = (fun _ : ?v = ex1 174 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg174_eq : PLift (rg174_v = ex1 174) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg178_v : R0 := by guard_target = (fun _ : ?v = ex1 178 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg178_eq : PLift (rg178_v = ex1 178) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg182_v : R0 := by guard_target = (fun _ : ?v = ex1 182 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg182_eq : PLift (rg182_v = ex1 182) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg186_v : R0 := by guard_target = (fun _ : ?v = ex1 186 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg186_eq : PLift (rg186_v = ex1 186) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg190_v : R0 := by guard_target = (fun _ : ?v = ex1 190 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg190_eq : PLift (rg190_v = ex1 190) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg194_v : R0 := by guard_target = (fun _ : ?v = ex1 194 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg194_eq : PLift (rg194_v = ex1 194) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg197_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 197 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg197_0_eq : PLift (rg197_0_v = ex2 spH0 197) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg199_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 199 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg199_0_eq : PLift (rg199_0_v = ex2 spH0 199) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg201_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 201 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg201_0_eq : PLift (rg201_0_v = ex2 spH0 201) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg203_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 203 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg203_0_eq : PLift (rg203_0_v = ex2 spH0 203) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg205_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 205 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg205_0_eq : PLift (rg205_0_v = ex2 spH0 205) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg207_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 207 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg207_0_eq : PLift (rg207_0_v = ex2 spH0 207) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg209_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 209 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg209_0_eq : PLift (rg209_0_v = ex2 spH0 209) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg211_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 211 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg211_0_eq : PLift (rg211_0_v = ex2 spH0 211) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg213_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 213 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg213_0_eq : PLift (rg213_0_v = ex2 spH0 213) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg215_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 215 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg215_0_eq : PLift (rg215_0_v = ex2 spH0 215) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg217_0_v : R0 := by guard_target = (fun _ : ?v = ex2 spH0 217 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg217_0_eq : PLift (rg217_0_v = ex2 spH0 217) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg220_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spH0 220 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg220_0_eq : PLift (rg220_0_v = ex4 spH0 220) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg222_0_v : R0 := by guard_target = (fun _ : ?v = ex4 spH0 222 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg222_0_eq : PLift (rg222_0_v = ex4 spH0 222) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 223 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_2_eq : PLift (rg223_2_v = ex4 spQ2 223) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 224 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_2_eq : PLift (rg224_2_v = ex4 spQ2 224) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 225 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_2_eq : PLift (rg225_2_v = ex4 spQ2 225) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 226 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_2_eq : PLift (rg226_2_v = ex4 spQ2 226) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 227 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_2_eq : PLift (rg227_2_v = ex4 spQ2 227) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 228 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_2_eq : PLift (rg228_2_v = ex4 spQ2 228) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 229 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_2_eq : PLift (rg229_2_v = ex4 spQ2 229) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 230 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_2_eq : PLift (rg230_2_v = ex4 spQ2 230) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 231 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_2_eq : PLift (rg231_2_v = ex4 spQ2 231) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 232 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_2_eq : PLift (rg232_2_v = ex4 spQ2 232) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_2_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ2 233 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_2_eq : PLift (rg233_2_v = ex4 spQ2 233) := ⟨by decide +kernel⟩

end
end F260Rows
end F260
