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
noncomputable def rg3_v : R0 := by guard_target = (fun _ : ?v = ex1 3 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg3_eq : PLift (rg3_v = ex1 3) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg7_v : R0 := by guard_target = (fun _ : ?v = ex1 7 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg7_eq : PLift (rg7_v = ex1 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg11_v : R0 := by guard_target = (fun _ : ?v = ex1 11 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg11_eq : PLift (rg11_v = ex1 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg15_v : R0 := by guard_target = (fun _ : ?v = ex1 15 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg15_eq : PLift (rg15_v = ex1 15) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg19_v : R0 := by guard_target = (fun _ : ?v = ex1 19 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg19_eq : PLift (rg19_v = ex1 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg23_v : R0 := by guard_target = (fun _ : ?v = ex1 23 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg23_eq : PLift (rg23_v = ex1 23) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg27_v : R0 := by guard_target = (fun _ : ?v = ex1 27 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg27_eq : PLift (rg27_v = ex1 27) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg31_v : R0 := by guard_target = (fun _ : ?v = ex1 31 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg31_eq : PLift (rg31_v = ex1 31) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg35_v : R0 := by guard_target = (fun _ : ?v = ex1 35 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg35_eq : PLift (rg35_v = ex1 35) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg39_v : R0 := by guard_target = (fun _ : ?v = ex1 39 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg39_eq : PLift (rg39_v = ex1 39) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg43_v : R0 := by guard_target = (fun _ : ?v = ex1 43 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg43_eq : PLift (rg43_v = ex1 43) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg47_v : R0 := by guard_target = (fun _ : ?v = ex1 47 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg47_eq : PLift (rg47_v = ex1 47) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg51_v : R0 := by guard_target = (fun _ : ?v = ex1 51 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg51_eq : PLift (rg51_v = ex1 51) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg55_v : R0 := by guard_target = (fun _ : ?v = ex1 55 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg55_eq : PLift (rg55_v = ex1 55) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg59_v : R0 := by guard_target = (fun _ : ?v = ex1 59 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg59_eq : PLift (rg59_v = ex1 59) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg63_v : R0 := by guard_target = (fun _ : ?v = ex1 63 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg63_eq : PLift (rg63_v = ex1 63) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg67_v : R0 := by guard_target = (fun _ : ?v = ex1 67 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg67_eq : PLift (rg67_v = ex1 67) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg71_v : R0 := by guard_target = (fun _ : ?v = ex1 71 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg71_eq : PLift (rg71_v = ex1 71) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg75_v : R0 := by guard_target = (fun _ : ?v = ex1 75 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg75_eq : PLift (rg75_v = ex1 75) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg79_v : R0 := by guard_target = (fun _ : ?v = ex1 79 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg79_eq : PLift (rg79_v = ex1 79) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg83_v : R0 := by guard_target = (fun _ : ?v = ex1 83 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg83_eq : PLift (rg83_v = ex1 83) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg87_v : R0 := by guard_target = (fun _ : ?v = ex1 87 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg87_eq : PLift (rg87_v = ex1 87) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg91_v : R0 := by guard_target = (fun _ : ?v = ex1 91 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg91_eq : PLift (rg91_v = ex1 91) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg95_v : R0 := by guard_target = (fun _ : ?v = ex1 95 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg95_eq : PLift (rg95_v = ex1 95) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg99_v : R0 := by guard_target = (fun _ : ?v = ex1 99 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg99_eq : PLift (rg99_v = ex1 99) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg103_v : R0 := by guard_target = (fun _ : ?v = ex1 103 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg103_eq : PLift (rg103_v = ex1 103) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg107_v : R0 := by guard_target = (fun _ : ?v = ex1 107 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg107_eq : PLift (rg107_v = ex1 107) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg111_v : R0 := by guard_target = (fun _ : ?v = ex1 111 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg111_eq : PLift (rg111_v = ex1 111) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg115_v : R0 := by guard_target = (fun _ : ?v = ex1 115 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg115_eq : PLift (rg115_v = ex1 115) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg119_v : R0 := by guard_target = (fun _ : ?v = ex1 119 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg119_eq : PLift (rg119_v = ex1 119) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg123_v : R0 := by guard_target = (fun _ : ?v = ex1 123 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg123_eq : PLift (rg123_v = ex1 123) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg127_v : R0 := by guard_target = (fun _ : ?v = ex1 127 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg127_eq : PLift (rg127_v = ex1 127) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg131_v : R0 := by guard_target = (fun _ : ?v = ex1 131 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg131_eq : PLift (rg131_v = ex1 131) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg135_v : R0 := by guard_target = (fun _ : ?v = ex1 135 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg135_eq : PLift (rg135_v = ex1 135) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg139_v : R0 := by guard_target = (fun _ : ?v = ex1 139 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg139_eq : PLift (rg139_v = ex1 139) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg143_v : R0 := by guard_target = (fun _ : ?v = ex1 143 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg143_eq : PLift (rg143_v = ex1 143) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg147_v : R0 := by guard_target = (fun _ : ?v = ex1 147 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg147_eq : PLift (rg147_v = ex1 147) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg151_v : R0 := by guard_target = (fun _ : ?v = ex1 151 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg151_eq : PLift (rg151_v = ex1 151) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg155_v : R0 := by guard_target = (fun _ : ?v = ex1 155 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg155_eq : PLift (rg155_v = ex1 155) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg159_v : R0 := by guard_target = (fun _ : ?v = ex1 159 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg159_eq : PLift (rg159_v = ex1 159) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg163_v : R0 := by guard_target = (fun _ : ?v = ex1 163 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg163_eq : PLift (rg163_v = ex1 163) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg167_v : R0 := by guard_target = (fun _ : ?v = ex1 167 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg167_eq : PLift (rg167_v = ex1 167) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg171_v : R0 := by guard_target = (fun _ : ?v = ex1 171 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg171_eq : PLift (rg171_v = ex1 171) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg175_v : R0 := by guard_target = (fun _ : ?v = ex1 175 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg175_eq : PLift (rg175_v = ex1 175) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg179_v : R0 := by guard_target = (fun _ : ?v = ex1 179 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg179_eq : PLift (rg179_v = ex1 179) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg183_v : R0 := by guard_target = (fun _ : ?v = ex1 183 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg183_eq : PLift (rg183_v = ex1 183) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg187_v : R0 := by guard_target = (fun _ : ?v = ex1 187 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg187_eq : PLift (rg187_v = ex1 187) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg191_v : R0 := by guard_target = (fun _ : ?v = ex1 191 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg191_eq : PLift (rg191_v = ex1 191) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg195_v : R0 := by guard_target = (fun _ : ?v = ex1 195 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg195_eq : PLift (rg195_v = ex1 195) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg197_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 197 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg197_1_eq : PLift (rg197_1_v = ex2 spH1 197) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg199_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 199 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg199_1_eq : PLift (rg199_1_v = ex2 spH1 199) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg201_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 201 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg201_1_eq : PLift (rg201_1_v = ex2 spH1 201) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg203_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 203 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg203_1_eq : PLift (rg203_1_v = ex2 spH1 203) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg205_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 205 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg205_1_eq : PLift (rg205_1_v = ex2 spH1 205) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg207_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 207 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg207_1_eq : PLift (rg207_1_v = ex2 spH1 207) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg209_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 209 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg209_1_eq : PLift (rg209_1_v = ex2 spH1 209) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg211_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 211 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg211_1_eq : PLift (rg211_1_v = ex2 spH1 211) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg213_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 213 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg213_1_eq : PLift (rg213_1_v = ex2 spH1 213) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg215_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 215 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg215_1_eq : PLift (rg215_1_v = ex2 spH1 215) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg217_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 217 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg217_1_eq : PLift (rg217_1_v = ex2 spH1 217) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg220_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spH1 220 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg220_1_eq : PLift (rg220_1_v = ex4 spH1 220) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg222_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spH1 222 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg222_1_eq : PLift (rg222_1_v = ex4 spH1 222) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 223 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_3_eq : PLift (rg223_3_v = ex4 spQ3 223) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 224 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_3_eq : PLift (rg224_3_v = ex4 spQ3 224) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 225 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_3_eq : PLift (rg225_3_v = ex4 spQ3 225) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 226 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_3_eq : PLift (rg226_3_v = ex4 spQ3 226) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 227 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_3_eq : PLift (rg227_3_v = ex4 spQ3 227) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 228 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_3_eq : PLift (rg228_3_v = ex4 spQ3 228) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 229 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_3_eq : PLift (rg229_3_v = ex4 spQ3 229) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 230 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_3_eq : PLift (rg230_3_v = ex4 spQ3 230) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 231 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_3_eq : PLift (rg231_3_v = ex4 spQ3 231) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 232 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_3_eq : PLift (rg232_3_v = ex4 spQ3 232) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_3_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ3 233 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_3_eq : PLift (rg233_3_v = ex4 spQ3 233) := ⟨by decide +kernel⟩

end
end F260Rows
end F260
